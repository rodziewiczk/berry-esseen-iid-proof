module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN10To14BData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `11 ≤ n ≤ 14` on `[21/5, 5]` (`R = 2r + 5/2`) — Kernel Verification

Verifies all subcells, `h`-groups, `ρ`-strips, and full cover via modular 16-panel
C++ kernel definitional reduction (`prawitz_kernel_eq_rfl` / `prawitz_kernel_rfl`).
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN10To14B_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14B_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14B_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14BStrip00_dbase :
    computeStripDBaseHi supTailN10To14BStrip00.rhoLo supTailN10To14BStrip00.rhoHi supTailN10To14BStrip00.R
      supTailN10To14BStrip00.bRhoHiHi supTailN10To14BStrip00.bRhoLoHi supTailN10To14BStrip00.sRhoLo = some ⟨false, 7537570405910514240⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14BStrip00_head :
    checkSupportStripHeader [11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14BStrip00 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14BS00G0_head :
    checkSupportHGroupHeader ⟨5, 1⟩ supTailN10To14BS00G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14BS00G0B0_bds :
    computeSubcellBounds ⟨21, 5⟩ ⟨5, 1⟩ ⟨25, 2⟩ ⟨372281323, 1000000000⟩ ⟨false, 7537570405910514240⟩
      ⟨1, 5⟩ ⟨1, 1⟩ supTailN10To14BS00G0B0 =
      some (⟨⟨false, 6917529027641081856⟩, ⟨false, 6917529027641081856⟩⟩, ⟨⟨false, 65805212032175420380⟩, ⟨false, 65805212032175420380⟩⟩, ⟨⟨false, 796201397860836342⟩, ⟨false, 796201397860836342⟩⟩, ⟨⟨false, 958101097792811335⟩, ⟨false, 958101097792811335⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14BS00G0B0_low0 :
    evalSupportLowChunk16 [11, 12, 13, 14] ⟨21, 5⟩ ⟨5, 1⟩ ⟨25, 2⟩ supTailN10To14BS00G0B0.c
      ⟨⟨false, 6917529027641081856⟩, ⟨false, 6917529027641081856⟩⟩ ⟨⟨false, 65805212032175420380⟩, ⟨false, 65805212032175420380⟩⟩ ⟨⟨false, 796201397860836342⟩, ⟨false, 796201397860836342⟩⟩ ⟨⟨false, 958101097792811335⟩, ⟨false, 958101097792811335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14BS00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨12, 25⟩, [(⟨false, 95055254791781423⟩, ⟨false, 324094700654948345⟩), (⟨false, 99412778913228578⟩, ⟨false, 316900575147814243⟩), (⟨false, 103310695566861129⟩, ⟨false, 310074871471947011⟩), (⟨false, 106790930659580312⟩, ⟨false, 303593092473249770⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14BS00G0B0_high0 :
    evalSupportHighChunk16 [11, 12, 13, 14] ⟨21, 5⟩ ⟨5, 1⟩ ⟨25, 2⟩ supTailN10To14BS00G0B0.c
      ⟨⟨false, 6917529027641081856⟩, ⟨false, 6917529027641081856⟩⟩ ⟨⟨false, 65805212032175420380⟩, ⟨false, 65805212032175420380⟩⟩ ⟨⟨false, 796201397860836342⟩, ⟨false, 796201397860836342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14BS00G0B0.highPanels =
      [some ⟨⟨12, 25⟩, ⟨2397, 2560⟩, [⟨false, 101786994517625636⟩, ⟨false, 97354189117512978⟩, ⟨false, 93130597544857480⟩, ⟨false, 89105947481155952⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14BS00G0B0_high1 :
    evalSupportHighChunk16 [11, 12, 13, 14] ⟨21, 5⟩ ⟨5, 1⟩ ⟨25, 2⟩ supTailN10To14BS00G0B0.c
      ⟨⟨false, 6917529027641081856⟩, ⟨false, 6917529027641081856⟩⟩ ⟨⟨false, 65805212032175420380⟩, ⟨false, 65805212032175420380⟩⟩ ⟨⟨false, 796201397860836342⟩, ⟨false, 796201397860836342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14BS00G0B0.highPanels =
      [some ⟨⟨2397, 2560⟩, ⟨1023, 1024⟩, [⟨false, 2188408555631554⟩, ⟨false, 2175250708759971⟩, ⟨false, 2162175738004913⟩, ⟨false, 2149183105101804⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14BS00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [11, 12, 13, 14] ⟨21, 5⟩ ⟨5, 1⟩ ⟨25, 2⟩ ⟨372281323, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨1, 5⟩ ⟨1, 1⟩ supTailN10To14BS00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨12, 25⟩, [(⟨false, 95055254791781423⟩, ⟨false, 324094700654948345⟩), (⟨false, 99412778913228578⟩, ⟨false, 316900575147814243⟩), (⟨false, 103310695566861129⟩, ⟨false, 310074871471947011⟩), (⟨false, 106790930659580312⟩, ⟨false, 303593092473249770⟩)]⟩]
      [some ⟨⟨12, 25⟩, ⟨2397, 2560⟩, [⟨false, 101786994517625636⟩, ⟨false, 97354189117512978⟩, ⟨false, 93130597544857480⟩, ⟨false, 89105947481155952⟩]⟩,
      some ⟨⟨2397, 2560⟩, ⟨1023, 1024⟩, [⟨false, 2188408555631554⟩, ⟨false, 2175250708759971⟩, ⟨false, 2162175738004913⟩, ⟨false, 2149183105101804⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14BS00G0B0_ok :
    checkSupportSubcellSpec [11, 12, 13, 14] ⟨21, 5⟩ ⟨5, 1⟩ ⟨25, 2⟩ ⟨372281323, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7537570405910514240⟩ ⟨1, 5⟩ ⟨1, 1⟩ supTailN10To14BS00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14BS00G0B0_bds supTailN10To14B_a0_eq supTailN10To14B_endN_eq supTailN10To14B_endH_eq
    (Eq.trans (evalSupportLowChunks_step [11, 12, 13, 14] ⟨21, 5⟩ ⟨5, 1⟩ ⟨25, 2⟩ supTailN10To14BS00G0B0.c ⟨⟨false, 6917529027641081856⟩, ⟨false, 6917529027641081856⟩⟩ ⟨⟨false, 65805212032175420380⟩, ⟨false, 65805212032175420380⟩⟩ ⟨⟨false, 796201397860836342⟩, ⟨false, 796201397860836342⟩⟩ ⟨⟨false, 958101097792811335⟩, ⟨false, 958101097792811335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14BS00G0B0.lowPanels)) (congrArg₂ List.append supTailN10To14BS00G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [11, 12, 13, 14] ⟨21, 5⟩ ⟨5, 1⟩ ⟨25, 2⟩ supTailN10To14BS00G0B0.c ⟨⟨false, 6917529027641081856⟩, ⟨false, 6917529027641081856⟩⟩ ⟨⟨false, 65805212032175420380⟩, ⟨false, 65805212032175420380⟩⟩ ⟨⟨false, 796201397860836342⟩, ⟨false, 796201397860836342⟩⟩ ⟨⟨false, 958101097792811335⟩, ⟨false, 958101097792811335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14BS00G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [11, 12, 13, 14] ⟨21, 5⟩ ⟨5, 1⟩ ⟨25, 2⟩ supTailN10To14BS00G0B0.c ⟨⟨false, 6917529027641081856⟩, ⟨false, 6917529027641081856⟩⟩ ⟨⟨false, 65805212032175420380⟩, ⟨false, 65805212032175420380⟩⟩ ⟨⟨false, 796201397860836342⟩, ⟨false, 796201397860836342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14BS00G0B0.highPanels)) (congrArg₂ List.append supTailN10To14BS00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [11, 12, 13, 14] ⟨21, 5⟩ ⟨5, 1⟩ ⟨25, 2⟩ supTailN10To14BS00G0B0.c ⟨⟨false, 6917529027641081856⟩, ⟨false, 6917529027641081856⟩⟩ ⟨⟨false, 65805212032175420380⟩, ⟨false, 65805212032175420380⟩⟩ ⟨⟨false, 796201397860836342⟩, ⟨false, 796201397860836342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14BS00G0B0.highPanels)) (congrArg₂ List.append supTailN10To14BS00G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [11, 12, 13, 14] ⟨21, 5⟩ ⟨5, 1⟩ ⟨25, 2⟩ supTailN10To14BS00G0B0.c ⟨⟨false, 6917529027641081856⟩, ⟨false, 6917529027641081856⟩⟩ ⟨⟨false, 65805212032175420380⟩, ⟨false, 65805212032175420380⟩⟩ ⟨⟨false, 796201397860836342⟩, ⟨false, 796201397860836342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14BS00G0B0.highPanels))) = []))))))
    supTailN10To14BS00G0B0_fin

private theorem supTailN10To14BS00G0_ok :
    checkSupportHGroupSpec [11, 12, 13, 14] ⟨21, 5⟩ ⟨5, 1⟩ ⟨25, 2⟩ ⟨372281323, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7537570405910514240⟩ supTailN10To14BS00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14BS00G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14BS00G0B0] at hsc
  cases hsc with
  | head => exact supTailN10To14BS00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN10To14BStrip00_ok :
    checkSupportStripSpec [11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14BStrip00 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN10To14BStrip00_head supTailN10To14BStrip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN10To14BS00G0] at hgrp
  cases hgrp with
  | head => exact supTailN10To14BS00G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN10To14BCover_head :
    checkSupportCoverHeader supTailN10To14BCover = true := by
  prawitz_kernel_rfl

theorem supTailN10To14BCover_ok :
    checkSupportCoverSpec supTailN10To14BCover = true := by
  refine checkSupportCoverSpec_of_strips supTailN10To14BCover_head ?_
  intro strip hstrip
  change strip ∈ [supTailN10To14BStrip00] at hstrip
  cases hstrip with
  | head => exact supTailN10To14BStrip00_ok
  | tail _ hstrip =>
    nomatch hstrip

end BerryEsseen
