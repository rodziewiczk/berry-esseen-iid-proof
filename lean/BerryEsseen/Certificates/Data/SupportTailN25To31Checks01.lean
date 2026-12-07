module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN25To31Data

/-!
# Bounded-Support Prawitz Upper-Tail Cover `25 ≤ n ≤ 31` on `[19/10, 37/5]` (`R = 2r + 5/2`) — Kernel Verification (Slice 01)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN25To31Sl01_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Sl01_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Sl01_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip04_dbase :
    computeStripDBaseHi supTailN25To31Strip04.rhoLo supTailN25To31Strip04.rhoHi supTailN25To31Strip04.R
      supTailN25To31Strip04.bRhoHiHi supTailN25To31Strip04.bRhoLoHi supTailN25To31Strip04.sRhoLo = some ⟨false, 4804733646608550007⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip04_head :
    checkSupportStripHeader [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip04 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S04G0_head :
    checkSupportHGroupHeader ⟨469, 160⟩ supTailN25To31S04G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S04G0B0_bds :
    computeSubcellBounds ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩ ⟨false, 4804733646608550007⟩
      ⟨6823, 20000⟩ ⟨26823, 40000⟩ supTailN25To31S04G0B0 =
      some (⟨⟨false, 4152621498330556610⟩, ⟨false, 4152621498330556610⟩⟩, ⟨⟨false, 21563261450289449329⟩, ⟨false, 21563261450289449329⟩⟩, ⟨⟨false, 264727597681268332⟩, ⟨false, 264727597681268332⟩⟩, ⟨⟨false, 552458270125123514⟩, ⟨false, 552458270125123514⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G0B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G0B0.c
      ⟨⟨false, 4152621498330556610⟩, ⟨false, 4152621498330556610⟩⟩ ⟨⟨false, 21563261450289449329⟩, ⟨false, 21563261450289449329⟩⟩ ⟨⟨false, 264727597681268332⟩, ⟨false, 264727597681268332⟩⟩ ⟨⟨false, 552458270125123514⟩, ⟨false, 552458270125123514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S04G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7, 25⟩, [(⟨false, 58955623250652692⟩, ⟨false, 150424187305435575⟩), (⟨false, 58927242352089774⟩, ⟨false, 147992888403300292⟩), (⟨false, 58860382109657158⟩, ⟨false, 145665701484343590⟩), (⟨false, 58761038605978644⟩, ⟨false, 143436302155357651⟩), (⟨false, 58634529764032036⟩, ⟨false, 141298824176136474⟩), (⟨false, 58485603575241224⟩, ⟨false, 139247822697353940⟩), (⟨false, 58318391073573266⟩, ⟨false, 137278240642833920⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G0B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G0B0.c
      ⟨⟨false, 4152621498330556610⟩, ⟨false, 4152621498330556610⟩⟩ ⟨⟨false, 21563261450289449329⟩, ⟨false, 21563261450289449329⟩⟩ ⟨⟨false, 264727597681268332⟩, ⟨false, 264727597681268332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S04G0B0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨1685, 2048⟩, [⟨false, 20002387280501205⟩, ⟨false, 18207943071730189⟩, ⟨false, 16603407541049683⟩, ⟨false, 15166713287975418⟩, ⟨false, 13878507151746900⟩, ⟨false, 12721802362738985⟩, ⟨false, 11681676773747836⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G0B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G0B0.c
      ⟨⟨false, 4152621498330556610⟩, ⟨false, 4152621498330556610⟩⟩ ⟨⟨false, 21563261450289449329⟩, ⟨false, 21563261450289449329⟩⟩ ⟨⟨false, 264727597681268332⟩, ⟨false, 264727597681268332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S04G0B0.highPanels =
      [some ⟨⟨1685, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10197597837423395⟩, ⟨false, 9991229752580030⟩, ⟨false, 9791160663708575⟩, ⟨false, 9597169272582310⟩, ⟨false, 9409042585938865⟩, ⟨false, 9226575592037019⟩, ⟨false, 9049570950113502⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G0B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨6823, 20000⟩ ⟨26823, 40000⟩ supTailN25To31S04G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7, 25⟩, [(⟨false, 58955623250652692⟩, ⟨false, 150424187305435575⟩), (⟨false, 58927242352089774⟩, ⟨false, 147992888403300292⟩), (⟨false, 58860382109657158⟩, ⟨false, 145665701484343590⟩), (⟨false, 58761038605978644⟩, ⟨false, 143436302155357651⟩), (⟨false, 58634529764032036⟩, ⟨false, 141298824176136474⟩), (⟨false, 58485603575241224⟩, ⟨false, 139247822697353940⟩), (⟨false, 58318391073573266⟩, ⟨false, 137278240642833920⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨1685, 2048⟩, [⟨false, 20002387280501205⟩, ⟨false, 18207943071730189⟩, ⟨false, 16603407541049683⟩, ⟨false, 15166713287975418⟩, ⟨false, 13878507151746900⟩, ⟨false, 12721802362738985⟩, ⟨false, 11681676773747836⟩]⟩,
      some ⟨⟨1685, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10197597837423395⟩, ⟨false, 9991229752580030⟩, ⟨false, 9791160663708575⟩, ⟨false, 9597169272582310⟩, ⟨false, 9409042585938865⟩, ⟨false, 9226575592037019⟩, ⟨false, 9049570950113502⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S04G0B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4804733646608550007⟩ ⟨6823, 20000⟩ ⟨26823, 40000⟩ supTailN25To31S04G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S04G0B0_bds supTailN25To31Sl01_a0_eq supTailN25To31Sl01_endN_eq supTailN25To31Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G0B0.c ⟨⟨false, 4152621498330556610⟩, ⟨false, 4152621498330556610⟩⟩ ⟨⟨false, 21563261450289449329⟩, ⟨false, 21563261450289449329⟩⟩ ⟨⟨false, 264727597681268332⟩, ⟨false, 264727597681268332⟩⟩ ⟨⟨false, 552458270125123514⟩, ⟨false, 552458270125123514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S04G0B0.lowPanels)) (congrArg₂ List.append supTailN25To31S04G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G0B0.c ⟨⟨false, 4152621498330556610⟩, ⟨false, 4152621498330556610⟩⟩ ⟨⟨false, 21563261450289449329⟩, ⟨false, 21563261450289449329⟩⟩ ⟨⟨false, 264727597681268332⟩, ⟨false, 264727597681268332⟩⟩ ⟨⟨false, 552458270125123514⟩, ⟨false, 552458270125123514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN25To31S04G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G0B0.c ⟨⟨false, 4152621498330556610⟩, ⟨false, 4152621498330556610⟩⟩ ⟨⟨false, 21563261450289449329⟩, ⟨false, 21563261450289449329⟩⟩ ⟨⟨false, 264727597681268332⟩, ⟨false, 264727597681268332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S04G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S04G0B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G0B0.c ⟨⟨false, 4152621498330556610⟩, ⟨false, 4152621498330556610⟩⟩ ⟨⟨false, 21563261450289449329⟩, ⟨false, 21563261450289449329⟩⟩ ⟨⟨false, 264727597681268332⟩, ⟨false, 264727597681268332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S04G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S04G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G0B0.c ⟨⟨false, 4152621498330556610⟩, ⟨false, 4152621498330556610⟩⟩ ⟨⟨false, 21563261450289449329⟩, ⟨false, 21563261450289449329⟩⟩ ⟨⟨false, 264727597681268332⟩, ⟨false, 264727597681268332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S04G0B0.highPanels))) = []))))))
    supTailN25To31S04G0B0_fin

private theorem supTailN25To31S04G0_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4804733646608550007⟩ supTailN25To31S04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S04G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S04G0B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S04G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN25To31S04G1_head :
    checkSupportHGroupHeader ⟨469, 160⟩ supTailN25To31S04G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S04G1B0_bds :
    computeSubcellBounds ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩ ⟨false, 4804733646608550007⟩
      ⟨26823, 40000⟩ ⟨66823, 80000⟩ supTailN25To31S04G1B0 =
      some (⟨⟨false, 4317046322512113729⟩, ⟨false, 4317046322512113729⟩⟩, ⟨⟨false, 22910332934007685970⟩, ⟨false, 22910332934007685970⟩⟩, ⟨⟨false, 260770211270511975⟩, ⟨false, 260770211270511975⟩⟩, ⟨⟨false, 548313399740188760⟩, ⟨false, 548313399740188760⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G1B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G1B0.c
      ⟨⟨false, 4317046322512113729⟩, ⟨false, 4317046322512113729⟩⟩ ⟨⟨false, 22910332934007685970⟩, ⟨false, 22910332934007685970⟩⟩ ⟨⟨false, 260770211270511975⟩, ⟨false, 260770211270511975⟩⟩ ⟨⟨false, 548313399740188760⟩, ⟨false, 548313399740188760⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S04G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3273, 12800⟩, [(⟨false, 45250961618185147⟩, ⟨false, 152139991796989740⟩), (⟨false, 45287333578536572⟩, ⟨false, 149850021513611081⟩), (⟨false, 45279354674804510⟩, ⟨false, 147646097948918075⟩), (⟨false, 45231955663837666⟩, ⟨false, 145523781130126613⟩), (⟨false, 45149705494416036⟩, ⟨false, 143478898178037303⟩), (⟨false, 45036634479416858⟩, ⟨false, 141507525772948087⟩), (⟨false, 44896493567422619⟩, ⟨false, 139605973837584155⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G1B0_low1 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G1B0.c
      ⟨⟨false, 4317046322512113729⟩, ⟨false, 4317046322512113729⟩⟩ ⟨⟨false, 22910332934007685970⟩, ⟨false, 22910332934007685970⟩⟩ ⟨⟨false, 260770211270511975⟩, ⟨false, 260770211270511975⟩⟩ ⟨⟨false, 548313399740188760⟩, ⟨false, 548313399740188760⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S04G1B0.lowPanels =
      [some ⟨⟨3273, 12800⟩, ⟨29, 100⟩, [(⟨false, 7728989196716200⟩, ⟨false, 2266415378763833⟩), (⟨false, 7383941558731519⟩, ⟨false, 2047081727926976⟩), (⟨false, 7045536324147067⟩, ⟨false, 1849250761477328⟩), (⟨false, 6715047500976897⟩, ⟨false, 1670793861886499⟩), (⟨false, 6393481721789320⟩, ⟨false, 1509794583687238⟩), (⟨false, 6081615283038831⟩, ⟨false, 1364527408796609⟩), (⟨false, 5780026715028699⟩, ⟨false, 1233438634831517⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G1B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G1B0.c
      ⟨⟨false, 4317046322512113729⟩, ⟨false, 4317046322512113729⟩⟩ ⟨⟨false, 22910332934007685970⟩, ⟨false, 22910332934007685970⟩⟩ ⟨⟨false, 260770211270511975⟩, ⟨false, 260770211270511975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S04G1B0.highPanels =
      [some ⟨⟨29, 100⟩, ⟨6349, 8192⟩, [⟨false, 18955327771871834⟩, ⟨false, 17138071762992698⟩, ⟨false, 15512901975625397⟩, ⟨false, 14058242979464482⟩, ⟨false, 12755046071627261⟩, ⟨false, 11586483692438990⟩, ⟨false, 10537681789476664⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G1B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G1B0.c
      ⟨⟨false, 4317046322512113729⟩, ⟨false, 4317046322512113729⟩⟩ ⟨⟨false, 22910332934007685970⟩, ⟨false, 22910332934007685970⟩⟩ ⟨⟨false, 260770211270511975⟩, ⟨false, 260770211270511975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S04G1B0.highPanels =
      [some ⟨⟨6349, 8192⟩, ⟨1023, 1024⟩, [⟨false, 14306936573821451⟩, ⟨false, 13963188709201785⟩, ⟨false, 13632457789462957⟩, ⟨false, 13314168708900889⟩, ⟨false, 13007773924395807⟩, ⟨false, 12712752070791248⟩, ⟨false, 12428606647853926⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G1B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨26823, 40000⟩ ⟨66823, 80000⟩ supTailN25To31S04G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨3273, 12800⟩, [(⟨false, 45250961618185147⟩, ⟨false, 152139991796989740⟩), (⟨false, 45287333578536572⟩, ⟨false, 149850021513611081⟩), (⟨false, 45279354674804510⟩, ⟨false, 147646097948918075⟩), (⟨false, 45231955663837666⟩, ⟨false, 145523781130126613⟩), (⟨false, 45149705494416036⟩, ⟨false, 143478898178037303⟩), (⟨false, 45036634479416858⟩, ⟨false, 141507525772948087⟩), (⟨false, 44896493567422619⟩, ⟨false, 139605973837584155⟩)]⟩,
      some ⟨⟨3273, 12800⟩, ⟨29, 100⟩, [(⟨false, 7728989196716200⟩, ⟨false, 2266415378763833⟩), (⟨false, 7383941558731519⟩, ⟨false, 2047081727926976⟩), (⟨false, 7045536324147067⟩, ⟨false, 1849250761477328⟩), (⟨false, 6715047500976897⟩, ⟨false, 1670793861886499⟩), (⟨false, 6393481721789320⟩, ⟨false, 1509794583687238⟩), (⟨false, 6081615283038831⟩, ⟨false, 1364527408796609⟩), (⟨false, 5780026715028699⟩, ⟨false, 1233438634831517⟩)]⟩]
      [some ⟨⟨29, 100⟩, ⟨6349, 8192⟩, [⟨false, 18955327771871834⟩, ⟨false, 17138071762992698⟩, ⟨false, 15512901975625397⟩, ⟨false, 14058242979464482⟩, ⟨false, 12755046071627261⟩, ⟨false, 11586483692438990⟩, ⟨false, 10537681789476664⟩]⟩,
      some ⟨⟨6349, 8192⟩, ⟨1023, 1024⟩, [⟨false, 14306936573821451⟩, ⟨false, 13963188709201785⟩, ⟨false, 13632457789462957⟩, ⟨false, 13314168708900889⟩, ⟨false, 13007773924395807⟩, ⟨false, 12712752070791248⟩, ⟨false, 12428606647853926⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S04G1B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4804733646608550007⟩ ⟨26823, 40000⟩ ⟨66823, 80000⟩ supTailN25To31S04G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S04G1B0_bds supTailN25To31Sl01_a0_eq supTailN25To31Sl01_endN_eq supTailN25To31Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G1B0.c ⟨⟨false, 4317046322512113729⟩, ⟨false, 4317046322512113729⟩⟩ ⟨⟨false, 22910332934007685970⟩, ⟨false, 22910332934007685970⟩⟩ ⟨⟨false, 260770211270511975⟩, ⟨false, 260770211270511975⟩⟩ ⟨⟨false, 548313399740188760⟩, ⟨false, 548313399740188760⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S04G1B0.lowPanels)) (congrArg₂ List.append supTailN25To31S04G1B0_low0 (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G1B0.c ⟨⟨false, 4317046322512113729⟩, ⟨false, 4317046322512113729⟩⟩ ⟨⟨false, 22910332934007685970⟩, ⟨false, 22910332934007685970⟩⟩ ⟨⟨false, 260770211270511975⟩, ⟨false, 260770211270511975⟩⟩ ⟨⟨false, 548313399740188760⟩, ⟨false, 548313399740188760⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S04G1B0.lowPanels)) (congrArg₂ List.append supTailN25To31S04G1B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G1B0.c ⟨⟨false, 4317046322512113729⟩, ⟨false, 4317046322512113729⟩⟩ ⟨⟨false, 22910332934007685970⟩, ⟨false, 22910332934007685970⟩⟩ ⟨⟨false, 260770211270511975⟩, ⟨false, 260770211270511975⟩⟩ ⟨⟨false, 548313399740188760⟩, ⟨false, 548313399740188760⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S04G1B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G1B0.c ⟨⟨false, 4317046322512113729⟩, ⟨false, 4317046322512113729⟩⟩ ⟨⟨false, 22910332934007685970⟩, ⟨false, 22910332934007685970⟩⟩ ⟨⟨false, 260770211270511975⟩, ⟨false, 260770211270511975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S04G1B0.highPanels)) (congrArg₂ List.append supTailN25To31S04G1B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G1B0.c ⟨⟨false, 4317046322512113729⟩, ⟨false, 4317046322512113729⟩⟩ ⟨⟨false, 22910332934007685970⟩, ⟨false, 22910332934007685970⟩⟩ ⟨⟨false, 260770211270511975⟩, ⟨false, 260770211270511975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S04G1B0.highPanels)) (congrArg₂ List.append supTailN25To31S04G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G1B0.c ⟨⟨false, 4317046322512113729⟩, ⟨false, 4317046322512113729⟩⟩ ⟨⟨false, 22910332934007685970⟩, ⟨false, 22910332934007685970⟩⟩ ⟨⟨false, 260770211270511975⟩, ⟨false, 260770211270511975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S04G1B0.highPanels))) = []))))))
    supTailN25To31S04G1B0_fin

private theorem supTailN25To31S04G1_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4804733646608550007⟩ supTailN25To31S04G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S04G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S04G1B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S04G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN25To31S04G2_head :
    checkSupportHGroupHeader ⟨469, 160⟩ supTailN25To31S04G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S04G2B0_bds :
    computeSubcellBounds ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩ ⟨false, 4804733646608550007⟩
      ⟨66823, 80000⟩ ⟨146823, 160000⟩ supTailN25To31S04G2B0 =
      some (⟨⟨false, 4319042123709985240⟩, ⟨false, 4319042123709985240⟩⟩, ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩, ⟨⟨false, 252826762182703899⟩, ⟨false, 252826762182703899⟩⟩, ⟨⟨false, 539897593123511210⟩, ⟨false, 539897593123511210⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G2B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G2B0.c
      ⟨⟨false, 4319042123709985240⟩, ⟨false, 4319042123709985240⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 252826762182703899⟩, ⟨false, 252826762182703899⟩⟩ ⟨⟨false, 539897593123511210⟩, ⟨false, 539897593123511210⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S04G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨677, 2560⟩, [(⟨false, 46101717437805458⟩, ⟨false, 154676558154357851⟩), (⟨false, 46088624605877214⟩, ⟨false, 152318774733915043⟩), (⟨false, 46030236618494423⟩, ⟨false, 150051283400099544⟩), (⟨false, 45931572598539139⟩, ⟨false, 147869302420406249⟩), (⟨false, 45797199391514710⟩, ⟨false, 145768347108463099⟩), (⟨false, 45631267536585907⟩, ⟨false, 143744209640164724⟩), (⟨false, 45437547759111309⟩, ⟨false, 141792944420670266⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G2B0_low1 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G2B0.c
      ⟨⟨false, 4319042123709985240⟩, ⟨false, 4319042123709985240⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 252826762182703899⟩, ⟨false, 252826762182703899⟩⟩ ⟨⟨false, 539897593123511210⟩, ⟨false, 539897593123511210⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S04G2B0.lowPanels =
      [some ⟨⟨677, 2560⟩, ⟨3, 10⟩, [(⟨false, 7547616500240694⟩, ⟨false, 2111364704963370⟩), (⟨false, 7191822998104285⟩, ⟨false, 1899972225791358⟩), (⟨false, 6844479010813798⟩, ⟨false, 1710028699599392⟩), (⟨false, 6506738383452939⟩, ⟨false, 1539335809375369⟩), (⟨false, 6179484767136415⟩, ⟨false, 1385922164230123⟩), (⟨false, 5863371015126226⟩, ⟨false, 1248019762605155⟩), (⟨false, 5558853625860379⟩, ⟨false, 1124042903752497⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G2B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G2B0.c
      ⟨⟨false, 4319042123709985240⟩, ⟨false, 4319042123709985240⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 252826762182703899⟩, ⟨false, 252826762182703899⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S04G2B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨1687, 2048⟩, [⟨false, 20241598974357284⟩, ⟨false, 18395393385784799⟩, ⟨false, 16740211428663259⟩, ⟨false, 15254750270314691⟩, ⟨false, 13920197472340492⟩, ⟨false, 12719929839988255⟩, ⟨false, 11639249675539943⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G2B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G2B0.c
      ⟨⟨false, 4319042123709985240⟩, ⟨false, 4319042123709985240⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 252826762182703899⟩, ⟨false, 252826762182703899⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S04G2B0.highPanels =
      [some ⟨⟨1687, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10200169574211432⟩, ⟨false, 9994844162408080⟩, ⟨false, 9795531847756948⟩, ⟨false, 9602030519997815⟩, ⟨false, 9414145316986134⟩, ⟨false, 9231688355080407⟩, ⟨false, 9054478469796919⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G2B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨66823, 80000⟩ ⟨146823, 160000⟩ supTailN25To31S04G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨677, 2560⟩, [(⟨false, 46101717437805458⟩, ⟨false, 154676558154357851⟩), (⟨false, 46088624605877214⟩, ⟨false, 152318774733915043⟩), (⟨false, 46030236618494423⟩, ⟨false, 150051283400099544⟩), (⟨false, 45931572598539139⟩, ⟨false, 147869302420406249⟩), (⟨false, 45797199391514710⟩, ⟨false, 145768347108463099⟩), (⟨false, 45631267536585907⟩, ⟨false, 143744209640164724⟩), (⟨false, 45437547759111309⟩, ⟨false, 141792944420670266⟩)]⟩,
      some ⟨⟨677, 2560⟩, ⟨3, 10⟩, [(⟨false, 7547616500240694⟩, ⟨false, 2111364704963370⟩), (⟨false, 7191822998104285⟩, ⟨false, 1899972225791358⟩), (⟨false, 6844479010813798⟩, ⟨false, 1710028699599392⟩), (⟨false, 6506738383452939⟩, ⟨false, 1539335809375369⟩), (⟨false, 6179484767136415⟩, ⟨false, 1385922164230123⟩), (⟨false, 5863371015126226⟩, ⟨false, 1248019762605155⟩), (⟨false, 5558853625860379⟩, ⟨false, 1124042903752497⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨1687, 2048⟩, [⟨false, 20241598974357284⟩, ⟨false, 18395393385784799⟩, ⟨false, 16740211428663259⟩, ⟨false, 15254750270314691⟩, ⟨false, 13920197472340492⟩, ⟨false, 12719929839988255⟩, ⟨false, 11639249675539943⟩]⟩,
      some ⟨⟨1687, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10200169574211432⟩, ⟨false, 9994844162408080⟩, ⟨false, 9795531847756948⟩, ⟨false, 9602030519997815⟩, ⟨false, 9414145316986134⟩, ⟨false, 9231688355080407⟩, ⟨false, 9054478469796919⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S04G2B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4804733646608550007⟩ ⟨66823, 80000⟩ ⟨146823, 160000⟩ supTailN25To31S04G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S04G2B0_bds supTailN25To31Sl01_a0_eq supTailN25To31Sl01_endN_eq supTailN25To31Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G2B0.c ⟨⟨false, 4319042123709985240⟩, ⟨false, 4319042123709985240⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 252826762182703899⟩, ⟨false, 252826762182703899⟩⟩ ⟨⟨false, 539897593123511210⟩, ⟨false, 539897593123511210⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S04G2B0.lowPanels)) (congrArg₂ List.append supTailN25To31S04G2B0_low0 (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G2B0.c ⟨⟨false, 4319042123709985240⟩, ⟨false, 4319042123709985240⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 252826762182703899⟩, ⟨false, 252826762182703899⟩⟩ ⟨⟨false, 539897593123511210⟩, ⟨false, 539897593123511210⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S04G2B0.lowPanels)) (congrArg₂ List.append supTailN25To31S04G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G2B0.c ⟨⟨false, 4319042123709985240⟩, ⟨false, 4319042123709985240⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 252826762182703899⟩, ⟨false, 252826762182703899⟩⟩ ⟨⟨false, 539897593123511210⟩, ⟨false, 539897593123511210⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S04G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G2B0.c ⟨⟨false, 4319042123709985240⟩, ⟨false, 4319042123709985240⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 252826762182703899⟩, ⟨false, 252826762182703899⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S04G2B0.highPanels)) (congrArg₂ List.append supTailN25To31S04G2B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G2B0.c ⟨⟨false, 4319042123709985240⟩, ⟨false, 4319042123709985240⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 252826762182703899⟩, ⟨false, 252826762182703899⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S04G2B0.highPanels)) (congrArg₂ List.append supTailN25To31S04G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G2B0.c ⟨⟨false, 4319042123709985240⟩, ⟨false, 4319042123709985240⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 252826762182703899⟩, ⟨false, 252826762182703899⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S04G2B0.highPanels))) = []))))))
    supTailN25To31S04G2B0_fin

private theorem supTailN25To31S04G2_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4804733646608550007⟩ supTailN25To31S04G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S04G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S04G2B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S04G2B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN25To31S04G3_head :
    checkSupportHGroupHeader ⟨469, 160⟩ supTailN25To31S04G3 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S04G3B0_bds :
    computeSubcellBounds ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩ ⟨false, 4804733646608550007⟩
      ⟨146823, 160000⟩ ⟨1, 1⟩ supTailN25To31S04G3B0 =
      some (⟨⟨false, 4364709878676115651⟩, ⟨false, 4364709878676115651⟩⟩, ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩, ⟨⟨false, 248203391808980279⟩, ⟨false, 248203391808980279⟩⟩, ⟨⟨false, 534938340309359675⟩, ⟨false, 534938340309359675⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G3B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G3B0.c
      ⟨⟨false, 4364709878676115651⟩, ⟨false, 4364709878676115651⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 248203391808980279⟩, ⟨false, 248203391808980279⟩⟩ ⟨⟨false, 534938340309359675⟩, ⟨false, 534938340309359675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S04G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1081, 5120⟩, [(⟨false, 31141549257862742⟩, ⟨false, 147333268232961056⟩), (⟨false, 31466124009486441⟩, ⟨false, 145493968774626288⟩), (⟨false, 31754484063558350⟩, ⟨false, 143707026267984033⟩), (⟨false, 32009024018468082⟩, ⟨false, 141970490530572993⟩), (⟨false, 32232000644587316⟩, ⟨false, 140282494027311236⟩), (⟨false, 32425537480259283⟩, ⟨false, 138641248099103150⟩), (⟨false, 32591630706012308⟩, ⟨false, 137045043474724295⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G3B0_low1 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G3B0.c
      ⟨⟨false, 4364709878676115651⟩, ⟨false, 4364709878676115651⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 248203391808980279⟩, ⟨false, 248203391808980279⟩⟩ ⟨⟨false, 534938340309359675⟩, ⟨false, 534938340309359675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S04G3B0.lowPanels =
      [some ⟨⟨1081, 5120⟩, ⟨3, 10⟩, [(⟨false, 21101963569097256⟩, ⟨false, 9373515185615423⟩), (⟨false, 20383975071095867⟩, ⟨false, 8640289611197161⟩), (⟨false, 19668157050185362⟩, ⟨false, 7966634335701555⟩), (⟨false, 18958253468212154⟩, ⟨false, 7347521350808108⟩), (⟨false, 18257809930579876⟩, ⟨false, 6778362846143819⟩), (⟨false, 17569396275135353⟩, ⟨false, 6254971365610105⟩), (⟨false, 16895340156238787⟩, ⟨false, 5773523675588571⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G3B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G3B0.c
      ⟨⟨false, 4364709878676115651⟩, ⟨false, 4364709878676115651⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 248203391808980279⟩, ⟨false, 248203391808980279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S04G3B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨2997, 4096⟩, [⟨false, 15970368526278585⟩, ⟨false, 14333843020587551⟩, ⟨false, 12875634568431181⟩, ⟨false, 11575490145665560⟩, ⟨false, 10415530407459197⟩, ⟨false, 9379964258063930⟩, ⟨false, 8454838496289884⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G3B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G3B0.c
      ⟨⟨false, 4364709878676115651⟩, ⟨false, 4364709878676115651⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 248203391808980279⟩, ⟨false, 248203391808980279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S04G3B0.highPanels =
      [some ⟨⟨2997, 4096⟩, ⟨1023, 1024⟩, [⟨false, 16069961861184972⟩, ⟨false, 15583038210066621⟩, ⟨false, 15119427343870969⟩, ⟨false, 14677802903385207⟩, ⟨false, 14256921376575680⟩, ⟨false, 13855616624106609⟩, ⟨false, 13472794779857004⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S04G3B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨146823, 160000⟩ ⟨1, 1⟩ supTailN25To31S04G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1081, 5120⟩, [(⟨false, 31141549257862742⟩, ⟨false, 147333268232961056⟩), (⟨false, 31466124009486441⟩, ⟨false, 145493968774626288⟩), (⟨false, 31754484063558350⟩, ⟨false, 143707026267984033⟩), (⟨false, 32009024018468082⟩, ⟨false, 141970490530572993⟩), (⟨false, 32232000644587316⟩, ⟨false, 140282494027311236⟩), (⟨false, 32425537480259283⟩, ⟨false, 138641248099103150⟩), (⟨false, 32591630706012308⟩, ⟨false, 137045043474724295⟩)]⟩,
      some ⟨⟨1081, 5120⟩, ⟨3, 10⟩, [(⟨false, 21101963569097256⟩, ⟨false, 9373515185615423⟩), (⟨false, 20383975071095867⟩, ⟨false, 8640289611197161⟩), (⟨false, 19668157050185362⟩, ⟨false, 7966634335701555⟩), (⟨false, 18958253468212154⟩, ⟨false, 7347521350808108⟩), (⟨false, 18257809930579876⟩, ⟨false, 6778362846143819⟩), (⟨false, 17569396275135353⟩, ⟨false, 6254971365610105⟩), (⟨false, 16895340156238787⟩, ⟨false, 5773523675588571⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨2997, 4096⟩, [⟨false, 15970368526278585⟩, ⟨false, 14333843020587551⟩, ⟨false, 12875634568431181⟩, ⟨false, 11575490145665560⟩, ⟨false, 10415530407459197⟩, ⟨false, 9379964258063930⟩, ⟨false, 8454838496289884⟩]⟩,
      some ⟨⟨2997, 4096⟩, ⟨1023, 1024⟩, [⟨false, 16069961861184972⟩, ⟨false, 15583038210066621⟩, ⟨false, 15119427343870969⟩, ⟨false, 14677802903385207⟩, ⟨false, 14256921376575680⟩, ⟨false, 13855616624106609⟩, ⟨false, 13472794779857004⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S04G3B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4804733646608550007⟩ ⟨146823, 160000⟩ ⟨1, 1⟩ supTailN25To31S04G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S04G3B0_bds supTailN25To31Sl01_a0_eq supTailN25To31Sl01_endN_eq supTailN25To31Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G3B0.c ⟨⟨false, 4364709878676115651⟩, ⟨false, 4364709878676115651⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 248203391808980279⟩, ⟨false, 248203391808980279⟩⟩ ⟨⟨false, 534938340309359675⟩, ⟨false, 534938340309359675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S04G3B0.lowPanels)) (congrArg₂ List.append supTailN25To31S04G3B0_low0 (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G3B0.c ⟨⟨false, 4364709878676115651⟩, ⟨false, 4364709878676115651⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 248203391808980279⟩, ⟨false, 248203391808980279⟩⟩ ⟨⟨false, 534938340309359675⟩, ⟨false, 534938340309359675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S04G3B0.lowPanels)) (congrArg₂ List.append supTailN25To31S04G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G3B0.c ⟨⟨false, 4364709878676115651⟩, ⟨false, 4364709878676115651⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 248203391808980279⟩, ⟨false, 248203391808980279⟩⟩ ⟨⟨false, 534938340309359675⟩, ⟨false, 534938340309359675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S04G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G3B0.c ⟨⟨false, 4364709878676115651⟩, ⟨false, 4364709878676115651⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 248203391808980279⟩, ⟨false, 248203391808980279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S04G3B0.highPanels)) (congrArg₂ List.append supTailN25To31S04G3B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G3B0.c ⟨⟨false, 4364709878676115651⟩, ⟨false, 4364709878676115651⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 248203391808980279⟩, ⟨false, 248203391808980279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S04G3B0.highPanels)) (congrArg₂ List.append supTailN25To31S04G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ supTailN25To31S04G3B0.c ⟨⟨false, 4364709878676115651⟩, ⟨false, 4364709878676115651⟩⟩ ⟨⟨false, 23175372376745999970⟩, ⟨false, 23175372376745999970⟩⟩ ⟨⟨false, 248203391808980279⟩, ⟨false, 248203391808980279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S04G3B0.highPanels))) = []))))))
    supTailN25To31S04G3B0_fin

private theorem supTailN25To31S04G3_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨207, 80⟩ ⟨469, 160⟩ ⟨669, 80⟩ ⟨142763211, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4804733646608550007⟩ supTailN25To31S04G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S04G3_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S04G3B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S04G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN25To31Strip04_ok :
    checkSupportStripSpec [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip04 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN25To31Strip04_head supTailN25To31Strip04_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN25To31S04G0, supTailN25To31S04G1, supTailN25To31S04G2, supTailN25To31S04G3] at hgrp
  cases hgrp with
  | head => exact supTailN25To31S04G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN25To31S04G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN25To31S04G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supTailN25To31S04G3_ok
        | tail _ hgrp =>
          nomatch hgrp

private theorem supTailN25To31Strip05_dbase :
    computeStripDBaseHi supTailN25To31Strip05.rhoLo supTailN25To31Strip05.rhoHi supTailN25To31Strip05.R
      supTailN25To31Strip05.bRhoHiHi supTailN25To31Strip05.bRhoLoHi supTailN25To31Strip05.sRhoLo = some ⟨false, 5222992658980570547⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip05_head :
    checkSupportStripHeader [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip05 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S05G0_head :
    checkSupportHGroupHeader ⟨131, 40⟩ supTailN25To31S05G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S05G0B0_bds :
    computeSubcellBounds ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ ⟨6576947, 12500000⟩ ⟨false, 5222992658980570547⟩
      ⟨15267, 50000⟩ ⟨65267, 100000⟩ supTailN25To31S05G0B0 =
      some (⟨⟨false, 4528295205999174663⟩, ⟨false, 4528295205999174663⟩⟩, ⟨⟨false, 27027893186413201815⟩, ⟨false, 27027893186413201815⟩⟩, ⟨⟨false, 334628584930684255⟩, ⟨false, 334628584930684255⟩⟩, ⟨⟨false, 621128401880597127⟩, ⟨false, 621128401880597127⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S05G0B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G0B0.c
      ⟨⟨false, 4528295205999174663⟩, ⟨false, 4528295205999174663⟩⟩ ⟨⟨false, 27027893186413201815⟩, ⟨false, 27027893186413201815⟩⟩ ⟨⟨false, 334628584930684255⟩, ⟨false, 334628584930684255⟩⟩ ⟨⟨false, 621128401880597127⟩, ⟨false, 621128401880597127⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S05G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨29, 100⟩, [(⟨false, 63863918068811608⟩, ⟨false, 162553994321954380⟩), (⟨false, 63989527571136418⟩, ⟨false, 160024636673142556⟩), (⟨false, 64063237028575273⟩, ⟨false, 157597387692301037⟩), (⟨false, 64096201340962477⟩, ⟨false, 155266492345036922⟩), (⟨false, 64097352345825129⟩, ⟨false, 153026578531449337⟩), (⟨false, 64065224032930833⟩, ⟨false, 150872629048520792⟩), (⟨false, 64004475073761152⟩, ⟨false, 148799955731265815⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S05G0B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G0B0.c
      ⟨⟨false, 4528295205999174663⟩, ⟨false, 4528295205999174663⟩⟩ ⟨⟨false, 27027893186413201815⟩, ⟨false, 27027893186413201815⟩⟩ ⟨⟨false, 334628584930684255⟩, ⟨false, 334628584930684255⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S05G0B0.highPanels =
      [some ⟨⟨29, 100⟩, ⟨1687, 2048⟩, [⟨false, 28070619257510531⟩, ⟨false, 25719791179087088⟩, ⟨false, 23590429987626117⟩, ⟨false, 21660148305516363⟩, ⟨false, 19908928535245770⟩, ⟨false, 18318863297518133⟩, ⟨false, 16873925085888504⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S05G0B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G0B0.c
      ⟨⟨false, 4528295205999174663⟩, ⟨false, 4528295205999174663⟩⟩ ⟨⟨false, 27027893186413201815⟩, ⟨false, 27027893186413201815⟩⟩ ⟨⟨false, 334628584930684255⟩, ⟨false, 334628584930684255⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S05G0B0.highPanels =
      [some ⟨⟨1687, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10753268322169749⟩, ⟨false, 10552382379686020⟩, ⟨false, 10358561232833868⟩, ⟨false, 10169897296995300⟩, ⟨false, 9986233613776687⟩, ⟨false, 9807418313872825⟩, ⟨false, 9633304446044555⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S05G0B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ ⟨6576947, 12500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨15267, 50000⟩ ⟨65267, 100000⟩ supTailN25To31S05G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨29, 100⟩, [(⟨false, 63863918068811608⟩, ⟨false, 162553994321954380⟩), (⟨false, 63989527571136418⟩, ⟨false, 160024636673142556⟩), (⟨false, 64063237028575273⟩, ⟨false, 157597387692301037⟩), (⟨false, 64096201340962477⟩, ⟨false, 155266492345036922⟩), (⟨false, 64097352345825129⟩, ⟨false, 153026578531449337⟩), (⟨false, 64065224032930833⟩, ⟨false, 150872629048520792⟩), (⟨false, 64004475073761152⟩, ⟨false, 148799955731265815⟩)]⟩]
      [some ⟨⟨29, 100⟩, ⟨1687, 2048⟩, [⟨false, 28070619257510531⟩, ⟨false, 25719791179087088⟩, ⟨false, 23590429987626117⟩, ⟨false, 21660148305516363⟩, ⟨false, 19908928535245770⟩, ⟨false, 18318863297518133⟩, ⟨false, 16873925085888504⟩]⟩,
      some ⟨⟨1687, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10753268322169749⟩, ⟨false, 10552382379686020⟩, ⟨false, 10358561232833868⟩, ⟨false, 10169897296995300⟩, ⟨false, 9986233613776687⟩, ⟨false, 9807418313872825⟩, ⟨false, 9633304446044555⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S05G0B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ ⟨6576947, 12500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5222992658980570547⟩ ⟨15267, 50000⟩ ⟨65267, 100000⟩ supTailN25To31S05G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S05G0B0_bds supTailN25To31Sl01_a0_eq supTailN25To31Sl01_endN_eq supTailN25To31Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G0B0.c ⟨⟨false, 4528295205999174663⟩, ⟨false, 4528295205999174663⟩⟩ ⟨⟨false, 27027893186413201815⟩, ⟨false, 27027893186413201815⟩⟩ ⟨⟨false, 334628584930684255⟩, ⟨false, 334628584930684255⟩⟩ ⟨⟨false, 621128401880597127⟩, ⟨false, 621128401880597127⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S05G0B0.lowPanels)) (congrArg₂ List.append supTailN25To31S05G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G0B0.c ⟨⟨false, 4528295205999174663⟩, ⟨false, 4528295205999174663⟩⟩ ⟨⟨false, 27027893186413201815⟩, ⟨false, 27027893186413201815⟩⟩ ⟨⟨false, 334628584930684255⟩, ⟨false, 334628584930684255⟩⟩ ⟨⟨false, 621128401880597127⟩, ⟨false, 621128401880597127⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN25To31S05G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G0B0.c ⟨⟨false, 4528295205999174663⟩, ⟨false, 4528295205999174663⟩⟩ ⟨⟨false, 27027893186413201815⟩, ⟨false, 27027893186413201815⟩⟩ ⟨⟨false, 334628584930684255⟩, ⟨false, 334628584930684255⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S05G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S05G0B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G0B0.c ⟨⟨false, 4528295205999174663⟩, ⟨false, 4528295205999174663⟩⟩ ⟨⟨false, 27027893186413201815⟩, ⟨false, 27027893186413201815⟩⟩ ⟨⟨false, 334628584930684255⟩, ⟨false, 334628584930684255⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S05G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S05G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G0B0.c ⟨⟨false, 4528295205999174663⟩, ⟨false, 4528295205999174663⟩⟩ ⟨⟨false, 27027893186413201815⟩, ⟨false, 27027893186413201815⟩⟩ ⟨⟨false, 334628584930684255⟩, ⟨false, 334628584930684255⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S05G0B0.highPanels))) = []))))))
    supTailN25To31S05G0B0_fin

private theorem supTailN25To31S05G0_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ ⟨6576947, 12500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5222992658980570547⟩ supTailN25To31S05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S05G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S05G0B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S05G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN25To31S05G1_head :
    checkSupportHGroupHeader ⟨131, 40⟩ supTailN25To31S05G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S05G1B0_bds :
    computeSubcellBounds ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ ⟨6576947, 12500000⟩ ⟨false, 5222992658980570547⟩
      ⟨65267, 100000⟩ ⟨165267, 200000⟩ supTailN25To31S05G1B0 =
      some (⟨⟨false, 4685315622032441194⟩, ⟨false, 4685315622032441194⟩⟩, ⟨⟨false, 28563776746995390883⟩, ⟨false, 28563776746995390883⟩⟩, ⟨⟨false, 329852343542994881⟩, ⟨false, 329852343542994881⟩⟩, ⟨⟨false, 616679706343320693⟩, ⟨false, 616679706343320693⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S05G1B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G1B0.c
      ⟨⟨false, 4685315622032441194⟩, ⟨false, 4685315622032441194⟩⟩ ⟨⟨false, 28563776746995390883⟩, ⟨false, 28563776746995390883⟩⟩ ⟨⟨false, 329852343542994881⟩, ⟨false, 329852343542994881⟩⟩ ⟨⟨false, 616679706343320693⟩, ⟨false, 616679706343320693⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S05G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3, 10⟩, [(⟨false, 60537339670926136⟩, ⟨false, 167372429835635284⟩), (⟨false, 60501165324853977⟩, ⟨false, 164769583408930300⟩), (⟨false, 60411897051012552⟩, ⟨false, 162271776356553698⟩), (⟨false, 60281124869864036⟩, ⟨false, 159873081196613797⟩), (⟨false, 60117378432771202⟩, ⟨false, 157567965661695366⟩), (⟨false, 59919650521030981⟩, ⟨false, 155351263692197686⟩), (⟨false, 59692540621850964⟩, ⟨false, 153218148689672539⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S05G1B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G1B0.c
      ⟨⟨false, 4685315622032441194⟩, ⟨false, 4685315622032441194⟩⟩ ⟨⟨false, 28563776746995390883⟩, ⟨false, 28563776746995390883⟩⟩ ⟨⟨false, 329852343542994881⟩, ⟨false, 329852343542994881⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S05G1B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨1687, 2048⟩, [⟨false, 30539291162478173⟩, ⟨false, 28061614369652507⟩, ⟨false, 25807642239554351⟩, ⟨false, 23755856889271582⟩, ⟨false, 21886896755347674⟩, ⟨false, 20183333914186636⟩, ⟨false, 18629474955138619⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S05G1B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G1B0.c
      ⟨⟨false, 4685315622032441194⟩, ⟨false, 4685315622032441194⟩⟩ ⟨⟨false, 28563776746995390883⟩, ⟨false, 28563776746995390883⟩⟩ ⟨⟨false, 329852343542994881⟩, ⟨false, 329852343542994881⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S05G1B0.highPanels =
      [some ⟨⟨1687, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11219492892965119⟩, ⟨false, 11025475109905952⟩, ⟨false, 10836124495996958⟩, ⟨false, 10651372353700754⟩, ⟨false, 10472778458204405⟩, ⟨false, 10298557384380126⟩, ⟨false, 10128586732202095⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S05G1B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ ⟨6576947, 12500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨65267, 100000⟩ ⟨165267, 200000⟩ supTailN25To31S05G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨3, 10⟩, [(⟨false, 60537339670926136⟩, ⟨false, 167372429835635284⟩), (⟨false, 60501165324853977⟩, ⟨false, 164769583408930300⟩), (⟨false, 60411897051012552⟩, ⟨false, 162271776356553698⟩), (⟨false, 60281124869864036⟩, ⟨false, 159873081196613797⟩), (⟨false, 60117378432771202⟩, ⟨false, 157567965661695366⟩), (⟨false, 59919650521030981⟩, ⟨false, 155351263692197686⟩), (⟨false, 59692540621850964⟩, ⟨false, 153218148689672539⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨1687, 2048⟩, [⟨false, 30539291162478173⟩, ⟨false, 28061614369652507⟩, ⟨false, 25807642239554351⟩, ⟨false, 23755856889271582⟩, ⟨false, 21886896755347674⟩, ⟨false, 20183333914186636⟩, ⟨false, 18629474955138619⟩]⟩,
      some ⟨⟨1687, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11219492892965119⟩, ⟨false, 11025475109905952⟩, ⟨false, 10836124495996958⟩, ⟨false, 10651372353700754⟩, ⟨false, 10472778458204405⟩, ⟨false, 10298557384380126⟩, ⟨false, 10128586732202095⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S05G1B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ ⟨6576947, 12500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5222992658980570547⟩ ⟨65267, 100000⟩ ⟨165267, 200000⟩ supTailN25To31S05G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S05G1B0_bds supTailN25To31Sl01_a0_eq supTailN25To31Sl01_endN_eq supTailN25To31Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G1B0.c ⟨⟨false, 4685315622032441194⟩, ⟨false, 4685315622032441194⟩⟩ ⟨⟨false, 28563776746995390883⟩, ⟨false, 28563776746995390883⟩⟩ ⟨⟨false, 329852343542994881⟩, ⟨false, 329852343542994881⟩⟩ ⟨⟨false, 616679706343320693⟩, ⟨false, 616679706343320693⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S05G1B0.lowPanels)) (congrArg₂ List.append supTailN25To31S05G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G1B0.c ⟨⟨false, 4685315622032441194⟩, ⟨false, 4685315622032441194⟩⟩ ⟨⟨false, 28563776746995390883⟩, ⟨false, 28563776746995390883⟩⟩ ⟨⟨false, 329852343542994881⟩, ⟨false, 329852343542994881⟩⟩ ⟨⟨false, 616679706343320693⟩, ⟨false, 616679706343320693⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN25To31S05G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G1B0.c ⟨⟨false, 4685315622032441194⟩, ⟨false, 4685315622032441194⟩⟩ ⟨⟨false, 28563776746995390883⟩, ⟨false, 28563776746995390883⟩⟩ ⟨⟨false, 329852343542994881⟩, ⟨false, 329852343542994881⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S05G1B0.highPanels)) (congrArg₂ List.append supTailN25To31S05G1B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G1B0.c ⟨⟨false, 4685315622032441194⟩, ⟨false, 4685315622032441194⟩⟩ ⟨⟨false, 28563776746995390883⟩, ⟨false, 28563776746995390883⟩⟩ ⟨⟨false, 329852343542994881⟩, ⟨false, 329852343542994881⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S05G1B0.highPanels)) (congrArg₂ List.append supTailN25To31S05G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G1B0.c ⟨⟨false, 4685315622032441194⟩, ⟨false, 4685315622032441194⟩⟩ ⟨⟨false, 28563776746995390883⟩, ⟨false, 28563776746995390883⟩⟩ ⟨⟨false, 329852343542994881⟩, ⟨false, 329852343542994881⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S05G1B0.highPanels))) = []))))))
    supTailN25To31S05G1B0_fin

private theorem supTailN25To31S05G1_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ ⟨6576947, 12500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5222992658980570547⟩ supTailN25To31S05G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S05G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S05G1B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S05G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN25To31S05G2_head :
    checkSupportHGroupHeader ⟨131, 40⟩ supTailN25To31S05G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S05G2B0_bds :
    computeSubcellBounds ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ ⟨6576947, 12500000⟩ ⟨false, 5222992658980570547⟩
      ⟨165267, 200000⟩ ⟨1, 1⟩ supTailN25To31S05G2B0 =
      some (⟨⟨false, 4787965295859378566⟩, ⟨false, 4787965295859378566⟩⟩, ⟨⟨false, 28893140977077602595⟩, ⟨false, 28893140977077602595⟩⟩, ⟨⟨false, 321626523921277128⟩, ⟨false, 321626523921277128⟩⟩, ⟨⟨false, 608941816498743078⟩, ⟨false, 608941816498743078⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S05G2B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G2B0.c
      ⟨⟨false, 4787965295859378566⟩, ⟨false, 4787965295859378566⟩⟩ ⟨⟨false, 28893140977077602595⟩, ⟨false, 28893140977077602595⟩⟩ ⟨⟨false, 321626523921277128⟩, ⟨false, 321626523921277128⟩⟩ ⟨⟨false, 608941816498743078⟩, ⟨false, 608941816498743078⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S05G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1513, 6400⟩, [(⟨false, 38060359352802134⟩, ⟨false, 161701838079645987⟩), (⟨false, 38444697144763507⟩, ⟨false, 159658196549718107⟩), (⟨false, 38785011695183190⟩, ⟨false, 157674357917733431⟩), (⟨false, 39084272863035293⟩, ⟨false, 155747882688562189⟩), (⟨false, 39345302748380452⟩, ⟨false, 153876502717338527⟩), (⟨false, 39570760648380141⟩, ⟨false, 152058131580967154⟩), (⟨false, 39763127531308430⟩, ⟨false, 150290773342143419⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S05G2B0_low1 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G2B0.c
      ⟨⟨false, 4787965295859378566⟩, ⟨false, 4787965295859378566⟩⟩ ⟨⟨false, 28893140977077602595⟩, ⟨false, 28893140977077602595⟩⟩ ⟨⟨false, 321626523921277128⟩, ⟨false, 321626523921277128⟩⟩ ⟨⟨false, 608941816498743078⟩, ⟨false, 608941816498743078⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S05G2B0.lowPanels =
      [some ⟨⟨1513, 6400⟩, ⟨31, 100⟩, [(⟨false, 20487152396982393⟩, ⟨false, 8329412077791901⟩), (⟨false, 19908168421896384⟩, ⟨false, 7695096080294894⟩), (⟨false, 19321260117617900⟩, ⟨false, 7110571064544702⟩), (⟨false, 18730166395102246⟩, ⟨false, 6571825344482918⟩), (⟨false, 18138132765252155⟩, ⟨false, 6075177793575196⟩), (⟨false, 17547963975378405⟩, ⟨false, 5617250076508953⟩), (⟨false, 16962071472307111⟩, ⟨false, 5194941252354540⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S05G2B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G2B0.c
      ⟨⟨false, 4787965295859378566⟩, ⟨false, 4787965295859378566⟩⟩ ⟨⟨false, 28893140977077602595⟩, ⟨false, 28893140977077602595⟩⟩ ⟨⟨false, 321626523921277128⟩, ⟨false, 321626523921277128⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S05G2B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨1683, 2048⟩, [⟨false, 31353715799488879⟩, ⟨false, 28854643607206330⟩, ⟨false, 26575713500496234⟩, ⟨false, 24496348404884963⟩, ⟨false, 22597968776373831⟩, ⟨false, 20863793356725353⟩, ⟨false, 19278660229536065⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S05G2B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G2B0.c
      ⟨⟨false, 4787965295859378566⟩, ⟨false, 4787965295859378566⟩⟩ ⟨⟨false, 28893140977077602595⟩, ⟨false, 28893140977077602595⟩⟩ ⟨⟨false, 321626523921277128⟩, ⟨false, 321626523921277128⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S05G2B0.highPanels =
      [some ⟨⟨1683, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11920161977373821⟩, ⟨false, 11730104992830971⟩, ⟨false, 11544335795363528⟩, ⟨false, 11362742138522003⟩, ⟨false, 11185214924808719⟩, ⟨false, 11013167845058218⟩, ⟨false, 10845345508703328⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S05G2B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ ⟨6576947, 12500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨165267, 200000⟩ ⟨1, 1⟩ supTailN25To31S05G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1513, 6400⟩, [(⟨false, 38060359352802134⟩, ⟨false, 161701838079645987⟩), (⟨false, 38444697144763507⟩, ⟨false, 159658196549718107⟩), (⟨false, 38785011695183190⟩, ⟨false, 157674357917733431⟩), (⟨false, 39084272863035293⟩, ⟨false, 155747882688562189⟩), (⟨false, 39345302748380452⟩, ⟨false, 153876502717338527⟩), (⟨false, 39570760648380141⟩, ⟨false, 152058131580967154⟩), (⟨false, 39763127531308430⟩, ⟨false, 150290773342143419⟩)]⟩,
      some ⟨⟨1513, 6400⟩, ⟨31, 100⟩, [(⟨false, 20487152396982393⟩, ⟨false, 8329412077791901⟩), (⟨false, 19908168421896384⟩, ⟨false, 7695096080294894⟩), (⟨false, 19321260117617900⟩, ⟨false, 7110571064544702⟩), (⟨false, 18730166395102246⟩, ⟨false, 6571825344482918⟩), (⟨false, 18138132765252155⟩, ⟨false, 6075177793575196⟩), (⟨false, 17547963975378405⟩, ⟨false, 5617250076508953⟩), (⟨false, 16962071472307111⟩, ⟨false, 5194941252354540⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨1683, 2048⟩, [⟨false, 31353715799488879⟩, ⟨false, 28854643607206330⟩, ⟨false, 26575713500496234⟩, ⟨false, 24496348404884963⟩, ⟨false, 22597968776373831⟩, ⟨false, 20863793356725353⟩, ⟨false, 19278660229536065⟩]⟩,
      some ⟨⟨1683, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11920161977373821⟩, ⟨false, 11730104992830971⟩, ⟨false, 11544335795363528⟩, ⟨false, 11362742138522003⟩, ⟨false, 11185214924808719⟩, ⟨false, 11013167845058218⟩, ⟨false, 10845345508703328⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S05G2B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ ⟨6576947, 12500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5222992658980570547⟩ ⟨165267, 200000⟩ ⟨1, 1⟩ supTailN25To31S05G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S05G2B0_bds supTailN25To31Sl01_a0_eq supTailN25To31Sl01_endN_eq supTailN25To31Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G2B0.c ⟨⟨false, 4787965295859378566⟩, ⟨false, 4787965295859378566⟩⟩ ⟨⟨false, 28893140977077602595⟩, ⟨false, 28893140977077602595⟩⟩ ⟨⟨false, 321626523921277128⟩, ⟨false, 321626523921277128⟩⟩ ⟨⟨false, 608941816498743078⟩, ⟨false, 608941816498743078⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S05G2B0.lowPanels)) (congrArg₂ List.append supTailN25To31S05G2B0_low0 (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G2B0.c ⟨⟨false, 4787965295859378566⟩, ⟨false, 4787965295859378566⟩⟩ ⟨⟨false, 28893140977077602595⟩, ⟨false, 28893140977077602595⟩⟩ ⟨⟨false, 321626523921277128⟩, ⟨false, 321626523921277128⟩⟩ ⟨⟨false, 608941816498743078⟩, ⟨false, 608941816498743078⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S05G2B0.lowPanels)) (congrArg₂ List.append supTailN25To31S05G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G2B0.c ⟨⟨false, 4787965295859378566⟩, ⟨false, 4787965295859378566⟩⟩ ⟨⟨false, 28893140977077602595⟩, ⟨false, 28893140977077602595⟩⟩ ⟨⟨false, 321626523921277128⟩, ⟨false, 321626523921277128⟩⟩ ⟨⟨false, 608941816498743078⟩, ⟨false, 608941816498743078⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S05G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G2B0.c ⟨⟨false, 4787965295859378566⟩, ⟨false, 4787965295859378566⟩⟩ ⟨⟨false, 28893140977077602595⟩, ⟨false, 28893140977077602595⟩⟩ ⟨⟨false, 321626523921277128⟩, ⟨false, 321626523921277128⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S05G2B0.highPanels)) (congrArg₂ List.append supTailN25To31S05G2B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G2B0.c ⟨⟨false, 4787965295859378566⟩, ⟨false, 4787965295859378566⟩⟩ ⟨⟨false, 28893140977077602595⟩, ⟨false, 28893140977077602595⟩⟩ ⟨⟨false, 321626523921277128⟩, ⟨false, 321626523921277128⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S05G2B0.highPanels)) (congrArg₂ List.append supTailN25To31S05G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ supTailN25To31S05G2B0.c ⟨⟨false, 4787965295859378566⟩, ⟨false, 4787965295859378566⟩⟩ ⟨⟨false, 28893140977077602595⟩, ⟨false, 28893140977077602595⟩⟩ ⟨⟨false, 321626523921277128⟩, ⟨false, 321626523921277128⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S05G2B0.highPanels))) = []))))))
    supTailN25To31S05G2B0_fin

private theorem supTailN25To31S05G2_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨469, 160⟩ ⟨131, 40⟩ ⟨181, 20⟩ ⟨6576947, 12500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5222992658980570547⟩ supTailN25To31S05G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S05G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S05G2B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S05G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN25To31Strip05_ok :
    checkSupportStripSpec [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip05 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN25To31Strip05_head supTailN25To31Strip05_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN25To31S05G0, supTailN25To31S05G1, supTailN25To31S05G2] at hgrp
  cases hgrp with
  | head => exact supTailN25To31S05G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN25To31S05G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN25To31S05G2_ok
      | tail _ hgrp =>
        nomatch hgrp

end BerryEsseen
