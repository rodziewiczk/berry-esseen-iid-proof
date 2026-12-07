module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p40 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨40, 100⟩, pU := ⟨41, 100⟩,
    lamMax := ⟨188991, 500000⟩, d0 := ⟨146419, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨417239, 1000000⟩, outer1 := ⟨533703, 1000000⟩,
    hMinus := ⟨1716767, 1000000⟩, hPlus := ⟨1600379, 1000000⟩,
    dCap := ⟨1114243, 1000000⟩,
    bCharge := ⟨439, 250000⟩, gCharge := ⟨1519597, 200000⟩, hCharge := ⟨45988, 15625⟩,
    gapA := ⟨249213, 500000⟩, gapB := ⟨216829, 250000⟩,
    quads := [
    { a := ⟨false, 408659, 500000⟩, fPlus := ⟨false, 49149, 125000⟩, fMinus := ⟨false, 660013, 1000000⟩, qBudget := ⟨404763, 1000000⟩ },
    { a := ⟨false, 34707, 40000⟩, fPlus := ⟨false, 49149, 125000⟩, fMinus := ⟨false, 660013, 1000000⟩, qBudget := ⟨237067, 500000⟩ },
    { a := ⟨false, 817627, 1000000⟩, fPlus := ⟨false, 196567, 500000⟩, fMinus := ⟨false, 8253, 12500⟩, qBudget := ⟨405013, 1000000⟩ },
    { a := ⟨false, 434007, 500000⟩, fPlus := ⟨false, 196567, 500000⟩, fMinus := ⟨false, 8253, 12500⟩, qBudget := ⟨237199, 500000⟩ },
    { a := ⟨false, 357983, 500000⟩, fPlus := ⟨false, 4887, 12500⟩, fMinus := ⟨false, 167203, 250000⟩, qBudget := ⟨207229, 500000⟩ },
    { a := ⟨false, 380607, 500000⟩, fPlus := ⟨false, 4887, 12500⟩, fMinus := ⟨false, 167203, 250000⟩, qBudget := ⟨121091, 250000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 94107, 1000000⟩, ⟨false, 253257, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p40 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_b0_p40_eq :
    sqN_b0_p40 = sqrtCheckedF (DInterval.ofNat spec_b0_p40.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p40 : ProbSlabCache :=
  { n := 12, pL := ⟨40, 100⟩, pU := ⟨41, 100⟩,
    massTbl := [(⟨false, 2051274964429339⟩, ⟨false, 2509659166022728⟩), (⟨false, 17105547161003976⟩, ⟨false, 20077273328181828⟩), (⟨false, 65377981098413478⟩, ⟨false, 73616668870000014⟩), (⟨false, 151440521188415360⟩, ⟨false, 163592597488888920⟩), (⟨false, 236786238637818705⟩, ⟨false, 245388896233333380⟩), (⟨false, 261748155982222008⟩, ⟨false, 263274190756626456⟩), (⟨false, 203581899097283784⟩, ⟨false, 213445459737716976⟩), (⟨false, 116332513769876184⟩, ⟨false, 127137005073797400⟩), (⟨false, 48471880737448080⟩, ⟨false, 55218402627391080⟩), (⟨false, 14362038737021580⟩, ⟨false, 17054271244618080⟩), (⟨false, 2872407747404316⟩, ⟨false, 3555381971335656⟩), (⟨false, 348170636049000⟩, ⟨false, 449216212094808⟩), (⟨false, 19342813113834⟩, ⟨false, 26013933186281⟩)],
    cumHiTbl := [⟨false, 2509659166022728⟩, ⟨false, 22586932494204556⟩, ⟨false, 96203601364204570⟩, ⟨false, 259796198853093490⟩, ⟨false, 505185095086426870⟩, ⟨false, 766933251068649670⟩, ⟨false, 970515150165934378⟩, ⟨false, 1086847663935811354⟩, ⟨false, 1135319544673260424⟩, ⟨false, 1149681583410282444⟩, ⟨false, 1152553991157686892⟩, ⟨false, 1152902161793735916⟩, ⟨false, 1152921504606849751⟩],
    cdfMidTbl := [⟨⟨false, 2269882248971157⟩, ⟨false, 2269882248971158⟩⟩, ⟨⟨false, 20810433055693545⟩, ⟨false, 20810433055693558⟩⟩, ⟨⟨false, 90220646369935785⟩, ⟨false, 90220646369935864⟩⟩, ⟨⟨false, 247706004309813005⟩, ⟨false, 247706004309813304⟩⟩, ⟨⟨false, 488896815104288690⟩, ⟨false, 488896815104289484⟩⟩, ⟨⟨false, 751571849381297450⟩, ⟨false, 751571849381299036⟩⟩, ⟨⟨false, 960166729542451706⟩, ⟨false, 960166729542454216⟩⟩, ⟨⟨false, 1081867944138274898⟩, ⟨false, 1081867944138278200⟩⟩, ⟨⟨false, 1133642095305615368⟩, ⟨false, 1133642095305619165⟩⟩, ⟨⟨false, 1149304863725987188⟩, ⟨false, 1149304863725991425⟩⟩, ⟨⟨false, 1152503227361407636⟩, ⟨false, 1152503227361411939⟩⟩, ⟨⟨false, 1152899052349137280⟩, ⟨false, 1152899052349141607⟩⟩, ⟨⟨false, 1152921504606844634⟩, ⟨false, 1152921504606848962⟩⟩] }

private theorem rc0_b0_p40_eq :
    rc0_b0_p40 = buildProbSlabCache spec_b0_p40.n
      spec_b0_p40.rootBoxShift.pL spec_b0_p40.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p40_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_1 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 0
      spec_b0_p40.rootBoxShift t_b0_p40_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_2 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 1
      spec_b0_p40.rootBoxShift t_b0_p40_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_3 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 2
      spec_b0_p40.rootBoxShift t_b0_p40_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_4 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 3
      spec_b0_p40.rootBoxShift t_b0_p40_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_5 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_6 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_7 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_8 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 117292761236978287⟩), (false, ⟨false, 108914706862908409⟩), (false, ⟨false, 104725679675873470⟩), (false, ⟨false, 102631166082356001⟩), (false, ⟨false, 101583909285597266⟩), (false, ⟨false, 101060280887217899⟩), (true, ⟨false, 117292761236978287⟩), (true, ⟨false, 108914706862908409⟩), (true, ⟨false, 104725679675873470⟩), (true, ⟨false, 102631166082356001⟩), (true, ⟨false, 101583909285597266⟩), (true, ⟨false, 101060280887217899⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 10651026], [0, 0, 0, 10397370], [0, 0, 0, 10143714], [0, 0, 0, 9890058], [0, 0, 0, 9636401]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9111635], [0, 0, 0, 8857978], [0, 0, 0, 8604322], [0, 0, 0, 8350666], [0, 0, 0, 8097010]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p40_8 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨188991, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_9 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7337972], [0, 0, 0, 7158874], [0, 0, 0, 6979775], [0, 0, 0, 6800677], [0, 0, 0, 6621579]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 10600535], [0, 0, 0, 10473707], [0, 0, 0, 10346879], [0, 0, 0, 10220050], [0, 0, 0, 10093222]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7557354], [0, 0, 0, 7467805], [0, 0, 0, 7378256], [0, 0, 0, 7288707], [0, 0, 0, 7199157]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 6, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17410987], [0, 0, 0, 17225297], [0, 0, 0, 17039608], [0, 0, 0, 16853919], [0, 0, 0, 16668230]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 10062815], [0, 0, 0, 9935987], [0, 0, 0, 9809159], [0, 0, 0, 9682330], [0, 0, 0, 9555502]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7177811], [0, 0, 0, 7088262], [0, 0, 0, 6998713], [0, 0, 0, 6909164], [0, 0, 0, 6819615]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))

private theorem ok_b0_p40_9 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨28, 64⟩, uShiftU := ⟨29, 64⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_10 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9318560], [0, 0, 0, 9064904], [0, 0, 0, 8811248], [0, 0, 0, 8557591], [0, 0, 0, 8303935]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9525629], [0, 0, 0, 9398801], [0, 0, 0, 9271972], [0, 0, 0, 9145144], [0, 0, 0, 9018316]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6798644], [0, 0, 0, 6709095], [0, 0, 0, 6619546], [0, 0, 0, 6529997], [0, 0, 0, 6440448]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8988977], [0, 0, 0, 8862148], [0, 0, 0, 8735320], [0, 0, 0, 8608492], [0, 0, 0, 8481664]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6419853], [0, 0, 0, 6330303], [0, 0, 0, 6240754], [0, 0, 0, 6151205], [0, 0, 0, 6061656]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))

private theorem ok_b0_p40_10 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨29, 64⟩, uShiftU := ⟨30, 64⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_11 : SlimCountTreeJ := .split 3 t_b0_p40_9 t_b0_p40_10

private theorem ok_b0_p40_11 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨28, 64⟩, uShiftU := ⟨29, 64⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨29, 64⟩, uShiftU := ⟨30, 64⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_9 ok_b0_p40_10

private def t_b0_p40_12 : SlimCountTreeJ := .split 1 t_b0_p40_8 t_b0_p40_11

private theorem ok_b0_p40_12 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨188991, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_8 ok_b0_p40_11

private def t_b0_p40_13 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 114110533068730744⟩), (false, ⟨false, 109355927524200296⟩), (false, ⟨false, 106978624751935072⟩), (false, ⟨false, 105789973365802460⟩), (false, ⟨false, 105641391942535883⟩), (false, ⟨false, 105567101230902595⟩), (false, ⟨false, 105529955875085951⟩), (true, ⟨false, 114110533068730744⟩), (true, ⟨false, 109355927524200296⟩), (true, ⟨false, 106978624751935072⟩), (true, ⟨false, 105789973365802460⟩), (true, ⟨false, 105641391942535883⟩), (true, ⟨false, 105567101230902595⟩), (true, ⟨false, 105529955875085951⟩)], [(false, ⟨false, 105504191725702385⟩), (true, ⟨false, 105504191725702385⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 4351148], [0, 0, 0, 4221119], [0, 0, 0, 4091089], [0, 0, 0, 3961059], [0, 0, 0, 3831029]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 124996689373552609⟩), (false, ⟨false, 116068354418298851⟩), (false, ⟨false, 111604186940671972⟩), (false, ⟨false, 109372103201858532⟩), (false, ⟨false, 109093092734506852⟩), (false, ⟨false, 108953587500831012⟩), (true, ⟨false, 124996689373552609⟩), (true, ⟨false, 116068354418298851⟩), (true, ⟨false, 111604186940671972⟩), (true, ⟨false, 109372103201858532⟩), (true, ⟨false, 109093092734506852⟩), (true, ⟨false, 108953587500831012⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 5941812], [0, 0, 0, 5767070], [0, 0, 0, 5592328], [0, 0, 0, 5417586], [0, 0, 0, 5242843]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [8], 5, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 6905378], [0, 0, 0, 6657891], [0, 0, 0, 6410404], [0, 0, 0, 6162917], [0, 0, 0, 5915430]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩))))

private theorem ok_b0_p40_13 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨188991, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_14 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8246498], [0, 0, 0, 7992842], [0, 0, 0, 7739186], [0, 0, 0, 7485529], [0, 0, 0, 7231873]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8452857], [0, 0, 0, 8326029], [0, 0, 0, 8199201], [0, 0, 0, 8072373], [0, 0, 0, 7945545]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6041432], [0, 0, 0, 5951883], [0, 0, 0, 5862334], [0, 0, 0, 5772784], [0, 0, 0, 5683235]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7917248], [0, 0, 0, 7790420], [0, 0, 0, 7663592], [0, 0, 0, 7536764], [0, 0, 0, 7409935]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5663374], [0, 0, 0, 5573825], [0, 0, 0, 5484276], [0, 0, 0, 5394726], [0, 0, 0, 5305177]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))

private theorem ok_b0_p40_14 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 64⟩, uShiftU := ⟨31, 64⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_15 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5019114], [0, 0, 0, 4844371], [0, 0, 0, 4669629], [0, 0, 0, 4494887], [0, 0, 0, 4320145]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7382173], [0, 0, 0, 7255345], [0, 0, 0, 7128517], [0, 0, 0, 7001689], [0, 0, 0, 6874861]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5285692], [0, 0, 0, 5196142], [0, 0, 0, 5106593], [0, 0, 0, 5017044], [0, 0, 0, 4927495]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 6847633], [0, 0, 0, 6720804], [0, 0, 0, 6593976], [0, 0, 0, 6467148], [0, 0, 0, 6340320]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4908385], [0, 0, 0, 4818836], [0, 0, 0, 4729287], [0, 0, 0, 4639738], [0, 0, 0, 4550189]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))

private theorem ok_b0_p40_15 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 64⟩, uShiftU := ⟨32, 64⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_16 : SlimCountTreeJ := .split 3 t_b0_p40_14 t_b0_p40_15

private theorem ok_b0_p40_16 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 64⟩, uShiftU := ⟨31, 64⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 64⟩, uShiftU := ⟨32, 64⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_14 ok_b0_p40_15

private def t_b0_p40_17 : SlimCountTreeJ := .split 1 t_b0_p40_13 t_b0_p40_16

private theorem ok_b0_p40_17 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨188991, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_13 ok_b0_p40_16

private def t_b0_p40_18 : SlimCountTreeJ := .split 3 t_b0_p40_12 t_b0_p40_17

private theorem ok_b0_p40_18 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_12 ok_b0_p40_17

private def t_b0_p40_19 : SlimCountTreeJ := .split 3 t_b0_p40_7 t_b0_p40_18

private theorem ok_b0_p40_19 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_7 ok_b0_p40_18

private def t_b0_p40_20 : SlimCountTreeJ := .split 3 t_b0_p40_6 t_b0_p40_19

private theorem ok_b0_p40_20 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_6 ok_b0_p40_19

private def t_b0_p40_21 : SlimCountTreeJ := .split 3 t_b0_p40_5 t_b0_p40_20

private theorem ok_b0_p40_21 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_5 ok_b0_p40_20

private def t_b0_p40_22 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_22 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_23 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_23 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_23 = true := by
  prawitz_kernel_rfl

private def pc_b0_p40_24 : ProbSlabCache :=
  { n := 12, pL := ⟨80, 200⟩, pU := ⟨81, 200⟩,
    massTbl := [(⟨false, 2269882248971157⟩, ⟨false, 2509659166022728⟩), (⟨false, 18540550806722388⟩, ⟨false, 20077273328181828⟩), (⟨false, 69410213314242240⟩, ⟨false, 73616668870000014⟩), (⟨false, 157485357939877220⟩, ⟨false, 163592597488888920⟩), (⟨false, 241190810794475685⟩, ⟨false, 245388896233333380⟩), (⟨false, 261748155982222008⟩, ⟨false, 262675034277009552⟩), (⟨false, 203581899097283784⟩, ⟨false, 208594880161155180⟩), (⟨false, 116332513769876184⟩, ⟨false, 121701214595823984⟩), (⟨false, 48471880737448080⟩, ⟨false, 51774151167340965⟩), (⟨false, 14362038737021580⟩, ⟨false, 15662768420372260⟩), (⟨false, 2872407747404316⟩, ⟨false, 3198363635420514⟩), (⟨false, 348170636049000⟩, ⟨false, 395824987729668⟩), (⟨false, 19342813113834⟩, ⟨false, 22452257707355⟩)],
    cumHiTbl := [⟨false, 2509659166022728⟩, ⟨false, 22586932494204556⟩, ⟨false, 96203601364204570⟩, ⟨false, 259796198853093490⟩, ⟨false, 505185095086426870⟩, ⟨false, 766933251068649670⟩, ⟨false, 970515150165934378⟩, ⟨false, 1086847663935811354⟩, ⟨false, 1135319544673260424⟩, ⟨false, 1149681583410282444⟩, ⟨false, 1152553991157686892⟩, ⟨false, 1152902161793735916⟩, ⟨false, 1152921504606849751⟩],
    cdfMidTbl := [⟨⟨false, 2387012291199935⟩, ⟨false, 2387012291199936⟩⟩, ⟨⟨false, 21682860603326603⟩, ⟨false, 21682860603326616⟩⟩, ⟨⟨false, 93174382278590843⟩, ⟨false, 93174382278590988⟩⟩, ⟨⟨false, 253706251033368363⟩, ⟨false, 253706251033368728⟩⟩, ⟨⟨false, 497022859637628213⟩, ⟨false, 497022859637629073⟩⟩, ⟨⟨false, 759275405145817581⟩, ⟨false, 759275405145819233⟩⟩, ⟨⟨false, 965383228568222793⟩, ⟨false, 965383228568225369⟩⟩, ⟨⟨false, 1084391093138482161⟩, ⟨false, 1084391093138485529⟩⟩, ⟨⟨false, 1134496391767696836⟩, ⟨false, 1134496391767700699⟩⟩, ⟨⟨false, 1149497699214100356⟩, ⟨false, 1149497699214104659⟩⟩, ⟨⟨false, 1152529344191762646⟩, ⟨false, 1152529344191767081⟩⟩, ⟨⟨false, 1152900660160879134⟩, ⟨false, 1152900660160883593⟩⟩, ⟨⟨false, 1152921504606844181⟩, ⟨false, 1152921504606848641⟩⟩] }

private theorem pc_b0_p40_24_eq :
    pc_b0_p40_24 = buildProbSlabCache spec_b0_p40.n ⟨80, 200⟩ ⟨81, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p40_25 : ProbSlabCache :=
  { n := 12, pL := ⟨81, 200⟩, pU := ⟨82, 200⟩,
    massTbl := [(⟨false, 2051274964429339⟩, ⟨false, 2269882248971158⟩), (⟨false, 17105547161003976⟩, ⟨false, 18540550806722400⟩), (⟨false, 65377981098413478⟩, ⟨false, 69410213314242306⟩), (⟨false, 151440521188415360⟩, ⟨false, 157485357939877440⟩), (⟨false, 236786238637818705⟩, ⟨false, 241190810794476180⟩), (⟨false, 262675034277008760⟩, ⟨false, 263274190756626456⟩), (⟨false, 208594880161154256⟩, ⟨false, 213445459737716976⟩), (⟨false, 121701214595823192⟩, ⟨false, 127137005073797400⟩), (⟨false, 51774151167340470⟩, ⟨false, 55218402627391080⟩), (⟨false, 15662768420371820⟩, ⟨false, 17054271244618080⟩), (⟨false, 3198363635420448⟩, ⟨false, 3555381971335656⟩), (⟨false, 395824987729644⟩, ⟨false, 449216212094808⟩), (⟨false, 22452257707354⟩, ⟨false, 26013933186281⟩)],
    cumHiTbl := [⟨false, 2269882248971158⟩, ⟨false, 20810433055693558⟩, ⟨false, 90220646369935864⟩, ⟨false, 247706004309813304⟩, ⟨false, 488896815104289484⟩, ⟨false, 751571849381299036⟩, ⟨false, 960166729542454216⟩, ⟨false, 1081867944138278200⟩, ⟨false, 1133642095305619165⟩, ⟨false, 1149304863725991425⟩, ⟨false, 1152503227361411939⟩, ⟨false, 1152899052349141607⟩, ⟨false, 1152921504606848962⟩],
    cdfMidTbl := [⟨⟨false, 2158042513398309⟩, ⟨false, 2158042513398311⟩⟩, ⟨⟨false, 19968722497394469⟩, ⟨false, 19968722497394507⟩⟩, ⟨⟨false, 87341189187911589⟩, ⟨false, 87341189187911759⟩⟩, ⟨⟨false, 241795648689378549⟩, ⟨false, 241795648689378939⟩⟩, ⟨⟨false, 480809036968547019⟩, ⟨false, 480809036968547904⟩⟩, ⟨⟨false, 743824613606551539⟩, ⟨false, 743824613606553216⟩⟩, ⟨⟨false, 954865944790773231⟩, ⟨false, 954865944790775832⟩⟩, ⟨⟨false, 1079277290118180831⟩, ⟨false, 1079277290118184224⟩⟩, ⟨⟨false, 1132755795625478691⟩, ⟨false, 1132755795625482579⟩⟩, ⟨⟨false, 1149102718077779571⟩, ⟨false, 1149102718077783899⟩⟩, ⟨⟨false, 1152475564102747947⟩, ⟨false, 1152475564102752407⟩⟩, ⟨⟨false, 1152897331576526115⟩, ⟨false, 1152897331576530599⟩⟩, ⟨⟨false, 1152921504606844625⟩, ⟨false, 1152921504606849110⟩⟩] }

private theorem pc_b0_p40_25_eq :
    pc_b0_p40_25 = buildProbSlabCache spec_b0_p40.n ⟨81, 200⟩ ⟨82, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p40_26 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7669207], [0, 0, 0, 6628968], [0, 0, 0, 5588730], [0, 0, 0, 4548492], [0, 0, 0, 3508253]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 15458614], [0, 0, 0, 14443989], [0, 0, 0, 13429364], [0, 0, 0, 12414739], [0, 0, 0, 11400114]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7889669], [0, 0, 0, 7173276], [0, 0, 0, 6456883], [0, 0, 0, 5740490], [0, 0, 0, 5024097]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) .leafJointInward)

private theorem ok_b0_p40_26 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_24 spec_b0_p40 4
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_27 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_27 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 4
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_27 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_28 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_28 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 4
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_29 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3721518], [0, 0, 0, 3658473], [0, 0, 0, 3595429], [0, 0, 0, 3532385], [0, 0, 0, 3484073]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4408863], [0, 0, 0, 4528307], [0, 0, 0, 4647751], [0, 0, 0, 4767195], [0, 0, 0, 4886639]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))))

private theorem ok_b0_p40_29 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 4
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_30 : SlimCountTreeJ := .split 3 t_b0_p40_28 t_b0_p40_29

private theorem ok_b0_p40_30 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 4
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_28 ok_b0_p40_29

private def t_b0_p40_31 : SlimCountTreeJ := .split 3 t_b0_p40_27 t_b0_p40_30

private theorem ok_b0_p40_31 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 4
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_27 ok_b0_p40_30

private def t_b0_p40_32 : SlimCountTreeJ := .split 0 t_b0_p40_26 t_b0_p40_31

private theorem ok_b0_p40_32 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_32 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p40_24_eq pc_b0_p40_25_eq ok_b0_p40_26 ok_b0_p40_31

private def t_b0_p40_33 : SlimCountTreeJ := .split 3 t_b0_p40_23 t_b0_p40_32

private theorem ok_b0_p40_33 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_33 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_23 ok_b0_p40_32

private def t_b0_p40_34 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward)

private theorem ok_b0_p40_34 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨566973, 4000000⟩, lamU := ⟨755964, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_34 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_35 : SlimCountTreeJ := .split 1 t_b0_p40_33 t_b0_p40_34

private theorem ok_b0_p40_35 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨566973, 4000000⟩, lamU := ⟨755964, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_33 ok_b0_p40_34

private def t_b0_p40_36 : SlimCountTreeJ := .split 3 t_b0_p40_22 t_b0_p40_35

private theorem ok_b0_p40_36 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_22 ok_b0_p40_35

private def t_b0_p40_37 : SlimCountTreeJ := .split 1 t_b0_p40_21 t_b0_p40_36

private theorem ok_b0_p40_37 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_21 ok_b0_p40_36

private def t_b0_p40_38 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 7, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 1737134], [0, 0, 0, 2478790], [0, 0, 0, 3269467], [0, 0, 0, 4060144], [0, 0, 0, 4850822]⟩) (.active ⟨[0, 0, 0, 1603036], [0, 0, 0, 861381], [0, 0, 0, 70704], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3294329], [0, 0, 0, 4531779], [0, 0, 0, 5933272], [0, 0, 0, 7334765], [0, 0, 0, 8736258]⟩) (.active ⟨[0, 0, 0, 6284], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2262105], [0, 0, 0, 3205000], [0, 0, 0, 4236567], [0, 0, 0, 5268134], [0, 0, 0, 6299701]⟩) (.active ⟨[0, 0, 0, 1059381], [0, 0, 0, 116486], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))

private theorem ok_b0_p40_38 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_39 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p40_39 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_39 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_40 : SlimCountTreeJ := .split 3 t_b0_p40_38 t_b0_p40_39

private theorem ok_b0_p40_40 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_40 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_38 ok_b0_p40_39

private def t_b0_p40_41 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4737786], [0, 0, 0, 5466703], [0, 0, 0, 6431885], [0, 0, 0, 7397067], [0, 0, 0, 8362250]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3425178], [0, 0, 0, 3820516], [0, 0, 0, 4215855], [0, 0, 0, 4611194], [0, 0, 0, 5006532]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5073294], [0, 0, 0, 5682524], [0, 0, 0, 6654181], [0, 0, 0, 7625837], [0, 0, 0, 8597493]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5054614], [0, 0, 0, 5647558], [0, 0, 0, 6614763], [0, 0, 0, 7581969], [0, 0, 0, 8549175]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 92899012112899703⟩), (false, ⟨false, 92537179783046698⟩), (false, ⟨false, 92356263618120196⟩), (false, ⟨false, 92333649097504383⟩), (true, ⟨false, 69471807331776784⟩), (true, ⟨false, 63682490054128718⟩), (true, ⟨false, 60787831415304685⟩), (true, ⟨false, 60425999085451681⟩), (true, ⟨false, 60245082920525179⟩), (true, ⟨false, 60199853879293553⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 3652559], [0, 0, 0, 4050549], [0, 0, 0, 4448540], [0, 0, 0, 4846530], [0, 0, 0, 5244521]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3494412], [0, 0, 0, 3890580], [0, 0, 0, 4286747], [0, 0, 0, 4682915], [0, 0, 0, 5079082]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))) .leafJointInward)

private theorem ok_b0_p40_41 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_24 spec_b0_p40 4
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_41 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_42 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4757815], [0, 0, 0, 5471540], [0, 0, 0, 6427093], [0, 0, 0, 7382645], [0, 0, 0, 8338198]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4439620], [0, 0, 0, 4955404], [0, 0, 0, 5471187], [0, 0, 0, 5986971], [0, 0, 0, 6502754]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5085636], [0, 0, 0, 5681834], [0, 0, 0, 6644344], [0, 0, 0, 7606853], [0, 0, 0, 8569363]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5081283], [0, 0, 0, 5350830], [0, 0, 0, 5829616], [0, 0, 0, 6308402], [0, 0, 0, 6787189]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4848507], [0, 0, 0, 5196118], [0, 0, 0, 5543729], [0, 0, 0, 5891340], [0, 0, 0, 6238951]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3445864], [0, 0, 0, 3837258], [0, 0, 0, 4228652], [0, 0, 0, 4620047], [0, 0, 0, 5011441]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) .leafJointInward)

private theorem ok_b0_p40_42 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 4
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_42 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_43 : SlimCountTreeJ := .split 0 t_b0_p40_41 t_b0_p40_42

private theorem ok_b0_p40_43 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_43 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p40_24_eq pc_b0_p40_25_eq ok_b0_p40_41 ok_b0_p40_42

private def t_b0_p40_44 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 3927478], [0, 0, 0, 4538257], [0, 0, 0, 5149036], [0, 0, 0, 5759816], [0, 0, 0, 6370595]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5011441], [0, 0, 0, 5794230], [0, 0, 0, 6577018], [0, 0, 0, 7359807], [0, 0, 0, 8142595]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward))

private theorem ok_b0_p40_44 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_45 : SlimCountTreeJ := .split 3 t_b0_p40_43 t_b0_p40_44

private theorem ok_b0_p40_45 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_43 ok_b0_p40_44

private def t_b0_p40_46 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward)

private theorem ok_b0_p40_46 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨566973, 4000000⟩, lamU := ⟨755964, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_46 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_47 : SlimCountTreeJ := .split 1 t_b0_p40_45 t_b0_p40_46

private theorem ok_b0_p40_47 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨566973, 4000000⟩, lamU := ⟨755964, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_45 ok_b0_p40_46

private def t_b0_p40_48 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 22)⟩, [], [6], 4, true⟩))) (.split 2 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward))

private theorem ok_b0_p40_48 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_48 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_49 : SlimCountTreeJ := .split 3 t_b0_p40_47 t_b0_p40_48

private theorem ok_b0_p40_49 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_49 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_47 ok_b0_p40_48

private def t_b0_p40_50 : SlimCountTreeJ := .split 1 t_b0_p40_40 t_b0_p40_49

private theorem ok_b0_p40_50 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_40 ok_b0_p40_49

private def t_b0_p40_51 : SlimCountTreeJ := .split 3 t_b0_p40_37 t_b0_p40_50

private theorem ok_b0_p40_51 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_37 ok_b0_p40_50

private def t_b0_p40_52 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p40_52 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 1000000⟩, lamU := ⟨377982, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_52 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_53 : SlimCountTreeJ := .split 1 t_b0_p40_51 t_b0_p40_52

private theorem ok_b0_p40_53 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      spec_b0_p40.rootBoxShift t_b0_p40_53 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 1000000⟩, lamU := ⟨377982, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_51 ok_b0_p40_52

private def t_b0_p40_54 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩))))))

private theorem ok_b0_p40_54 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_55 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_b0_p40_55 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨188991, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_55 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_56 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 19024810], [0, 0, 0, 17012020], [0, 0, 0, 14999229], [0, 0, 0, 12986438], [0, 0, 0, 10973647]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 27733698], [0, 0, 0, 25712262], [0, 0, 0, 23690826], [0, 0, 0, 21669390], [0, 0, 0, 19647953]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 27512175], [0, 0, 0, 25499384], [0, 0, 0, 23486594], [0, 0, 0, 21473803], [0, 0, 0, 19461012]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 18940006], [0, 0, 0, 17565242], [0, 0, 0, 16190479], [0, 0, 0, 14815716], [0, 0, 0, 13440953]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9430227], [0, 0, 0, 8458411], [0, 0, 0, 7486595], [0, 0, 0, 6514778], [0, 0, 0, 5542962]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩))))

private theorem ok_b0_p40_56 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_24 spec_b0_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨188991, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_56 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_57 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 10302784], [0, 0, 0, 9621835], [0, 0, 0, 8940886], [0, 0, 0, 8259938], [0, 0, 0, 7578989]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 19288211], [0, 0, 0, 17294257], [0, 0, 0, 15300303], [0, 0, 0, 13306349], [0, 0, 0, 11312395]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p40_57 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨188991, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_57 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_58 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 27500517], [0, 0, 0, 25496890], [0, 0, 0, 23493263], [0, 0, 0, 21489636], [0, 0, 0, 19486009]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 18931319], [0, 0, 0, 17562815], [0, 0, 0, 16194311], [0, 0, 0, 14825807], [0, 0, 0, 13457302]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 18769130], [0, 0, 0, 17407233], [0, 0, 0, 16045335], [0, 0, 0, 14683438], [0, 0, 0, 13321540]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 133860442391324242⟩), (false, ⟨false, 124298982220515367⟩), (false, ⟨false, 121908617177813148⟩), (false, ⟨false, 120713434656462039⟩), (false, ⟨false, 120564036841293150⟩), (false, ⟨false, 120526687387500927⟩), (true, ⟨false, 133860442391324242⟩), (true, ⟨false, 124298982220515367⟩), (true, ⟨false, 121908617177813148⟩), (true, ⟨false, 120713434656462039⟩), (true, ⟨false, 120564036841293150⟩), (true, ⟨false, 120526687387500927⟩)], [(false, ⟨false, 120497261926712962⟩), (true, ⟨false, 120497261926712962⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 19530459], [0, 0, 0, 18168561], [0, 0, 0, 16806664], [0, 0, 0, 15444766], [0, 0, 0, 14082869]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 138476327580005494⟩), (false, ⟨false, 128585161324290816⟩), (false, ⟨false, 123639578196433477⟩), (false, ⟨false, 121166786632504807⟩), (false, ⟨false, 120548588741522639⟩), (false, ⟨false, 120239489796031555⟩), (true, ⟨false, 138476327580005494⟩), (true, ⟨false, 128585161324290816⟩), (true, ⟨false, 123639578196433477⟩), (true, ⟨false, 121166786632504807⟩), (true, ⟨false, 120548588741522639⟩), (true, ⟨false, 120239489796031555⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 9940832], [0, 0, 0, 8974577], [0, 0, 0, 8008322], [0, 0, 0, 7042066], [0, 0, 0, 6075811]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p40_58 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨188991, 8000000⟩, lamU := ⟨377982, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_58 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_59 : SlimCountTreeJ := .split 1 t_b0_p40_57 t_b0_p40_58

private theorem ok_b0_p40_59 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨188991, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨188991, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨188991, 8000000⟩, lamU := ⟨377982, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_57 ok_b0_p40_58

private def t_b0_p40_60 : SlimCountTreeJ := .split 0 t_b0_p40_56 t_b0_p40_59

private theorem ok_b0_p40_60 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨188991, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_60 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨188991, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨188991, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p40_24_eq pc_b0_p40_25_eq ok_b0_p40_56 ok_b0_p40_59

private def t_b0_p40_61 : SlimCountTreeJ := .split 3 t_b0_p40_55 t_b0_p40_60

private theorem ok_b0_p40_61 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨188991, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨188991, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨188991, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_55 ok_b0_p40_60

private def t_b0_p40_62 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 24736408], [0, 0, 0, 23361645], [0, 0, 0, 21986882], [0, 0, 0, 20612118], [0, 0, 0, 19237355]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 106430932075866322⟩), (false, ⟨false, 104510523414516504⟩), (false, ⟨false, 104030421249179049⟩), (false, ⟨false, 103970408478511867⟩), (false, ⟨false, 103940402093178276⟩), (true, ⟨false, 92179615744791255⟩), (true, ⟨false, 84497981099391983⟩), (true, ⟨false, 83537776768717074⟩), (true, ⟨false, 83057674603379619⟩), (true, ⟨false, 82817623520710892⟩), (true, ⟨false, 82757610750043710⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 22245818], [0, 0, 0, 20302185], [0, 0, 0, 18358552], [0, 0, 0, 16414919], [0, 0, 0, 14471287]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 90152446015227733⟩), (false, ⟨false, 82639742180625422⟩), (false, ⟨false, 80761566221974844⟩), (false, ⟨false, 80644180224559182⟩), (false, ⟨false, 80614833725205266⟩), (true, ⟨false, 107106655319054163⟩), (true, ⟨false, 103350303401753007⟩), (true, ⟨false, 102880759412090362⟩), (true, ⟨false, 102763373414674701⟩), (true, ⟨false, 102704680415966870⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13134034], [0, 0, 0, 12426273], [0, 0, 0, 11718512], [0, 0, 0, 11010751], [0, 0, 0, 10302990]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17570428], [0, 0, 0, 16599754], [0, 0, 0, 15629079], [0, 0, 0, 14658404], [0, 0, 0, 13687730]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17675234], [0, 0, 0, 16704559], [0, 0, 0, 15733885], [0, 0, 0, 14763210], [0, 0, 0, 13792536]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))))

private theorem ok_b0_p40_62 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_24 spec_b0_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_63 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 24701241], [0, 0, 0, 23332737], [0, 0, 0, 21964233], [0, 0, 0, 20595728], [0, 0, 0, 19227224]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 24658445], [0, 0, 0, 23296548], [0, 0, 0, 21934651], [0, 0, 0, 20572753], [0, 0, 0, 19210856]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))))

private theorem ok_b0_p40_63 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 8000000⟩, lamU := ⟨566973, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_63 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_64 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 25171233], [0, 0, 0, 23806927], [0, 0, 0, 22442620], [0, 0, 0, 21078314], [0, 0, 0, 19714008]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17545089], [0, 0, 0, 16578833], [0, 0, 0, 15612578], [0, 0, 0, 14646323], [0, 0, 0, 13680067]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17649386], [0, 0, 0, 16683130], [0, 0, 0, 15716875], [0, 0, 0, 14750620], [0, 0, 0, 13784364]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17514337], [0, 0, 0, 16552747], [0, 0, 0, 15591156], [0, 0, 0, 14629566], [0, 0, 0, 13667975]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17618100], [0, 0, 0, 16656510], [0, 0, 0, 15694919], [0, 0, 0, 14733329], [0, 0, 0, 13771738]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))))

private theorem ok_b0_p40_64 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨566973, 8000000⟩, lamU := ⟨755964, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_64 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_65 : SlimCountTreeJ := .split 1 t_b0_p40_63 t_b0_p40_64

private theorem ok_b0_p40_65 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_65 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 8000000⟩, lamU := ⟨566973, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨566973, 8000000⟩, lamU := ⟨755964, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_63 ok_b0_p40_64

private def t_b0_p40_66 : SlimCountTreeJ := .split 0 t_b0_p40_62 t_b0_p40_65

private theorem ok_b0_p40_66 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_66 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p40_24_eq pc_b0_p40_25_eq ok_b0_p40_62 ok_b0_p40_65

private def t_b0_p40_67 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 19140133], [0, 0, 0, 17759464], [0, 0, 0, 16378796], [0, 0, 0, 14998128], [0, 0, 0, 13617460]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 19136710], [0, 0, 0, 17761946], [0, 0, 0, 16387183], [0, 0, 0, 15012420], [0, 0, 0, 13637657]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13653699], [0, 0, 0, 12277319], [0, 0, 0, 10900939], [0, 0, 0, 9524558], [0, 0, 0, 8148178]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13737614], [0, 0, 0, 11793981], [0, 0, 0, 9850349], [0, 0, 0, 7906716], [0, 0, 0, 5963083]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p40_67 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_24 spec_b0_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_67 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_68 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 19127037], [0, 0, 0, 17758532], [0, 0, 0, 16390028], [0, 0, 0, 15021524], [0, 0, 0, 13653020]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13493749], [0, 0, 0, 12532158], [0, 0, 0, 11570568], [0, 0, 0, 10608977], [0, 0, 0, 9647387]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9664451], [0, 0, 0, 8701159], [0, 0, 0, 7737868], [0, 0, 0, 6774577], [0, 0, 0, 5811285]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13725575], [0, 0, 0, 11798993], [0, 0, 0, 9872410], [0, 0, 0, 7945827], [0, 0, 0, 6019245]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p40_68 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_68 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_69 : SlimCountTreeJ := .split 0 t_b0_p40_67 t_b0_p40_68

private theorem ok_b0_p40_69 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_69 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p40_24_eq pc_b0_p40_25_eq ok_b0_p40_67 ok_b0_p40_68

private def t_b0_p40_70 : SlimCountTreeJ := .split 3 t_b0_p40_66 t_b0_p40_69

private theorem ok_b0_p40_70 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_70 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_66 ok_b0_p40_69

private def t_b0_p40_71 : SlimCountTreeJ := .split 1 t_b0_p40_61 t_b0_p40_70

private theorem ok_b0_p40_71 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_71 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨188991, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 4000000⟩, lamU := ⟨377982, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_61 ok_b0_p40_70

private def t_b0_p40_72 : SlimCountTreeJ := .split 3 t_b0_p40_54 t_b0_p40_71

private theorem ok_b0_p40_72 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_54 ok_b0_p40_71

private def t_b0_p40_73 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) .leafJointInward))

private theorem ok_b0_p40_73 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_73 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_74 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_b0_p40_74 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_24 spec_b0_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_74 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_75 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_b0_p40_75 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_75 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_76 : SlimCountTreeJ := .split 0 t_b0_p40_74 t_b0_p40_75

private theorem ok_b0_p40_76 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_76 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p40_24_eq pc_b0_p40_25_eq ok_b0_p40_74 ok_b0_p40_75

private def t_b0_p40_77 : SlimCountTreeJ := .split 3 t_b0_p40_73 t_b0_p40_76

private theorem ok_b0_p40_77 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_77 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_73 ok_b0_p40_76

private def t_b0_p40_78 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward)

private theorem ok_b0_p40_78 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨566973, 4000000⟩, lamU := ⟨755964, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_78 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_79 : SlimCountTreeJ := .split 1 t_b0_p40_77 t_b0_p40_78

private theorem ok_b0_p40_79 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨566973, 4000000⟩, lamU := ⟨755964, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_77 ok_b0_p40_78

private def t_b0_p40_80 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18088796], [0, 0, 0, 17116980], [0, 0, 0, 16145163], [0, 0, 0, 15173347], [0, 0, 0, 14201531]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 92899012112899703⟩), (false, ⟨false, 92537179783046698⟩), (false, ⟨false, 92356263618120196⟩), (false, ⟨false, 92333649097504383⟩), (true, ⟨false, 69471807331776784⟩), (true, ⟨false, 63682490054128718⟩), (true, ⟨false, 60787831415304685⟩), (true, ⟨false, 60425999085451681⟩), (true, ⟨false, 60245082920525179⟩), (true, ⟨false, 60199853879293553⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13649549], [0, 0, 0, 12941788], [0, 0, 0, 12234027], [0, 0, 0, 11526266], [0, 0, 0, 10818505]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92948887952666447⟩), (false, ⟨false, 92587834932809798⟩), (false, ⟨false, 92497571677845635⟩), (true, ⟨false, 69322179812476553⟩), (true, ⟨false, 63545331494770173⟩), (true, ⟨false, 60656907335916983⟩), (true, ⟨false, 60295854316060334⟩), (true, ⟨false, 60250722688578252⟩), (true, ⟨false, 60228156874837211⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13630962], [0, 0, 0, 12926228], [0, 0, 0, 12221494], [0, 0, 0, 11516760], [0, 0, 0, 10812026]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))) .leafJointInward)

private theorem ok_b0_p40_80 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_24 spec_b0_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_80 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_81 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21909721], [0, 0, 0, 20943466], [0, 0, 0, 19977210], [0, 0, 0, 19010955], [0, 0, 0, 18044700]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21860044], [0, 0, 0, 20898454], [0, 0, 0, 19936863], [0, 0, 0, 18975272], [0, 0, 0, 18013682]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18042833], [0, 0, 0, 17079542], [0, 0, 0, 16116251], [0, 0, 0, 15152959], [0, 0, 0, 14189668]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩)))

private theorem ok_b0_p40_81 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨755964, 8000000⟩, lamU := ⟨944955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_81 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_82 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_b0_p40_82 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨944955, 8000000⟩, lamU := ⟨1133946, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_82 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_83 : SlimCountTreeJ := .split 1 t_b0_p40_81 t_b0_p40_82

private theorem ok_b0_p40_83 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_83 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨755964, 8000000⟩, lamU := ⟨944955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨944955, 8000000⟩, lamU := ⟨1133946, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_81 ok_b0_p40_82

private def t_b0_p40_84 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p40_84 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_84 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_85 : SlimCountTreeJ := .split 2 t_b0_p40_83 t_b0_p40_84

private theorem ok_b0_p40_85 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_25 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_85 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_83 ok_b0_p40_84

private def t_b0_p40_86 : SlimCountTreeJ := .split 0 t_b0_p40_80 t_b0_p40_85

private theorem ok_b0_p40_86 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_86 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p40_24_eq pc_b0_p40_25_eq ok_b0_p40_80 ok_b0_p40_85

private def t_b0_p40_87 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14201531], [0, 0, 0, 12257898], [0, 0, 0, 10314265], [0, 0, 0, 8370632], [0, 0, 0, 6427000]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14472023], [0, 0, 0, 12528391], [0, 0, 0, 10584758], [0, 0, 0, 8641125], [0, 0, 0, 6697492]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14189668], [0, 0, 0, 12263085], [0, 0, 0, 10336503], [0, 0, 0, 8409920], [0, 0, 0, 6483338]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14458699], [0, 0, 0, 12532116], [0, 0, 0, 10605534], [0, 0, 0, 8678951], [0, 0, 0, 6752368]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) .leafJointInward))

private theorem ok_b0_p40_87 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_87 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_88 : SlimCountTreeJ := .split 3 t_b0_p40_86 t_b0_p40_87

private theorem ok_b0_p40_88 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_88 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_86 ok_b0_p40_87

private def t_b0_p40_89 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward)

private theorem ok_b0_p40_89 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨566973, 4000000⟩, lamU := ⟨755964, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_89 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_90 : SlimCountTreeJ := .split 1 t_b0_p40_88 t_b0_p40_89

private theorem ok_b0_p40_90 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_90 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨566973, 4000000⟩, lamU := ⟨755964, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_88 ok_b0_p40_89

private def t_b0_p40_91 : SlimCountTreeJ := .split 3 t_b0_p40_79 t_b0_p40_90

private theorem ok_b0_p40_91 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_91 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_79 ok_b0_p40_90

private def t_b0_p40_92 : SlimCountTreeJ := .split 1 t_b0_p40_72 t_b0_p40_91

private theorem ok_b0_p40_92 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_92 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_72 ok_b0_p40_91

private def t_b0_p40_93 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4329348], [0, 0, 0, 4303281], [0, 0, 0, 5634108], [0, 0, 0, 6964936], [0, 0, 0, 8295764]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4370122], [0, 0, 0, 4317058], [0, 0, 0, 5663869], [0, 0, 0, 7010679], [0, 0, 0, 8357490]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p40_93 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_93 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_94 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))))

private theorem ok_b0_p40_94 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_94 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_95 : SlimCountTreeJ := .split 3 t_b0_p40_93 t_b0_p40_94

private theorem ok_b0_p40_95 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_95 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_93 ok_b0_p40_94

private def t_b0_p40_96 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2659176], [0, 0, 0, 2520517], [0, 0, 0, 3271327], [0, 0, 0, 4022137], [0, 0, 0, 4772948]⟩) (.active ⟨[0, 0, 0, 564624], [0, 0, 0, 703283], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2681949], [0, 0, 0, 2529333], [0, 0, 0, 3289161], [0, 0, 0, 4048988], [0, 0, 0, 4808815]⟩) (.active ⟨[0, 0, 0, 524237], [0, 0, 0, 676853], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_b0_p40_96 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_96 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_97 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward)

private theorem ok_b0_p40_97 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨566973, 4000000⟩, lamU := ⟨755964, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_97 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_98 : SlimCountTreeJ := .split 1 t_b0_p40_96 t_b0_p40_97

private theorem ok_b0_p40_98 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_98 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨377982, 4000000⟩, lamU := ⟨566973, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨566973, 4000000⟩, lamU := ⟨755964, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_96 ok_b0_p40_97

private def t_b0_p40_99 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward))

private theorem ok_b0_p40_99 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_99 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_100 : SlimCountTreeJ := .split 3 t_b0_p40_98 t_b0_p40_99

private theorem ok_b0_p40_100 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_100 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_98 ok_b0_p40_99

private def t_b0_p40_101 : SlimCountTreeJ := .split 1 t_b0_p40_95 t_b0_p40_100

private theorem ok_b0_p40_101 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_101 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_95 ok_b0_p40_100

private def t_b0_p40_102 : SlimCountTreeJ := .split 3 t_b0_p40_92 t_b0_p40_101

private theorem ok_b0_p40_102 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_102 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_92 ok_b0_p40_101

private def t_b0_p40_103 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p40_103 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 1000000⟩, lamU := ⟨377982, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_103 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_104 : SlimCountTreeJ := .split 1 t_b0_p40_102 t_b0_p40_103

private theorem ok_b0_p40_104 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      spec_b0_p40.rootBoxShift t_b0_p40_104 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 1000000⟩, lamU := ⟨377982, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_102 ok_b0_p40_103

private def t_b0_p40_105 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p40_105 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_105 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_106 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward))) (.split 2 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 42335586020806026⟩), (false, ⟨false, 39868851744191565⟩), (false, ⟨false, 39714680851903161⟩), (false, ⟨false, 39695409490367110⟩), (false, ⟨false, 39685773809599085⟩), (true, ⟨false, 9866937106457843⟩), (true, ⟨false, 9558595321881035⟩), (true, ⟨false, 9404424429592631⟩), (true, ⟨false, 9327338983448429⟩), (true, ⟨false, 9308067621912378⟩), (true, ⟨false, 9298431941144353⟩), (true, ⟨false, 9293614100760340⟩)], [(false, ⟨false, 39495920786966587⟩), (false, ⟨false, 39400994275650338⟩), (false, ⟨false, 39353531019992214⟩), (false, ⟨false, 39329799392163152⟩), (false, ⟨false, 39317933578248621⟩), (false, ⟨false, 39312000671291355⟩), (false, ⟨false, 39309034217812722⟩), (false, ⟨false, 39286038409498867⟩), (false, ⟨false, 39274540505341940⟩), (false, ⟨false, 39268791553263476⟩)], .emptyVarId⟩, [], [], 0, false⟩))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p40_106 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_106 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_107 : SlimCountTreeJ := .split 1 t_b0_p40_105 t_b0_p40_106

private theorem ok_b0_p40_107 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_107 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨188991, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 2000000⟩, lamU := ⟨377982, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_105 ok_b0_p40_106

private def t_b0_p40_108 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_108 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_108 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_109 : SlimCountTreeJ := .split 3 t_b0_p40_107 t_b0_p40_108

private theorem ok_b0_p40_109 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_109 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_107 ok_b0_p40_108

private def t_b0_p40_110 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p40_110 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 1000000⟩, lamU := ⟨377982, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ } t_b0_p40_110 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_111 : SlimCountTreeJ := .split 1 t_b0_p40_109 t_b0_p40_110

private theorem ok_b0_p40_111 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      spec_b0_p40.rootBoxShift t_b0_p40_111 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨188991, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨188991, 1000000⟩, lamU := ⟨377982, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨146419, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_109 ok_b0_p40_110

private def t_b0_p40_112 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_112 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 7
      spec_b0_p40.rootBoxShift t_b0_p40_112 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_113 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_113 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 8
      spec_b0_p40.rootBoxShift t_b0_p40_113 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_114 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_114 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 9
      spec_b0_p40.rootBoxShift t_b0_p40_114 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_115 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_115 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 10
      spec_b0_p40.rootBoxShift t_b0_p40_115 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_116 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_116 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 11
      spec_b0_p40.rootBoxShift t_b0_p40_116 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_117 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_117 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 12
      spec_b0_p40.rootBoxShift t_b0_p40_117 = true := by
  prawitz_kernel_rfl

private def roots_b0_p40 : List SlimCountTreeJ :=
  [t_b0_p40_1, t_b0_p40_2, t_b0_p40_3, t_b0_p40_4, t_b0_p40_53, t_b0_p40_104, t_b0_p40_111, t_b0_p40_112, t_b0_p40_113, t_b0_p40_114, t_b0_p40_115, t_b0_p40_116, t_b0_p40_117]

private theorem roots_b0_p40_ok :
    checkJointCountForestFast spec_b0_p40 roots_b0_p40 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p40_eq rc0_b0_p40_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p40_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p40_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p40_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p40_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p40_53
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p40_104
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p40_111
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p40_112
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p40_113
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p40_114
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p40_115
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p40_116
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p40_117
    (by decide))))))))))))))

theorem b0_p40_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p40 P H) :
    Real.sqrt (spec_b0_p40.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p40.n H - gaussianCDF (H / Real.sqrt (spec_b0_p40.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p40_ok

end BerryEsseen.Data.Finite12To14.N12

end
