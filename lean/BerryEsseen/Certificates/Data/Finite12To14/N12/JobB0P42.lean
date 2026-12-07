module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p42 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨42, 100⟩, pU := ⟨43, 100⟩,
    lamMax := ⟨69203, 200000⟩, d0 := ⟨7149, 50000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨21, 10⟩,
    outer0 := ⟨450641, 1000000⟩, outer1 := ⟨505497, 1000000⟩,
    hMinus := ⟨1577227, 1000000⟩, hPlus := ⟨1577227, 1000000⟩,
    dCap := ⟨1102713, 1000000⟩,
    bCharge := ⟨29, 1000000⟩, gCharge := ⟨3856087, 500000⟩, hCharge := ⟨3186811, 1000000⟩,
    gapA := ⟨67821, 125000⟩, gapB := ⟨166587, 200000⟩,
    quads := [
    { a := ⟨false, 748001, 1000000⟩, fPlus := ⟨false, 196187, 500000⟩, fMinus := ⟨false, 73879, 125000⟩, qBudget := ⟨196191, 500000⟩ },
    { a := ⟨false, 808753, 1000000⟩, fPlus := ⟨false, 196187, 500000⟩, fMinus := ⟨false, 73879, 125000⟩, qBudget := ⟨477163, 1000000⟩ },
    { a := ⟨false, 748269, 1000000⟩, fPlus := ⟨false, 196167, 500000⟩, fMinus := ⟨false, 591217, 1000000⟩, qBudget := ⟨392629, 1000000⟩ },
    { a := ⟨false, 809057, 1000000⟩, fPlus := ⟨false, 196167, 500000⟩, fMinus := ⟨false, 591217, 1000000⟩, qBudget := ⟨477427, 1000000⟩ },
    { a := ⟨false, 323217, 500000⟩, fPlus := ⟨false, 390819, 1000000⟩, fMinus := ⟨false, 29909, 50000⟩, qBudget := ⟨401959, 1000000⟩ },
    { a := ⟨false, 10952, 15625⟩, fPlus := ⟨false, 390819, 1000000⟩, fMinus := ⟨false, 29909, 50000⟩, qBudget := ⟨487393, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 65291, 1000000⟩, ⟨false, 215049, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p42 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_b0_p42_eq :
    sqN_b0_p42 = sqrtCheckedF (DInterval.ofNat spec_b0_p42.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p42 : ProbSlabCache :=
  { n := 12, pL := ⟨42, 100⟩, pU := ⟨43, 100⟩,
    massTbl := [(⟨false, 1356119646955381⟩, ⟨false, 1670843073353297⟩), (⟨false, 12276451540859232⟩, ⟨false, 14519050154656248⟩), (⟨false, 50936505077424714⟩, ⟨false, 57825872167682652⟩), (⟨false, 128085948440307660⟩, ⟨false, 139579691439233980⟩), (⟨false, 217409044063153635⟩, ⟨false, 227418635189786535⟩), (⟨false, 262416530377982376⟩, ⟨false, 263491935944028264⟩), (⟨false, 222605256228575220⟩, ⟨false, 230957238724481808⟩), (⟨false, 138168779728080816⟩, ⟨false, 149340770904552480⟩), (⟨false, 62533283928657300⟩, ⟨false, 70412863474734165⟩), (⟨false, 20125654597728680⟩, ⟨false, 23608211535388480⟩), (⟨false, 4372124964334182⟩, ⟨false, 5342911031693202⟩), (⟨false, 575640277435836⟩, ⟨false, 732839471651700⟩), (⟨false, 34736913293542⟩, ⟨false, 46070317662315⟩)],
    cumHiTbl := [⟨false, 1670843073353297⟩, ⟨false, 16189893228009545⟩, ⟨false, 74015765395692197⟩, ⟨false, 213595456834926177⟩, ⟨false, 441014092024712712⟩, ⟨false, 704506027968740976⟩, ⟨false, 927111284197317120⟩, ⟨false, 1065280063925398728⟩, ⟨false, 1127813347854056523⟩, ⟨false, 1147939002451785423⟩, ⟨false, 1152311127416119671⟩, ⟨false, 1152886767693555531⟩, ⟨false, 1152921504606849074⟩],
    cdfMidTbl := [⟨⟨false, 1505961523834397⟩, ⟨false, 1505961523834398⟩⟩, ⟨⟨false, 14863185474365561⟩, ⟨false, 14863185474365586⟩⟩, ⟨⟨false, 69163204577611829⟩, ⟨false, 69163204577611920⟩⟩, ⟨⟨false, 202945860339233069⟩, ⟨false, 202945860339233380⟩⟩, ⟨⟨false, 425432233508016089⟩, ⟨false, 425432233508016895⟩⟩, ⟨⟨false, 688546553081533193⟩, ⟨false, 688546553081534791⟩⟩, ⟨⟨false, 915434988076087757⟩, ⟨false, 915434988076090279⟩⟩, ⟨⟨false, 1059177971737233989⟩, ⟨false, 1059177971737237303⟩⟩, ⟨⟨false, 1125580980493741544⟩, ⟨false, 1125580980493745353⟩⟩, ⟨⟨false, 1147394529263995224⟩, ⟨false, 1147394529263999253⟩⟩, ⟨⟨false, 1152231446600008008⟩, ⟨false, 1152231446600012103⟩⟩, ⟨⟨false, 1152881467111567032⟩, ⟨false, 1152881467111571151⟩⟩, ⟨⟨false, 1152921504606844218⟩, ⟨false, 1152921504606848338⟩⟩] }

private theorem rc0_b0_p42_eq :
    rc0_b0_p42 = buildProbSlabCache spec_b0_p42.n
      spec_b0_p42.rootBoxShift.pL spec_b0_p42.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p42_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_1 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 0
      spec_b0_p42.rootBoxShift t_b0_p42_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_2 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 1
      spec_b0_p42.rootBoxShift t_b0_p42_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_3 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 2
      spec_b0_p42.rootBoxShift t_b0_p42_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_4 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 3
      spec_b0_p42.rootBoxShift t_b0_p42_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_5 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_6 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p42_6 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_7 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 6, true⟩))) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 3258143], [0, 0, 0, 3715545], [0, 0, 0, 4172946], [0, 0, 0, 4630347], [0, 0, 0, 5087748]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) .leafJointInward))

private theorem ok_b0_p42_7 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_8 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4], 3, true⟩))))) .leafJointInward))

private theorem ok_b0_p42_8 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_9 : SlimCountTreeJ := .split 3 t_b0_p42_7 t_b0_p42_8

private theorem ok_b0_p42_9 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_9 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_7 ok_b0_p42_8

private def t_b0_p42_10 : SlimCountTreeJ := .split 1 t_b0_p42_6 t_b0_p42_9

private theorem ok_b0_p42_10 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_6 ok_b0_p42_9

private def t_b0_p42_11 : SlimCountTreeJ := .split 3 t_b0_p42_5 t_b0_p42_10

private theorem ok_b0_p42_11 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_5 ok_b0_p42_10

private def t_b0_p42_12 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p42_12 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 400000⟩, lamU := ⟨138406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_13 : SlimCountTreeJ := .split 1 t_b0_p42_11 t_b0_p42_12

private theorem ok_b0_p42_13 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 4
      spec_b0_p42.rootBoxShift t_b0_p42_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 400000⟩, lamU := ⟨138406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_11 ok_b0_p42_12

private def t_b0_p42_14 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_b0_p42_14 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_15 : SlimCountTreeJ :=
  (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_b0_p42_15 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_15 = true := by
  prawitz_kernel_rfl

private def pc_b0_p42_16 : ProbSlabCache :=
  { n := 12, pL := ⟨84, 200⟩, pU := ⟨85, 200⟩,
    massTbl := [(⟨false, 1505961523834397⟩, ⟨false, 1670843073353297⟩), (⟨false, 13357223950531164⟩, ⟨false, 14519050154656248⟩), (⟨false, 54300019103246268⟩, ⟨false, 57825872167682652⟩), (⟨false, 133782655761621240⟩, ⟨false, 139579691439233980⟩), (⟨false, 222486373168783020⟩, ⟨false, 227418635189786535⟩), (⟨false, 263114319573517104⟩, ⟨false, 263491935944028264⟩), (⟨false, 222605256228575220⟩, ⟨false, 226888434994555488⟩), (⟨false, 138168779728080816⟩, ⟨false, 143742983661147024⟩), (⟨false, 62533283928657300⟩, ⟨false, 66403008756508050⟩), (⟨false, 20125654597728680⟩, ⟨false, 21813548770253900⟩), (⟨false, 4372124964334182⟩, ⟨false, 4836917336012850⟩), (⟨false, 575640277435836⟩, ⟨false, 650020511559048⟩), (⟨false, 34736913293542⟩, ⟨false, 40037495277187⟩)],
    cumHiTbl := [⟨false, 1670843073353297⟩, ⟨false, 16189893228009545⟩, ⟨false, 74015765395692197⟩, ⟨false, 213595456834926177⟩, ⟨false, 441014092024712712⟩, ⟨false, 704506027968740976⟩, ⟨false, 927111284197317120⟩, ⟨false, 1065280063925398728⟩, ⟨false, 1127813347854056523⟩, ⟨false, 1147939002451785423⟩, ⟨false, 1152311127416119671⟩, ⟨false, 1152886767693555531⟩, ⟨false, 1152921504606849074⟩],
    cdfMidTbl := [⟨⟨false, 1586439821405676⟩, ⟨false, 1586439821405677⟩⟩, ⟨⟨false, 15514145266473684⟩, ⟨false, 15514145266473709⟩⟩, ⟨⟨false, 71556579081152094⟩, ⟨false, 71556579081152185⟩⟩, ⟨⟨false, 208225717821132534⟩, ⟨false, 208225717821132845⟩⟩, ⟨⟨false, 433197319578178194⟩, ⟨false, 433197319578179000⟩⟩, ⟨⟨false, 696540701028850002⟩, ⟨false, 696540701028851600⟩⟩, ⟨⟨false, 921313587216544770⟩, ⟨false, 921313587216547292⟩⟩, ⟨⟨false, 1062265786718290050⟩, ⟨false, 1062265786718293364⟩⟩, ⟨⟨false, 1126716332486133450⟩, ⟨false, 1126716332486137259⟩⟩, ⟨⟨false, 1147672835102324790⟩, ⟨false, 1147672835102329039⟩⟩, ⟨⟨false, 1152272379183021300⟩, ⟨false, 1152272379183025681⟩⟩, ⟨⟨false, 1152884203621933308⟩, ⟨false, 1152884203621937713⟩⟩, ⟨⟨false, 1152921504606845332⟩, ⟨false, 1152921504606849738⟩⟩] }

private theorem pc_b0_p42_16_eq :
    pc_b0_p42_16 = buildProbSlabCache spec_b0_p42.n ⟨84, 200⟩ ⟨85, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p42_17 : ProbSlabCache :=
  { n := 12, pL := ⟨85, 200⟩, pU := ⟨86, 200⟩,
    massTbl := [(⟨false, 1356119646955381⟩, ⟨false, 1505961523834398⟩), (⟨false, 12276451540859232⟩, ⟨false, 13357223950531188⟩), (⟨false, 50936505077424714⟩, ⟨false, 54300019103246334⟩), (⟨false, 128085948440307660⟩, ⟨false, 133782655761621460⟩), (⟨false, 217409044063153635⟩, ⟨false, 222486373168783515⟩), (⟨false, 262416530377982376⟩, ⟨false, 263114319573517896⟩), (⟨false, 226888434994554564⟩, ⟨false, 230957238724481808⟩), (⟨false, 143742983661146232⟩, ⟨false, 149340770904552480⟩), (⟨false, 66403008756507555⟩, ⟨false, 70412863474734165⟩), (⟨false, 21813548770253680⟩, ⟨false, 23608211535388480⟩), (⟨false, 4836917336012784⟩, ⟨false, 5342911031693202⟩), (⟨false, 650020511559024⟩, ⟨false, 732839471651700⟩), (⟨false, 40037495277186⟩, ⟨false, 46070317662315⟩)],
    cumHiTbl := [⟨false, 1505961523834398⟩, ⟨false, 14863185474365586⟩, ⟨false, 69163204577611920⟩, ⟨false, 202945860339233380⟩, ⟨false, 425432233508016895⟩, ⟨false, 688546553081534791⟩, ⟨false, 915434988076090279⟩, ⟨false, 1059177971737237303⟩, ⟨false, 1125580980493745353⟩, ⟨false, 1147394529263999253⟩, ⟨false, 1152231446600012103⟩, ⟨false, 1152881467111571151⟩, ⟨false, 1152921504606848338⟩],
    cdfMidTbl := [⟨⟨false, 1429241545838573⟩, ⟨false, 1429241545838575⟩⟩, ⟨⟨false, 14236244393265437⟩, ⟨false, 14236244393265463⟩⟩, ⟨⟨false, 66834437310317681⟩, ⟨false, 66834437310317773⟩⟩, ⟨⟨false, 197755703523067881⟩, ⟨false, 197755703523068193⟩⟩, ⟨⟨false, 417720582018070401⟩, ⟨false, 417720582018071208⟩⟩, ⟨⟨false, 680525781826946961⟩, ⟨false, 680525781826948560⟩⟩, ⟨⟨false, 909476163319832937⟩, ⟨false, 909476163319835460⟩⟩, ⟨⟨false, 1056015833570425809⟩, ⟨false, 1056015833570429124⟩⟩, ⟨⟨false, 1124406345614234049⟩, ⟨false, 1124406345614237859⟩⟩, ⟨⟨false, 1147103633454100469⟩, ⟨false, 1147103633454104719⟩⟩, ⟨⟨false, 1152188222389406789⟩, ⟨false, 1152188222389411105⟩⟩, ⟨⟨false, 1152878547683521409⟩, ⟨false, 1152878547683525761⟩⟩, ⟨⟨false, 1152921504606845136⟩, ⟨false, 1152921504606849489⟩⟩] }

private theorem pc_b0_p42_17_eq :
    pc_b0_p42_17 = buildProbSlabCache spec_b0_p42.n ⟨85, 200⟩ ⟨86, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p42_18 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p42_18 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_18 = true := by
  prawitz_kernel_rfl

private def pc_b0_p42_19 : ProbSlabCache :=
  { n := 12, pL := ⟨168, 400⟩, pU := ⟨169, 400⟩,
    massTbl := [(⟨false, 1586439821405676⟩, ⟨false, 1670843073353297⟩), (⟨false, 13927705445068008⟩, ⟨false, 14519050154656248⟩), (⟨false, 56042433814678410⟩, ⟨false, 57825872167682652⟩), (⟨false, 136669138739980440⟩, ⟨false, 139579691439233980⟩), (⟨false, 224971601757045660⟩, ⟨false, 227418635189786535⟩), (⟨false, 263343381450671808⟩, ⟨false, 263491935944028264⟩), (⟨false, 222605256228575220⟩, ⟨false, 224772886187695692⟩), (⟨false, 138168779728080816⟩, ⟨false, 140952199501746072⟩), (⟨false, 62533283928657300⟩, ⟨false, 64450545767843895⟩), (⟨false, 20125654597728680⟩, ⟨false, 20956502616191780⟩), (⟨false, 4372124964334182⟩, ⟨false, 4599544080696642⟩), (⟨false, 575640277435836⟩, ⟨false, 611824438912032⟩), (⟨false, 34736913293542⟩, ⟨false, 37300984912025⟩)],
    cumHiTbl := [⟨false, 1670843073353297⟩, ⟨false, 16189893228009545⟩, ⟨false, 74015765395692197⟩, ⟨false, 213595456834926177⟩, ⟨false, 441014092024712712⟩, ⟨false, 704506027968740976⟩, ⟨false, 927111284197317120⟩, ⟨false, 1065280063925398728⟩, ⟨false, 1127813347854056523⟩, ⟨false, 1147939002451785423⟩, ⟨false, 1152311127416119671⟩, ⟨false, 1152886767693555531⟩, ⟨false, 1152921504606849074⟩],
    cdfMidTbl := [⟨⟨false, 1628140157500957⟩, ⟨false, 1628140157500958⟩⟩, ⟨⟨false, 15848871900338689⟩, ⟨false, 15848871900338702⟩⟩, ⟨⟨false, 72777870356817607⟩, ⟨false, 72777870356817686⟩⟩, ⟨⟨false, 210899342493847087⟩, ⟨false, 210899342493847386⟩⟩, ⟨⟨false, 437099355988237132⟩, ⟨false, 437099355988237926⟩⟩, ⟨⟨false, 700527103884942964⟩, ⟨false, 700527103884945342⟩⟩, ⟨⟨false, 924222588869942992⟩, ⟨false, 924222588869946294⟩⟩, ⟨⟨false, 1063782067623312304⟩, ⟨false, 1063782067623316398⟩⟩, ⟨⟨false, 1127269573481688904⟩, ⟨false, 1127269573481693493⟩⟩, ⟨⟨false, 1147807408350201404⟩, ⟨false, 1147807408350206213⟩⟩, ⟨⟨false, 1152292019808530978⟩, ⟨false, 1152292019808535919⟩⟩, ⟨⟨false, 1152885506579179742⟩, ⟨false, 1152885506579184695⟩⟩, ⟨⟨false, 1152921504606845083⟩, ⟨false, 1152921504606850037⟩⟩] }

private theorem pc_b0_p42_19_eq :
    pc_b0_p42_19 = buildProbSlabCache spec_b0_p42.n ⟨168, 400⟩ ⟨169, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p42_20 : ProbSlabCache :=
  { n := 12, pL := ⟨169, 400⟩, pU := ⟨170, 400⟩,
    massTbl := [(⟨false, 1505961523834397⟩, ⟨false, 1586439821405677⟩), (⟨false, 13357223950531164⟩, ⟨false, 13927705445068032⟩), (⟨false, 54300019103246268⟩, ⟨false, 56042433814678476⟩), (⟨false, 133782655761621240⟩, ⟨false, 136669138739980660⟩), (⟨false, 222486373168783020⟩, ⟨false, 224971601757046155⟩), (⟨false, 263114319573517104⟩, ⟨false, 263343381450672600⟩), (⟨false, 224772886187694768⟩, ⟨false, 226888434994555488⟩), (⟨false, 140952199501745280⟩, ⟨false, 143742983661147024⟩), (⟨false, 64450545767843400⟩, ⟨false, 66403008756508050⟩), (⟨false, 20956502616191340⟩, ⟨false, 21813548770253900⟩), (⟨false, 4599544080696510⟩, ⟨false, 4836917336012850⟩), (⟨false, 611824438912008⟩, ⟨false, 650020511559048⟩), (⟨false, 37300984912024⟩, ⟨false, 40037495277187⟩)],
    cumHiTbl := [⟨false, 1586439821405677⟩, ⟨false, 15514145266473709⟩, ⟨false, 71556579081152185⟩, ⟨false, 208225717821132845⟩, ⟨false, 433197319578179000⟩, ⟨false, 696540701028851600⟩, ⟨false, 921313587216547292⟩, ⟨false, 1062265786718293364⟩, ⟨false, 1126716332486137259⟩, ⟨false, 1147672835102329039⟩, ⟨false, 1152272379183025681⟩, ⟨false, 1152884203621937713⟩, ⟨false, 1152921504606849738⟩],
    cdfMidTbl := [⟨⟨false, 1545720620478144⟩, ⟨false, 1545720620478145⟩⟩, ⟨⟨false, 15185615379925188⟩, ⟨false, 15185615379925213⟩⟩, ⟨⟨false, 70351740713957736⟩, ⟨false, 70351740713957827⟩⟩, ⟨⟨false, 205574564200848876⟩, ⟨false, 205574564200849187⟩⟩, ⟨⟨false, 429308205447326436⟩, ⟨false, 429308205447327242⟩⟩, ⟨⟨false, 692547092675286156⟩, ⟨false, 692547092675287754⟩⟩, ⟨⟨false, 918384359266735284⟩, ⟨false, 918384359266737806⟩⟩, ⟨⟨false, 1060731121041450804⟩, ⟨false, 1060731121041454118⟩⟩, ⟨⟨false, 1126153507486174959⟩, ⟨false, 1126153507486178768⟩⟩, ⟨⟨false, 1147535227423279299⟩, ⟨false, 1147535227423283328⟩⟩, ⟨⟨false, 1152252192537386655⟩, ⟨false, 1152252192537390750⟩⟩, ⟨⟨false, 1152882857563488963⟩, ⟨false, 1152882857563493070⟩⟩, ⟨⟨false, 1152921504606845558⟩, ⟨false, 1152921504606849666⟩⟩] }

private theorem pc_b0_p42_20_eq :
    pc_b0_p42_20 = buildProbSlabCache spec_b0_p42.n ⟨169, 400⟩ ⟨170, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p42_21 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11756683], [0, 0, 0, 11271508], [0, 0, 0, 10786334], [0, 0, 0, 10301159], [0, 0, 0, 9815985]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11769621], [0, 0, 0, 11286039], [0, 0, 0, 10802457], [0, 0, 0, 10318875], [0, 0, 0, 9835293]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [12], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩)))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 119769701481204579⟩), (false, ⟨false, 118522100424108697⟩), (false, ⟨false, 118210200159834726⟩), (false, ⟨false, 118132225093766233⟩), (false, ⟨false, 118093237560731987⟩), (true, ⟨false, 119769701481204579⟩), (true, ⟨false, 118522100424108697⟩), (true, ⟨false, 118210200159834726⟩), (true, ⟨false, 118132225093766233⟩), (true, ⟨false, 118093237560731987⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 18944381], [0, 0, 0, 17975783], [0, 0, 0, 17007184], [0, 0, 0, 16038585], [0, 0, 0, 15069986]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13951619], [0, 0, 0, 12983020], [0, 0, 0, 12014421], [0, 0, 0, 11045822], [0, 0, 0, 10077224]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p42_21 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_19 spec_b0_p42 5
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_22 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8046813], [0, 0, 0, 7717626], [0, 0, 0, 7388440], [0, 0, 0, 7059253], [0, 0, 0, 6730067]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13807586], [0, 0, 0, 12843662], [0, 0, 0, 11879738], [0, 0, 0, 10915814], [0, 0, 0, 9951890]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13811150], [0, 0, 0, 12850520], [0, 0, 0, 11889890], [0, 0, 0, 10929260], [0, 0, 0, 9968630]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p42_22 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_20 spec_b0_p42 5
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨69203, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_23 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9534223], [0, 0, 0, 8877133], [0, 0, 0, 8220042], [0, 0, 0, 7562951], [0, 0, 0, 6905860]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)))

private theorem ok_b0_p42_23 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_20 spec_b0_p42 5
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨69203, 6400000⟩, lamU := ⟨138406, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_24 : SlimCountTreeJ := .split 1 t_b0_p42_22 t_b0_p42_23

private theorem ok_b0_p42_24 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_20 spec_b0_p42 5
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨69203, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨69203, 6400000⟩, lamU := ⟨138406, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_22 ok_b0_p42_23

private def t_b0_p42_25 : SlimCountTreeJ := .split 0 t_b0_p42_21 t_b0_p42_24

private theorem ok_b0_p42_25 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_25 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_19_eq pc_b0_p42_20_eq ok_b0_p42_21 ok_b0_p42_24

private def t_b0_p42_26 : SlimCountTreeJ := .split 3 t_b0_p42_18 t_b0_p42_25

private theorem ok_b0_p42_26 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_18 ok_b0_p42_25

private def t_b0_p42_27 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 135223854788752341⟩), (false, ⟨false, 125565008018127174⟩), (false, ⟨false, 120735584632814590⟩), (false, ⟨false, 119528228786486444⟩), (false, ⟨false, 118924550863322371⟩), (false, ⟨false, 118849091122926861⟩), (true, ⟨false, 135223854788752341⟩), (true, ⟨false, 125565008018127174⟩), (true, ⟨false, 120735584632814590⟩), (true, ⟨false, 119528228786486444⟩), (true, ⟨false, 118924550863322371⟩), (true, ⟨false, 118849091122926861⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 26731948], [0, 0, 0, 24794751], [0, 0, 0, 22857553], [0, 0, 0, 20920355], [0, 0, 0, 18983158]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18023601], [0, 0, 0, 16086403], [0, 0, 0, 14149205], [0, 0, 0, 12212008], [0, 0, 0, 10274810]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18221080], [0, 0, 0, 16283882], [0, 0, 0, 14346684], [0, 0, 0, 12409486], [0, 0, 0, 10472289]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18003448], [0, 0, 0, 16079355], [0, 0, 0, 14155261], [0, 0, 0, 12231167], [0, 0, 0, 10307073]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18199546], [0, 0, 0, 16275452], [0, 0, 0, 14351359], [0, 0, 0, 12427265], [0, 0, 0, 10503171]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p42_27 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨69203, 3200000⟩, lamU := ⟨138406, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_27 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_28 : SlimCountTreeJ := .split 1 t_b0_p42_26 t_b0_p42_27

private theorem ok_b0_p42_28 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨69203, 3200000⟩, lamU := ⟨138406, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_26 ok_b0_p42_27

private def t_b0_p42_29 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_b0_p42_29 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_29 = true := by
  prawitz_kernel_rfl

private def pc_b0_p42_30 : ProbSlabCache :=
  { n := 12, pL := ⟨170, 400⟩, pU := ⟨171, 400⟩,
    massTbl := [(⟨false, 1429241545838573⟩, ⟨false, 1505961523834398⟩), (⟨false, 12807002847426864⟩, ⟨false, 13357223950531188⟩), (⟨false, 52598192917052244⟩, ⟨false, 54300019103246334⟩), (⟨false, 130921266212750200⟩, ⟨false, 133782655761621460⟩), (⟨false, 219964878495002520⟩, ⟨false, 222486373168783515⟩), (⟨false, 262805199808876560⟩, ⟨false, 263114319573517896⟩), (⟨false, 226888434994554564⟩, ⟨false, 228950381492886900⟩), (⟨false, 143742983661146232⟩, ⟨false, 146539670250593664⟩), (⟨false, 66403008756507555⟩, ⟨false, 68390512043808735⟩), (⟨false, 21813548770253680⟩, ⟨false, 22697287839866860⟩), (⟨false, 4836917336012784⟩, ⟨false, 5084588935306386⟩), (⟨false, 650020511559024⟩, ⟨false, 690325294114656⟩), (⟨false, 40037495277186⟩, ⟨false, 42956923323728⟩)],
    cumHiTbl := [⟨false, 1505961523834398⟩, ⟨false, 14863185474365586⟩, ⟨false, 69163204577611920⟩, ⟨false, 202945860339233380⟩, ⟨false, 425432233508016895⟩, ⟨false, 688546553081534791⟩, ⟨false, 915434988076090279⟩, ⟨false, 1059177971737237303⟩, ⟨false, 1125580980493745353⟩, ⟨false, 1147394529263999253⟩, ⟨false, 1152231446600012103⟩, ⟨false, 1152881467111571151⟩, ⟨false, 1152921504606848338⟩],
    cdfMidTbl := [⟨⟨false, 1467141907186201⟩, ⟨false, 1467141907186202⟩⟩, ⟨⟨false, 14546759955565141⟩, ⟨false, 14546759955565154⟩⟩, ⟨⟨false, 67990820194638535⟩, ⟨false, 67990820194638680⟩⟩, ⟨⟨false, 200339582297209615⟩, ⟨false, 200339582297209980⟩⟩, ⟨⟨false, 421569620909840575⟩, ⟨false, 421569620909841435⟩⟩, ⟨⟨false, 684539357439364687⟩, ⟨false, 684539357439366339⟩⟩, ⟨⟨false, 912465559725484255⟩, ⟨false, 912465559725486831⟩⟩, ⟨⟨false, 1057606241293302631⟩, ⟨false, 1057606241293305999⟩⟩, ⟨⟨false, 1124998632925418401⟩, ⟨false, 1124998632925422264⟩⟩, ⟨⟨false, 1147250683805642621⟩, ⟨false, 1147250683805646704⟩⟩, ⟨⟨false, 1152210127825352669⟩, ⟨false, 1152210127825356884⟩⟩, ⟨⟨false, 1152880030939126133⟩, ⟨false, 1152880030939130372⟩⟩, ⟨⟨false, 1152921504606845224⟩, ⟨false, 1152921504606849464⟩⟩] }

private theorem pc_b0_p42_30_eq :
    pc_b0_p42_30 = buildProbSlabCache spec_b0_p42.n ⟨170, 400⟩ ⟨171, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p42_31 : ProbSlabCache :=
  { n := 12, pL := ⟨171, 400⟩, pU := ⟨172, 400⟩,
    massTbl := [(⟨false, 1356119646955381⟩, ⟨false, 1429241545838575⟩), (⟨false, 12276451540859232⟩, ⟨false, 12807002847426888⟩), (⟨false, 50936505077424714⟩, ⟨false, 52598192917052310⟩), (⟨false, 128085948440307660⟩, ⟨false, 130921266212750420⟩), (⟨false, 217409044063153635⟩, ⟨false, 219964878495003015⟩), (⟨false, 262416530377982376⟩, ⟨false, 262805199808877352⟩), (⟨false, 228950381492885976⟩, ⟨false, 230957238724481808⟩), (⟨false, 146539670250592872⟩, ⟨false, 149340770904552480⟩), (⟨false, 68390512043808240⟩, ⟨false, 70412863474734165⟩), (⟨false, 22697287839866420⟩, ⟨false, 23608211535388480⟩), (⟨false, 5084588935306320⟩, ⟨false, 5342911031693202⟩), (⟨false, 690325294114620⟩, ⟨false, 732839471651700⟩), (⟨false, 42956923323727⟩, ⟨false, 46070317662315⟩)],
    cumHiTbl := [⟨false, 1429241545838575⟩, ⟨false, 14236244393265463⟩, ⟨false, 66834437310317773⟩, ⟨false, 197755703523068193⟩, ⟨false, 417720582018071208⟩, ⟨false, 680525781826948560⟩, ⟨false, 909476163319835460⟩, ⟨false, 1056015833570429124⟩, ⟨false, 1124406345614237859⟩, ⟨false, 1147103633454104719⟩, ⟨false, 1152188222389411105⟩, ⟨false, 1152878547683525761⟩, ⟨false, 1152921504606849489⟩],
    cdfMidTbl := [⟨⟨false, 1392240607793058⟩, ⟨false, 1392240607793059⟩⟩, ⟨⟨false, 13931545512992670⟩, ⟨false, 13931545512992695⟩⟩, ⟨⟨false, 65693905914872490⟩, ⟨false, 65693905914872581⟩⟩, ⟨⟨false, 195194194885293870⟩, ⟨false, 195194194885294181⟩⟩, ⟨⟨false, 413885328392783370⟩, ⟨false, 413885328392784176⟩⟩, ⟨⟨false, 676506103160639754⟩, ⟨false, 676506103160641352⟩⟩, ⟨⟨false, 906466890986176830⟩, ⟨false, 906466890986179352⟩⟩, ⟨⟨false, 1054406653832364846⟩, ⟨false, 1054406653832368160⟩⟩, ⟨⟨false, 1123803998821755231⟩, ⟨false, 1123803998821759040⟩⟩, ⟨⟨false, 1146953319834505911⟩, ⟨false, 1146953319834509940⟩⟩, ⟨⟨false, 1152165716185079301⟩, ⟨false, 1152165716185083462⟩⟩, ⟨⟨false, 1152877015945670769⟩, ⟨false, 1152877015945674954⟩⟩, ⟨⟨false, 1152921504606845619⟩, ⟨false, 1152921504606849805⟩⟩] }

private theorem pc_b0_p42_31_eq :
    pc_b0_p42_31 = buildProbSlabCache spec_b0_p42.n ⟨171, 400⟩ ⟨172, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p42_32 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p42_32 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_30 spec_b0_p42 5
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨69203, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_32 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_33 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13813387], [0, 0, 0, 12856105], [0, 0, 0, 11898822], [0, 0, 0, 10941540], [0, 0, 0, 9984257]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11785982], [0, 0, 0, 11309390], [0, 0, 0, 10832798], [0, 0, 0, 10356206], [0, 0, 0, 9879613]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13814300], [0, 0, 0, 12860418], [0, 0, 0, 11906535], [0, 0, 0, 10952653], [0, 0, 0, 9998771]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p42_33 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_30 spec_b0_p42 5
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨69203, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_34 : SlimCountTreeJ := .split 3 t_b0_p42_32 t_b0_p42_33

private theorem ok_b0_p42_34 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_30 spec_b0_p42 5
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨69203, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨69203, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨69203, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_32 ok_b0_p42_33

private def t_b0_p42_35 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17727142], [0, 0, 0, 16773260], [0, 0, 0, 15819378], [0, 0, 0, 14865496], [0, 0, 0, 13911614]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9535653], [0, 0, 0, 8883184], [0, 0, 0, 8230714], [0, 0, 0, 7578245], [0, 0, 0, 6925775]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p42_35 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_30 spec_b0_p42 5
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨69203, 6400000⟩, lamU := ⟨138406, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_36 : SlimCountTreeJ := .split 1 t_b0_p42_34 t_b0_p42_35

private theorem ok_b0_p42_36 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_30 spec_b0_p42 5
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨69203, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨69203, 6400000⟩, lamU := ⟨138406, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_34 ok_b0_p42_35

private def t_b0_p42_37 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p42_37 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_31 spec_b0_p42 5
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨69203, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_38 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11789603], [0, 0, 0, 11313869], [0, 0, 0, 10838136], [0, 0, 0, 10362402], [0, 0, 0, 9886669]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11792921], [0, 0, 0, 11318053], [0, 0, 0, 10843185], [0, 0, 0, 10368317], [0, 0, 0, 9893449]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13813893], [0, 0, 0, 12863463], [0, 0, 0, 11913034], [0, 0, 0, 10962604], [0, 0, 0, 10012174]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11795939], [0, 0, 0, 11321942], [0, 0, 0, 10847946], [0, 0, 0, 10373949], [0, 0, 0, 9899952]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11798655], [0, 0, 0, 11325536], [0, 0, 0, 10852418], [0, 0, 0, 10379299], [0, 0, 0, 9906181]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [12], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13812171], [0, 0, 0, 12865245], [0, 0, 0, 11918320], [0, 0, 0, 10971394], [0, 0, 0, 10024468]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p42_38 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_31 spec_b0_p42 5
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨69203, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_39 : SlimCountTreeJ := .split 3 t_b0_p42_37 t_b0_p42_38

private theorem ok_b0_p42_39 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_31 spec_b0_p42 5
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨69203, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨69203, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨69203, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_37 ok_b0_p42_38

private def t_b0_p42_40 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17712563], [0, 0, 0, 16762133], [0, 0, 0, 15811704], [0, 0, 0, 14861274], [0, 0, 0, 13910844]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17696457], [0, 0, 0, 16749532], [0, 0, 0, 15802606], [0, 0, 0, 14855680], [0, 0, 0, 13908755]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩))) (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9521087], [0, 0, 0, 8871931], [0, 0, 0, 8222775], [0, 0, 0, 7573619], [0, 0, 0, 6924462]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13908755], [0, 0, 0, 12961829], [0, 0, 0, 12014903], [0, 0, 0, 11067978], [0, 0, 0, 10121052]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))))

private theorem ok_b0_p42_40 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_31 spec_b0_p42 5
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨69203, 6400000⟩, lamU := ⟨138406, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_40 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_41 : SlimCountTreeJ := .split 1 t_b0_p42_39 t_b0_p42_40

private theorem ok_b0_p42_41 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_31 spec_b0_p42 5
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨69203, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨69203, 6400000⟩, lamU := ⟨138406, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_39 ok_b0_p42_40

private def t_b0_p42_42 : SlimCountTreeJ := .split 0 t_b0_p42_36 t_b0_p42_41

private theorem ok_b0_p42_42 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_42 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_30_eq pc_b0_p42_31_eq ok_b0_p42_36 ok_b0_p42_41

private def t_b0_p42_43 : SlimCountTreeJ := .split 3 t_b0_p42_29 t_b0_p42_42

private theorem ok_b0_p42_43 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_29 ok_b0_p42_42

private def t_b0_p42_44 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17977054], [0, 0, 0, 16066493], [0, 0, 0, 14155931], [0, 0, 0, 12245370], [0, 0, 0, 10334808]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18171729], [0, 0, 0, 16261168], [0, 0, 0, 14350606], [0, 0, 0, 12440045], [0, 0, 0, 10529484]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 135223854788752341⟩), (false, ⟨false, 125565008018127174⟩), (false, ⟨false, 120735584632814590⟩), (false, ⟨false, 119528228786486444⟩), (false, ⟨false, 118924550863322371⟩), (false, ⟨false, 118886820993124616⟩), (true, ⟨false, 135223854788752341⟩), (true, ⟨false, 125565008018127174⟩), (true, ⟨false, 120735584632814590⟩), (true, ⟨false, 119528228786486444⟩), (true, ⟨false, 118924550863322371⟩), (true, ⟨false, 118886820993124616⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 18882936], [0, 0, 0, 16986324], [0, 0, 0, 15089711], [0, 0, 0, 13193099], [0, 0, 0, 11296487]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18137688], [0, 0, 0, 16241076], [0, 0, 0, 14344464], [0, 0, 0, 12447852], [0, 0, 0, 10551240]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p42_44 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨69203, 3200000⟩, lamU := ⟨138406, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_45 : SlimCountTreeJ := .split 1 t_b0_p42_43 t_b0_p42_44

private theorem ok_b0_p42_45 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨69203, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨69203, 3200000⟩, lamU := ⟨138406, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_43 ok_b0_p42_44

private def t_b0_p42_46 : SlimCountTreeJ := .split 0 t_b0_p42_28 t_b0_p42_45

private theorem ok_b0_p42_46 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_46 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_16_eq pc_b0_p42_17_eq ok_b0_p42_28 ok_b0_p42_45

private def t_b0_p42_47 : SlimCountTreeJ := .split 3 t_b0_p42_15 t_b0_p42_46

private theorem ok_b0_p42_47 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_15 ok_b0_p42_46

private def t_b0_p42_48 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 34071541], [0, 0, 0, 32147447], [0, 0, 0, 30223353], [0, 0, 0, 28299259], [0, 0, 0, 26375166]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23681418], [0, 0, 0, 22363348], [0, 0, 0, 21045278], [0, 0, 0, 19727208], [0, 0, 0, 18409138]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23434503], [0, 0, 0, 22111371], [0, 0, 0, 20788239], [0, 0, 0, 19465107], [0, 0, 0, 18141975]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16641353], [0, 0, 0, 15707134], [0, 0, 0, 14772914], [0, 0, 0, 13838694], [0, 0, 0, 12904475]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23345369], [0, 0, 0, 22031187], [0, 0, 0, 20717005], [0, 0, 0, 19402823], [0, 0, 0, 18088641]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16577754], [0, 0, 0, 15649854], [0, 0, 0, 14721954], [0, 0, 0, 13794053], [0, 0, 0, 12866153]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))))

private theorem ok_b0_p42_48 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_48 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_49 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 33933968], [0, 0, 0, 32023407], [0, 0, 0, 30112845], [0, 0, 0, 28202284], [0, 0, 0, 26291723]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 33786744], [0, 0, 0, 31890131], [0, 0, 0, 29993519], [0, 0, 0, 28096907], [0, 0, 0, 26200295]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23481769], [0, 0, 0, 22182569], [0, 0, 0, 20883370], [0, 0, 0, 19584171], [0, 0, 0, 18284972]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23249517], [0, 0, 0, 21944578], [0, 0, 0, 20639639], [0, 0, 0, 19334699], [0, 0, 0, 18029760]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16509392], [0, 0, 0, 15588018], [0, 0, 0, 14666644], [0, 0, 0, 13745270], [0, 0, 0, 12823896]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16343364], [0, 0, 0, 15428717], [0, 0, 0, 14514070], [0, 0, 0, 13599423], [0, 0, 0, 12684776]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16436342], [0, 0, 0, 15521695], [0, 0, 0, 14607047], [0, 0, 0, 13692400], [0, 0, 0, 12777753]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))))

private theorem ok_b0_p42_49 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_49 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_50 : SlimCountTreeJ := .split 0 t_b0_p42_48 t_b0_p42_49

private theorem ok_b0_p42_50 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_50 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_16_eq pc_b0_p42_17_eq ok_b0_p42_48 ok_b0_p42_49

private def t_b0_p42_51 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100352247490220401⟩), (false, ⟨false, 96170903844794551⟩), (false, ⟨false, 95648235889116319⟩), (false, ⟨false, 95517568900196761⟩), (false, ⟨false, 95452235405736982⟩), (true, ⟨false, 110788025210055683⟩), (true, ⟨false, 109742689298699220⟩), (true, ⟨false, 109612022309779662⟩), (true, ⟨false, 109546688815319883⟩), (true, ⟨false, 109514022068089993⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 18550343], [0, 0, 0, 17227211], [0, 0, 0, 15904079], [0, 0, 0, 14580947], [0, 0, 0, 13257815]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 18409138], [0, 0, 0, 15772998], [0, 0, 0, 13136858], [0, 0, 0, 10500718], [0, 0, 0, 7864578]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12837687], [0, 0, 0, 10976396], [0, 0, 0, 9115106], [0, 0, 0, 7253815], [0, 0, 0, 5392524]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p42_51 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_52 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18424179], [0, 0, 0, 16513617], [0, 0, 0, 14603056], [0, 0, 0, 12692495], [0, 0, 0, 10781933]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18388212], [0, 0, 0, 16491600], [0, 0, 0, 14594988], [0, 0, 0, 12698376], [0, 0, 0, 10801764]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12910410], [0, 0, 0, 11075768], [0, 0, 0, 9241125], [0, 0, 0, 7406482], [0, 0, 0, 5571839]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89240035258201011⟩), (false, ⟨false, 87380867856988489⟩), (false, ⟨false, 86451284156382228⟩), (false, ⟨false, 86218888231230663⟩), (false, ⟨false, 86102690268654880⟩), (false, ⟨false, 86044591287366989⟩), (true, ⟨false, 119062661207222123⟩), (true, ⟨false, 111625991602372039⟩), (true, ⟨false, 107907656799946997⟩), (true, ⟨false, 106048489398734476⟩), (true, ⟨false, 105932291436158693⟩), (true, ⟨false, 105874192454870801⟩), (true, ⟨false, 105845142964226855⟩)], [(true, ⟨false, 105822951593078196⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 13107426], [0, 0, 0, 11272783], [0, 0, 0, 9438141], [0, 0, 0, 7603498], [0, 0, 0, 5768855]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_b0_p42_52 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_52 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_53 : SlimCountTreeJ := .split 0 t_b0_p42_51 t_b0_p42_52

private theorem ok_b0_p42_53 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_53 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_16_eq pc_b0_p42_17_eq ok_b0_p42_51 ok_b0_p42_52

private def t_b0_p42_54 : SlimCountTreeJ := .split 3 t_b0_p42_50 t_b0_p42_53

private theorem ok_b0_p42_54 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_54 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_50 ok_b0_p42_53

private def t_b0_p42_55 : SlimCountTreeJ := .split 1 t_b0_p42_47 t_b0_p42_54

private theorem ok_b0_p42_55 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_55 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_47 ok_b0_p42_54

private def t_b0_p42_56 : SlimCountTreeJ := .split 3 t_b0_p42_14 t_b0_p42_55

private theorem ok_b0_p42_56 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_14 ok_b0_p42_55

private def t_b0_p42_57 : SlimCountTreeJ :=
  (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_b0_p42_57 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_57 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_58 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p42_58 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_58 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_59 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p42_59 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_59 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_60 : SlimCountTreeJ := .split 0 t_b0_p42_58 t_b0_p42_59

private theorem ok_b0_p42_60 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_60 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_16_eq pc_b0_p42_17_eq ok_b0_p42_58 ok_b0_p42_59

private def t_b0_p42_61 : SlimCountTreeJ := .split 3 t_b0_p42_57 t_b0_p42_60

private theorem ok_b0_p42_61 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_57 ok_b0_p42_60

private def t_b0_p42_62 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 67502825627664133⟩), (false, ⟨false, 54891786146115437⟩), (false, ⟨false, 53315406210921850⟩), (false, ⟨false, 52921311227123453⟩), (false, ⟨false, 52822787481173853⟩), (false, ⟨false, 52773525608199053⟩), (false, ⟨false, 52748894671711653⟩), (false, ⟨false, 52736579203467953⟩), (true, ⟨false, 25222078963097391⟩), (true, ⟨false, 12611039481548695⟩), (true, ⟨false, 9458279611161521⟩), (true, ⟨false, 7881899675967934⟩), (true, ⟨false, 7487804692169537⟩), (true, ⟨false, 7290757200270338⟩), (true, ⟨false, 7192233454320739⟩)], [(false, ⟨false, 52083089669786627⟩), (false, ⟨false, 51756344902945964⟩), (false, ⟨false, 51592972519525632⟩), (false, ⟨false, 51511286327815466⟩), (false, ⟨false, 51490864779887924⟩), (false, ⟨false, 51480654005924153⟩), (false, ⟨false, 51475548618942268⟩), (false, ⟨false, 51472995925451325⟩), (false, ⟨false, 51468507522491908⟩), (false, ⟨false, 51466263321012200⟩)], (.ownSingle 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 67869879757028207⟩), (false, ⟨false, 55442367340161549⟩), (false, ⟨false, 52335489235944884⟩), (false, ⟨false, 52141309354431342⟩), (false, ⟨false, 52092764384052956⟩), (false, ⟨false, 52068491898863763⟩), (true, ⟨false, 24855024833733316⟩), (true, ⟨false, 12427512416866658⟩), (true, ⟨false, 9320634312649993⟩), (true, ⟨false, 7767195260541661⟩), (true, ⟨false, 6990475734487495⟩), (true, ⟨false, 6602115971460412⟩), (true, ⟨false, 6407936089946870⟩), (true, ⟨false, 6310846149190099⟩), (true, ⟨false, 6262301178811714⟩), (true, ⟨false, 6238028693622521⟩), (true, ⟨false, 6225892451027925⟩)], [(false, ⟨false, 51502639587890708⟩), (false, ⟨false, 51219713432404181⟩), (false, ⟨false, 51078250354660917⟩), (false, ⟨false, 51007518815789285⟩), (false, ⟨false, 50972153046353469⟩), (false, ⟨false, 50954470161635561⟩), (false, ⟨false, 50945628719276607⟩), (false, ⟨false, 50941207998097130⟩), (false, ⟨false, 50938997637507392⟩), (false, ⟨false, 50815182907597821⟩), (false, ⟨false, 50753275542643036⟩), (false, ⟨false, 50722321860165643⟩), (false, ⟨false, 50706845018926947⟩), (false, ⟨false, 50699106598307599⟩), (false, ⟨false, 50695237387997925⟩), (false, ⟨false, 50693302782843088⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_b0_p42_62 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_63 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 0 .leafJointInward (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17997809], [0, 0, 0, 17324131], [0, 0, 0, 16650452], [0, 0, 0, 15976773], [0, 0, 0, 15303094]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 67502825627664133⟩), (false, ⟨false, 54891786146115437⟩), (false, ⟨false, 53315406210921850⟩), (false, ⟨false, 52921311227123453⟩), (false, ⟨false, 52822787481173853⟩), (false, ⟨false, 52773525608199053⟩), (false, ⟨false, 52748894671711653⟩), (false, ⟨false, 52736579203467953⟩), (true, ⟨false, 25222078963097391⟩), (true, ⟨false, 12611039481548695⟩), (true, ⟨false, 9458279611161521⟩), (true, ⟨false, 7881899675967934⟩), (true, ⟨false, 7487804692169537⟩), (true, ⟨false, 7290757200270338⟩), (true, ⟨false, 7192233454320739⟩)], [(false, ⟨false, 52083089669786627⟩), (false, ⟨false, 51756344902945964⟩), (false, ⟨false, 51592972519525632⟩), (false, ⟨false, 51511286327815466⟩), (false, ⟨false, 51490864779887924⟩), (false, ⟨false, 51480654005924153⟩), (false, ⟨false, 51475548618942268⟩), (false, ⟨false, 51472995925451325⟩), (false, ⟨false, 51468507522491908⟩), (false, ⟨false, 51466263321012200⟩)], (.ownSingle 11)⟩, [], [4], 1, true⟩)) .leafJointInward))

private theorem ok_b0_p42_63 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_63 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_64 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17908160], [0, 0, 0, 17239220], [0, 0, 0, 16570279], [0, 0, 0, 15901338], [0, 0, 0, 15232398]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17813826], [0, 0, 0, 17149770], [0, 0, 0, 16485713], [0, 0, 0, 15821657], [0, 0, 0, 15157600]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 67869879757028207⟩), (false, ⟨false, 55442367340161549⟩), (false, ⟨false, 52335489235944884⟩), (false, ⟨false, 52141309354431342⟩), (false, ⟨false, 52092764384052956⟩), (false, ⟨false, 52068491898863763⟩), (true, ⟨false, 24855024833733316⟩), (true, ⟨false, 12427512416866658⟩), (true, ⟨false, 9320634312649993⟩), (true, ⟨false, 7767195260541661⟩), (true, ⟨false, 6990475734487495⟩), (true, ⟨false, 6602115971460412⟩), (true, ⟨false, 6407936089946870⟩), (true, ⟨false, 6310846149190099⟩), (true, ⟨false, 6262301178811714⟩), (true, ⟨false, 6238028693622521⟩), (true, ⟨false, 6225892451027925⟩)], [(false, ⟨false, 51502639587890708⟩), (false, ⟨false, 51219713432404181⟩), (false, ⟨false, 51078250354660917⟩), (false, ⟨false, 51007518815789285⟩), (false, ⟨false, 50972153046353469⟩), (false, ⟨false, 50954470161635561⟩), (false, ⟨false, 50945628719276607⟩), (false, ⟨false, 50941207998097130⟩), (false, ⟨false, 50938997637507392⟩), (false, ⟨false, 50815182907597821⟩), (false, ⟨false, 50753275542643036⟩), (false, ⟨false, 50722321860165643⟩), (false, ⟨false, 50706845018926947⟩), (false, ⟨false, 50699106598307599⟩), (false, ⟨false, 50695237387997925⟩), (false, ⟨false, 50693302782843088⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward))

private theorem ok_b0_p42_64 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_64 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_65 : SlimCountTreeJ := .split 0 t_b0_p42_63 t_b0_p42_64

private theorem ok_b0_p42_65 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_65 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_16_eq pc_b0_p42_17_eq ok_b0_p42_63 ok_b0_p42_64

private def t_b0_p42_66 : SlimCountTreeJ := .split 3 t_b0_p42_62 t_b0_p42_65

private theorem ok_b0_p42_66 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_66 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_62 ok_b0_p42_65

private def t_b0_p42_67 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p42_67 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_67 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_68 : SlimCountTreeJ := .split 2 t_b0_p42_66 t_b0_p42_67

private theorem ok_b0_p42_68 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_68 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_66 ok_b0_p42_67

private def t_b0_p42_69 : SlimCountTreeJ := .split 1 t_b0_p42_61 t_b0_p42_68

private theorem ok_b0_p42_69 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_69 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_61 ok_b0_p42_68

private def t_b0_p42_70 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16977966], [0, 0, 0, 16043747], [0, 0, 0, 15109527], [0, 0, 0, 14175307], [0, 0, 0, 13241088]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110255212043307572⟩), (false, ⟨false, 103566204834770308⟩), (false, ⟨false, 100221701230501676⟩), (false, ⟨false, 99385575329434518⟩), (false, ⟨false, 98967512378900939⟩), (false, ⟨false, 98758480903634149⟩), (false, ⟨false, 98732351969225800⟩), (true, ⟨false, 80268086502447168⟩), (true, ⟨false, 76923582898178536⟩), (true, ⟨false, 75251331096044220⟩), (true, ⟨false, 74415205194977062⟩), (true, ⟨false, 74206173719710272⟩), (true, ⟨false, 74101657982076877⟩), (true, ⟨false, 74075529047668528⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 24555984], [0, 0, 0, 23241802], [0, 0, 0, 21927620], [0, 0, 0, 20613438], [0, 0, 0, 19299256]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p42_70 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨276812, 3200000⟩, lamU := ⟨346015, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_70 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_71 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20956073], [0, 0, 0, 20021854], [0, 0, 0, 19087634], [0, 0, 0, 18153414], [0, 0, 0, 17219195]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20865469], [0, 0, 0, 19937569], [0, 0, 0, 19009669], [0, 0, 0, 18081768], [0, 0, 0, 17153868]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p42_71 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨346015, 3200000⟩, lamU := ⟨415218, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_71 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_72 : SlimCountTreeJ := .split 1 t_b0_p42_70 t_b0_p42_71

private theorem ok_b0_p42_72 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨276812, 3200000⟩, lamU := ⟨346015, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨346015, 3200000⟩, lamU := ⟨415218, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_70 ok_b0_p42_71

private def t_b0_p42_73 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79376498623980547⟩), (false, ⟨false, 67519330178268604⟩), (false, ⟨false, 64555038066840618⟩), (false, ⟨false, 63072892011126625⟩), (false, ⟨false, 62331818983269628⟩), (false, ⟨false, 61961282469341130⟩), (false, ⟨false, 61868648340859005⟩), (false, ⟨false, 61845489808738474⟩), (true, ⟨false, 91685401619249324⟩), (true, ⟨false, 79828233173537381⟩), (true, ⟨false, 76863941062109395⟩), (true, ⟨false, 75381795006395402⟩), (true, ⟨false, 75011258492466903⟩), (true, ⟨false, 74964941428225840⟩)], [], .fast⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79589595517720510⟩), (false, ⟨false, 67708755525082581⟩), (false, ⟨false, 64738545526923099⟩), (false, ⟨false, 63253440527843358⟩), (false, ⟨false, 62510888028303487⟩), (false, ⟨false, 62325249903418519⟩), (false, ⟨false, 62232430840976035⟩), (true, ⟨false, 91566990913213304⟩), (true, ⟨false, 79686150920575375⟩), (true, ⟨false, 76715940922415893⟩), (true, ⟨false, 75230835923336152⟩), (true, ⟨false, 75045197798451184⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21037277], [0, 0, 0, 20109377], [0, 0, 0, 19181477], [0, 0, 0, 18253577], [0, 0, 0, 17325677]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23894653], [0, 0, 0, 22571521], [0, 0, 0, 21248388], [0, 0, 0, 19925256], [0, 0, 0, 18602124]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16764473], [0, 0, 0, 15830254], [0, 0, 0, 14896034], [0, 0, 0, 13961815], [0, 0, 0, 13027595]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23803611], [0, 0, 0, 22489429], [0, 0, 0, 21175248], [0, 0, 0, 19861066], [0, 0, 0, 18546884]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16699999], [0, 0, 0, 15772099], [0, 0, 0, 14844199], [0, 0, 0, 13916299], [0, 0, 0, 12988398]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p42_73 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨276812, 3200000⟩, lamU := ⟨346015, 3200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_73 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_74 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20795985], [0, 0, 0, 19861766], [0, 0, 0, 18927546], [0, 0, 0, 17993327], [0, 0, 0, 17059107]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20705358], [0, 0, 0, 19777458], [0, 0, 0, 18849557], [0, 0, 0, 17921657], [0, 0, 0, 16993757]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) .leafJointInward) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17086688], [0, 0, 0, 16152468], [0, 0, 0, 15218249], [0, 0, 0, 14284029], [0, 0, 0, 13349809]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17021125], [0, 0, 0, 16093225], [0, 0, 0, 15165324], [0, 0, 0, 14237424], [0, 0, 0, 13309524]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) .leafJointInward)))

private theorem ok_b0_p42_74 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨346015, 3200000⟩, lamU := ⟨415218, 3200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_74 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_75 : SlimCountTreeJ := .split 1 t_b0_p42_73 t_b0_p42_74

private theorem ok_b0_p42_75 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_75 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨276812, 3200000⟩, lamU := ⟨346015, 3200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨346015, 3200000⟩, lamU := ⟨415218, 3200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_73 ok_b0_p42_74

private def t_b0_p42_76 : SlimCountTreeJ := .split 2 t_b0_p42_72 t_b0_p42_75

private theorem ok_b0_p42_76 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_76 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_72 ok_b0_p42_75

private def t_b0_p42_77 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 29077223], [0, 0, 0, 27772284], [0, 0, 0, 26467344], [0, 0, 0, 25162405], [0, 0, 0, 23857466]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 28934779], [0, 0, 0, 27639367], [0, 0, 0, 26343956], [0, 0, 0, 25048544], [0, 0, 0, 23753133]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 110273314725819910⟩), (false, ⟨false, 103593358858538815⟩), (false, ⟨false, 100253380924898268⟩), (false, ⟨false, 99418386441488131⟩), (false, ⟨false, 99000889199783062⟩), (false, ⟨false, 98792140578930528⟩), (false, ⟨false, 98687766268504261⟩), (false, ⟨false, 98635579113291127⟩), (false, ⟨false, 98609485535684560⟩), (true, ⟨false, 80159470407373135⟩), (true, ⟨false, 76819492473732587⟩), (true, ⟨false, 75149503506912313⟩), (true, ⟨false, 74314509023502176⟩), (true, ⟨false, 73897011781797108⟩), (true, ⟨false, 73870918204190541⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17267030], [0, 0, 0, 16345655], [0, 0, 0, 15424281], [0, 0, 0, 14502907], [0, 0, 0, 13581533]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p42_77 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨276812, 3200000⟩, lamU := ⟨346015, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_77 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_78 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15078931], [0, 0, 0, 14409991], [0, 0, 0, 13741050], [0, 0, 0, 13072109], [0, 0, 0, 12403169]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15004941], [0, 0, 0, 14340885], [0, 0, 0, 13676828], [0, 0, 0, 13012772], [0, 0, 0, 12348715]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p42_78 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨346015, 3200000⟩, lamU := ⟨415218, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_78 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_79 : SlimCountTreeJ := .split 1 t_b0_p42_77 t_b0_p42_78

private theorem ok_b0_p42_79 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨276812, 3200000⟩, lamU := ⟨346015, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨346015, 3200000⟩, lamU := ⟨415218, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_77 ok_b0_p42_78

private def t_b0_p42_80 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79798505367093444⟩), (false, ⟨false, 67894915521234919⟩), (false, ⟨false, 64919018059770287⟩), (false, ⟨false, 63431069329037971⟩), (false, ⟨false, 62687094963671813⟩), (false, ⟨false, 62594098168001043⟩), (false, ⟨false, 62570848969083350⟩), (true, ⟨false, 91449080476722756⟩), (true, ⟨false, 79545490630864231⟩), (true, ⟨false, 76569593169399599⟩), (true, ⟨false, 75081644438667283⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 20937045], [0, 0, 0, 20015671], [0, 0, 0, 19094297], [0, 0, 0, 18172923], [0, 0, 0, 17251548]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 80003377985790984⟩), (false, ⟨false, 68077940297832890⟩), (false, ⟨false, 65096580875843366⟩), (false, ⟨false, 63605901164848604⟩), (false, ⟨false, 62860561309351223⟩), (true, ⟨false, 91331599226423492⟩), (true, ⟨false, 79406161538465398⟩), (true, ⟨false, 76424802116475874⟩), (true, ⟨false, 75679462260978493⟩), (true, ⟨false, 75306792333229802⟩), (true, ⟨false, 75120457369355457⟩), (true, ⟨false, 75073873628386870⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15124355], [0, 0, 0, 14460298], [0, 0, 0, 13796242], [0, 0, 0, 13132185], [0, 0, 0, 12468128]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16737850], [0, 0, 0, 15816476], [0, 0, 0, 14895102], [0, 0, 0, 13973728], [0, 0, 0, 13052354]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16630737], [0, 0, 0, 15709363], [0, 0, 0, 14787989], [0, 0, 0, 13866615], [0, 0, 0, 12945240]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16664029], [0, 0, 0, 15749382], [0, 0, 0, 14834735], [0, 0, 0, 13920088], [0, 0, 0, 13005441]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16556762], [0, 0, 0, 15642115], [0, 0, 0, 14727468], [0, 0, 0, 13812821], [0, 0, 0, 12898174]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p42_80 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨276812, 3200000⟩, lamU := ⟨346015, 3200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_80 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_81 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20609057], [0, 0, 0, 19687683], [0, 0, 0, 18766309], [0, 0, 0, 17844935], [0, 0, 0, 16923561]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14865823], [0, 0, 0, 14196883], [0, 0, 0, 13527942], [0, 0, 0, 12859001], [0, 0, 0, 12190061]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) .leafJointInward)) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20507181], [0, 0, 0, 19592534], [0, 0, 0, 18677887], [0, 0, 0, 17763240], [0, 0, 0, 16848593]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14965415], [0, 0, 0, 14301359], [0, 0, 0, 13637302], [0, 0, 0, 12973246], [0, 0, 0, 12309189]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14791720], [0, 0, 0, 14127664], [0, 0, 0, 13463607], [0, 0, 0, 12799551], [0, 0, 0, 12135494]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward))) (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12306639], [0, 0, 0, 11637699], [0, 0, 0, 10968758], [0, 0, 0, 10299817], [0, 0, 0, 9630877]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12210110], [0, 0, 0, 11541169], [0, 0, 0, 10872229], [0, 0, 0, 10203288], [0, 0, 0, 9534347]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12252049], [0, 0, 0, 11587992], [0, 0, 0, 10923936], [0, 0, 0, 10259879], [0, 0, 0, 9595823]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12155383], [0, 0, 0, 11491326], [0, 0, 0, 10827270], [0, 0, 0, 10163213], [0, 0, 0, 9499157]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p42_81 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨346015, 3200000⟩, lamU := ⟨415218, 3200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_81 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_82 : SlimCountTreeJ := .split 1 t_b0_p42_80 t_b0_p42_81

private theorem ok_b0_p42_82 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_82 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨276812, 3200000⟩, lamU := ⟨346015, 3200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨346015, 3200000⟩, lamU := ⟨415218, 3200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_80 ok_b0_p42_81

private def t_b0_p42_83 : SlimCountTreeJ := .split 2 t_b0_p42_79 t_b0_p42_82

private theorem ok_b0_p42_83 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_83 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_79 ok_b0_p42_82

private def t_b0_p42_84 : SlimCountTreeJ := .split 0 t_b0_p42_76 t_b0_p42_83

private theorem ok_b0_p42_84 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_84 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_16_eq pc_b0_p42_17_eq ok_b0_p42_76 ok_b0_p42_83

private def t_b0_p42_85 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 18750617], [0, 0, 0, 16114477], [0, 0, 0, 13478337], [0, 0, 0, 10842197], [0, 0, 0, 8206057]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13479379], [0, 0, 0, 11618089], [0, 0, 0, 9756798], [0, 0, 0, 7895507], [0, 0, 0, 6034216]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 77513456627247276⟩), (false, ⟨false, 75898592947512957⟩), (false, ⟨false, 75494877027579377⟩), (false, ⟨false, 75293019067612587⟩), (false, ⟨false, 75192090087629192⟩), (false, ⟨false, 75166857842633343⟩), (true, ⟨false, 110714317022507554⟩), (true, ⟨false, 104254862303570281⟩), (true, ⟨false, 102639998623835962⟩), (true, ⟨false, 101832566783968803⟩), (true, ⟨false, 101428850864035223⟩), (true, ⟨false, 101226992904068433⟩), (true, ⟨false, 101126063924085038⟩), (true, ⟨false, 101075599434093341⟩), (true, ⟨false, 101050367189097492⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13318490], [0, 0, 0, 11457199], [0, 0, 0, 9595908], [0, 0, 0, 7734618], [0, 0, 0, 5873327]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 3 (.split 0 (.slim (.leaf ⟨⟨[(false, ⟨false, 65889223492543317⟩), (false, ⟨false, 64516531336448664⟩), (false, ⟨false, 64430738076692748⟩), (false, ⟨false, 64387841446814790⟩), (false, ⟨false, 64366393131875811⟩), (true, ⟨false, 102348915255084689⟩), (true, ⟨false, 96858146630706079⟩), (true, ⟨false, 96171800552658752⟩), (true, ⟨false, 95828627513635089⟩), (true, ⟨false, 95785730883757131⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 9761238], [0, 0, 0, 9082971], [0, 0, 0, 8404704], [0, 0, 0, 7726437], [0, 0, 0, 7048171]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13445164], [0, 0, 0, 12127094], [0, 0, 0, 10809024], [0, 0, 0, 9490954], [0, 0, 0, 8172884]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_b0_p42_85 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_16 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_85 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_86 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13148875], [0, 0, 0, 11314232], [0, 0, 0, 9479589], [0, 0, 0, 7644947], [0, 0, 0, 5810304]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13386421], [0, 0, 0, 11551779], [0, 0, 0, 9717136], [0, 0, 0, 7882493], [0, 0, 0, 6047850]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 77704263794107871⟩), (false, ⟨false, 76085424965063957⟩), (false, ⟨false, 75276005550542000⟩), (false, ⟨false, 75225416837134377⟩), (false, ⟨false, 75200122480430566⟩), (true, ⟨false, 110682515828030788⟩), (true, ⟨false, 104207160511855132⟩), (true, ⟨false, 100969482853767304⟩), (true, ⟨false, 100868305426952059⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13236327], [0, 0, 0, 12314953], [0, 0, 0, 11393579], [0, 0, 0, 10472205], [0, 0, 0, 9550831]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77890690021280379⟩), (false, ⟨false, 76267967312503704⟩), (false, ⟨false, 75862286635309535⟩), (false, ⟨false, 75659446296712450⟩), (false, ⟨false, 75558026127413908⟩), (false, ⟨false, 75532671085089272⟩), (true, ⟨false, 110651444790168703⟩), (true, ⟨false, 104160553955062005⟩), (true, ⟨false, 102537831246285330⟩), (true, ⟨false, 101726469891896993⟩), (true, ⟨false, 101320789214702824⟩), (true, ⟨false, 101117948876105740⟩), (true, ⟨false, 101016528706807198⟩), (true, ⟨false, 100991173664482562⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 9573058], [0, 0, 0, 8909001], [0, 0, 0, 8244944], [0, 0, 0, 7580888], [0, 0, 0, 6916831]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13124258], [0, 0, 0, 11825058], [0, 0, 0, 10525859], [0, 0, 0, 9226660], [0, 0, 0, 7927460]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9452758], [0, 0, 0, 8535437], [0, 0, 0, 7618115], [0, 0, 0, 6700794], [0, 0, 0, 5783472]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_b0_p42_86 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_17 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_86 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_87 : SlimCountTreeJ := .split 0 t_b0_p42_85 t_b0_p42_86

private theorem ok_b0_p42_87 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_87 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_16_eq pc_b0_p42_17_eq ok_b0_p42_85 ok_b0_p42_86

private def t_b0_p42_88 : SlimCountTreeJ := .split 3 t_b0_p42_84 t_b0_p42_87

private theorem ok_b0_p42_88 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_88 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_84 ok_b0_p42_87

private def t_b0_p42_89 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56187186898361645⟩), (false, ⟨false, 52204461583419888⟩), (false, ⟨false, 50213098925949010⟩), (false, ⟨false, 49715258261581290⟩), (true, ⟨false, 46840491648940071⟩), (true, ⟨false, 38875041019056558⟩), (true, ⟨false, 37879359690321118⟩), (true, ⟨false, 37381519025953398⟩), (true, ⟨false, 37132598693769538⟩), (true, ⟨false, 37008138527677608⟩), (true, ⟨false, 36992581006916116⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21702534], [0, 0, 0, 20771889], [0, 0, 0, 19841243], [0, 0, 0, 18910598], [0, 0, 0, 17979952]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17441259], [0, 0, 0, 16510614], [0, 0, 0, 15579968], [0, 0, 0, 14649323], [0, 0, 0, 13718677]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 1 (.slim (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56583054882404789⟩), (false, ⟨false, 52603791993021029⟩), (false, ⟨false, 50614160548329149⟩), (false, ⟨false, 50116752687156179⟩), (false, ⟨false, 49992400721862936⟩), (false, ⟨false, 49976856726201280⟩), (true, ⟨false, 46444623664896926⟩), (true, ⟨false, 38486097886129406⟩), (true, ⟨false, 37491282163783466⟩), (true, ⟨false, 36993874302610496⟩), (true, ⟨false, 36745170372024011⟩), (true, ⟨false, 36620818406730768⟩), (true, ⟨false, 36605274411069112⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21492161], [0, 0, 0, 20574840], [0, 0, 0, 19657518], [0, 0, 0, 18740197], [0, 0, 0, 17822875]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17292356], [0, 0, 0, 16375035], [0, 0, 0, 15457713], [0, 0, 0, 14540392], [0, 0, 0, 13623070]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 67869879757028207⟩), (false, ⟨false, 55442367340161549⟩), (false, ⟨false, 52335489235944884⟩), (false, ⟨false, 52141309354431342⟩), (false, ⟨false, 52092764384052956⟩), (false, ⟨false, 52068491898863763⟩), (true, ⟨false, 24855024833733316⟩), (true, ⟨false, 12427512416866658⟩), (true, ⟨false, 9320634312649993⟩), (true, ⟨false, 7767195260541661⟩), (true, ⟨false, 6990475734487495⟩), (true, ⟨false, 6602115971460412⟩), (true, ⟨false, 6407936089946870⟩), (true, ⟨false, 6310846149190099⟩), (true, ⟨false, 6262301178811714⟩), (true, ⟨false, 6238028693622521⟩), (true, ⟨false, 6225892451027925⟩)], [(false, ⟨false, 51502639587890708⟩), (false, ⟨false, 51219713432404181⟩), (false, ⟨false, 51078250354660917⟩), (false, ⟨false, 51007518815789285⟩), (false, ⟨false, 50972153046353469⟩), (false, ⟨false, 50954470161635561⟩), (false, ⟨false, 50945628719276607⟩), (false, ⟨false, 50941207998097130⟩), (false, ⟨false, 50938997637507392⟩), (false, ⟨false, 50815182907597821⟩), (false, ⟨false, 50753275542643036⟩), (false, ⟨false, 50722321860165643⟩), (false, ⟨false, 50706845018926947⟩), (false, ⟨false, 50699106598307599⟩), (false, ⟨false, 50695237387997925⟩), (false, ⟨false, 50693302782843088⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_b0_p42_89 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_89 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_90 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 93189891776242450⟩), (false, ⟨false, 90730445083477633⟩), (false, ⟨false, 89500721737095225⟩), (false, ⟨false, 88885860063904021⟩), (false, ⟨false, 88578429227308419⟩), (false, ⟨false, 88501571518159518⟩), (false, ⟨false, 88463142663585068⟩), (false, ⟨false, 88443928236297843⟩), (true, ⟨false, 59026720626355592⟩), (true, ⟨false, 56567273933590775⟩), (true, ⟨false, 55337550587208367⟩), (true, ⟨false, 55030119750612765⟩), (true, ⟨false, 54876404332314964⟩), (true, ⟨false, 54799546623166063⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14027388], [0, 0, 0, 13096743], [0, 0, 0, 12166098], [0, 0, 0, 11235452], [0, 0, 0, 10304807]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9996096], [0, 0, 0, 9065450], [0, 0, 0, 8134805], [0, 0, 0, 7204160], [0, 0, 0, 6273514]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10265358], [0, 0, 0, 8914014], [0, 0, 0, 7562670], [0, 0, 0, 6211327], [0, 0, 0, 4859983]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 221659, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 1 (.slim (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7226697], [0, 0, 0, 6560698], [0, 0, 0, 5894700], [0, 0, 0, 5228702], [0, 0, 0, 4562704]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 67869879757028207⟩), (false, ⟨false, 55442367340161549⟩), (false, ⟨false, 52335489235944884⟩), (false, ⟨false, 52141309354431342⟩), (false, ⟨false, 52092764384052956⟩), (false, ⟨false, 52068491898863763⟩), (true, ⟨false, 24855024833733316⟩), (true, ⟨false, 12427512416866658⟩), (true, ⟨false, 9320634312649993⟩), (true, ⟨false, 7767195260541661⟩), (true, ⟨false, 6990475734487495⟩), (true, ⟨false, 6602115971460412⟩), (true, ⟨false, 6407936089946870⟩), (true, ⟨false, 6310846149190099⟩), (true, ⟨false, 6262301178811714⟩), (true, ⟨false, 6238028693622521⟩), (true, ⟨false, 6225892451027925⟩)], [(false, ⟨false, 51502639587890708⟩), (false, ⟨false, 51219713432404181⟩), (false, ⟨false, 51078250354660917⟩), (false, ⟨false, 51007518815789285⟩), (false, ⟨false, 50972153046353469⟩), (false, ⟨false, 50954470161635561⟩), (false, ⟨false, 50945628719276607⟩), (false, ⟨false, 50941207998097130⟩), (false, ⟨false, 50938997637507392⟩), (false, ⟨false, 50815182907597821⟩), (false, ⟨false, 50753275542643036⟩), (false, ⟨false, 50722321860165643⟩), (false, ⟨false, 50706845018926947⟩), (false, ⟨false, 50699106598307599⟩), (false, ⟨false, 50695237387997925⟩), (false, ⟨false, 50693302782843088⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_b0_p42_90 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_90 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_91 : SlimCountTreeJ := .split 3 t_b0_p42_89 t_b0_p42_90

private theorem ok_b0_p42_91 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_91 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_89 ok_b0_p42_90

private def t_b0_p42_92 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p42_92 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_92 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_93 : SlimCountTreeJ := .split 2 t_b0_p42_91 t_b0_p42_92

private theorem ok_b0_p42_93 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_93 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_91 ok_b0_p42_92

private def t_b0_p42_94 : SlimCountTreeJ := .split 1 t_b0_p42_88 t_b0_p42_93

private theorem ok_b0_p42_94 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_94 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_88 ok_b0_p42_93

private def t_b0_p42_95 : SlimCountTreeJ := .split 3 t_b0_p42_69 t_b0_p42_94

private theorem ok_b0_p42_95 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_95 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_69 ok_b0_p42_94

private def t_b0_p42_96 : SlimCountTreeJ := .split 1 t_b0_p42_56 t_b0_p42_95

private theorem ok_b0_p42_96 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_96 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_56 ok_b0_p42_95

private def t_b0_p42_97 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5013641], [0, 0, 0, 6367640], [0, 0, 0, 8274053], [0, 0, 0, 10180466], [0, 0, 0, 12086879]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5037667], [0, 0, 0, 6348474], [0, 0, 0, 8266437], [0, 0, 0, 10184400], [0, 0, 0, 12102362]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p42_97 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_97 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_98 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p42_98 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_98 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_99 : SlimCountTreeJ := .split 3 t_b0_p42_97 t_b0_p42_98

private theorem ok_b0_p42_99 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_99 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_97 ok_b0_p42_98

private def t_b0_p42_100 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5203184], [0, 0, 0, 6550759], [0, 0, 0, 8457172], [0, 0, 0, 10363585], [0, 0, 0, 12269999]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2997327], [0, 0, 0, 3634689], [0, 0, 0, 4663724], [0, 0, 0, 5692758], [0, 0, 0, 6721792]⟩) (.active ⟨[0, 0, 0, 249630], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5224415], [0, 0, 0, 6532634], [0, 0, 0, 8450597], [0, 0, 0, 10368559], [0, 0, 0, 12286522]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2282226], [0, 0, 0, 2751130], [0, 0, 0, 3536728], [0, 0, 0, 4322325], [0, 0, 0, 5107923]⟩) (.active ⟨[0, 0, 0, 950746], [0, 0, 0, 481841], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))

private theorem ok_b0_p42_100 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_100 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_101 : SlimCountTreeJ := .split 1 t_b0_p42_99 t_b0_p42_100

private theorem ok_b0_p42_101 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_101 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨69203, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 1600000⟩, lamU := ⟨138406, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_99 ok_b0_p42_100

private def t_b0_p42_102 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))))

private theorem ok_b0_p42_102 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_102 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_103 : SlimCountTreeJ := .split 3 t_b0_p42_101 t_b0_p42_102

private theorem ok_b0_p42_103 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_103 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_101 ok_b0_p42_102

private def t_b0_p42_104 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3257120], [0, 0, 0, 3831925], [0, 0, 0, 4860959], [0, 0, 0, 5889993], [0, 0, 0, 6919027]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2309136], [0, 0, 0, 2961019], [0, 0, 0, 3741886], [0, 0, 0, 4522752], [0, 0, 0, 5303619]⟩) (.active ⟨[0, 0, 0, 869273], [0, 0, 0, 217390], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4218426], [0, 0, 0, 5009899], [0, 0, 0, 6402388], [0, 0, 0, 7794877], [0, 0, 0, 9187366]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2477200], [0, 0, 0, 2901651], [0, 0, 0, 3687249], [0, 0, 0, 4472846], [0, 0, 0, 5258444]⟩) (.active ⟨[0, 0, 0, 687712], [0, 0, 0, 263261], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p42_104 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_104 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_105 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 18 (.active ⟨[0, 0, 0, 2532021], [0, 0, 0, 2908596], [0, 0, 0, 3285171], [0, 0, 0, 3661747], [0, 0, 0, 4038322]⟩) (.active ⟨[0, 0, 0, 646389], [0, 0, 0, 269813], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))

private theorem ok_b0_p42_105 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_105 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_106 : SlimCountTreeJ := .split 3 t_b0_p42_104 t_b0_p42_105

private theorem ok_b0_p42_106 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_106 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_104 ok_b0_p42_105

private def t_b0_p42_107 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3386287], [0, 0, 0, 3415892], [0, 0, 0, 3930409], [0, 0, 0, 4444927], [0, 0, 0, 4959444]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 67502825627664133⟩), (false, ⟨false, 54891786146115437⟩), (false, ⟨false, 53315406210921850⟩), (false, ⟨false, 52921311227123453⟩), (false, ⟨false, 52822787481173853⟩), (false, ⟨false, 52773525608199053⟩), (false, ⟨false, 52748894671711653⟩), (false, ⟨false, 52736579203467953⟩), (true, ⟨false, 25222078963097391⟩), (true, ⟨false, 12611039481548695⟩), (true, ⟨false, 9458279611161521⟩), (true, ⟨false, 7881899675967934⟩), (true, ⟨false, 7487804692169537⟩), (true, ⟨false, 7290757200270338⟩), (true, ⟨false, 7192233454320739⟩)], [(false, ⟨false, 52083089669786627⟩), (false, ⟨false, 51756344902945964⟩), (false, ⟨false, 51592972519525632⟩), (false, ⟨false, 51511286327815466⟩), (false, ⟨false, 51490864779887924⟩), (false, ⟨false, 51480654005924153⟩), (false, ⟨false, 51475548618942268⟩), (false, ⟨false, 51472995925451325⟩), (false, ⟨false, 51468507522491908⟩), (false, ⟨false, 51466263321012200⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 1 (.slim (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6442031], [0, 0, 0, 6308622], [0, 0, 0, 7267604], [0, 0, 0, 8226585], [0, 0, 0, 9185567]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4, 6], 4, true⟩)))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 67869879757028207⟩), (false, ⟨false, 55442367340161549⟩), (false, ⟨false, 52335489235944884⟩), (false, ⟨false, 52141309354431342⟩), (false, ⟨false, 52092764384052956⟩), (false, ⟨false, 52068491898863763⟩), (true, ⟨false, 24855024833733316⟩), (true, ⟨false, 12427512416866658⟩), (true, ⟨false, 9320634312649993⟩), (true, ⟨false, 7767195260541661⟩), (true, ⟨false, 6990475734487495⟩), (true, ⟨false, 6602115971460412⟩), (true, ⟨false, 6407936089946870⟩), (true, ⟨false, 6310846149190099⟩), (true, ⟨false, 6262301178811714⟩), (true, ⟨false, 6238028693622521⟩), (true, ⟨false, 6225892451027925⟩)], [(false, ⟨false, 51502639587890708⟩), (false, ⟨false, 51219713432404181⟩), (false, ⟨false, 51078250354660917⟩), (false, ⟨false, 51007518815789285⟩), (false, ⟨false, 50972153046353469⟩), (false, ⟨false, 50954470161635561⟩), (false, ⟨false, 50945628719276607⟩), (false, ⟨false, 50941207998097130⟩), (false, ⟨false, 50938997637507392⟩), (false, ⟨false, 50815182907597821⟩), (false, ⟨false, 50753275542643036⟩), (false, ⟨false, 50722321860165643⟩), (false, ⟨false, 50706845018926947⟩), (false, ⟨false, 50699106598307599⟩), (false, ⟨false, 50695237387997925⟩), (false, ⟨false, 50693302782843088⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_b0_p42_107 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_107 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_108 : SlimCountTreeJ :=
  (.split 0 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5325131], [0, 0, 0, 6105998], [0, 0, 0, 6886865], [0, 0, 0, 7667731], [0, 0, 0, 8448598]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4171216], [0, 0, 0, 4774417], [0, 0, 0, 5377618], [0, 0, 0, 5980819], [0, 0, 0, 6584020]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5333604], [0, 0, 0, 6119201], [0, 0, 0, 6904799], [0, 0, 0, 7690396], [0, 0, 0, 8475994]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 67869879757028207⟩), (false, ⟨false, 55442367340161549⟩), (false, ⟨false, 52335489235944884⟩), (false, ⟨false, 52141309354431342⟩), (false, ⟨false, 52092764384052956⟩), (false, ⟨false, 52068491898863763⟩), (true, ⟨false, 24855024833733316⟩), (true, ⟨false, 12427512416866658⟩), (true, ⟨false, 9320634312649993⟩), (true, ⟨false, 7767195260541661⟩), (true, ⟨false, 6990475734487495⟩), (true, ⟨false, 6602115971460412⟩), (true, ⟨false, 6407936089946870⟩), (true, ⟨false, 6310846149190099⟩), (true, ⟨false, 6262301178811714⟩), (true, ⟨false, 6238028693622521⟩), (true, ⟨false, 6225892451027925⟩)], [(false, ⟨false, 51502639587890708⟩), (false, ⟨false, 51219713432404181⟩), (false, ⟨false, 51078250354660917⟩), (false, ⟨false, 51007518815789285⟩), (false, ⟨false, 50972153046353469⟩), (false, ⟨false, 50954470161635561⟩), (false, ⟨false, 50945628719276607⟩), (false, ⟨false, 50941207998097130⟩), (false, ⟨false, 50938997637507392⟩), (false, ⟨false, 50815182907597821⟩), (false, ⟨false, 50753275542643036⟩), (false, ⟨false, 50722321860165643⟩), (false, ⟨false, 50706845018926947⟩), (false, ⟨false, 50699106598307599⟩), (false, ⟨false, 50695237387997925⟩), (false, ⟨false, 50693302782843088⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_b0_p42_108 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_108 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_109 : SlimCountTreeJ := .split 3 t_b0_p42_107 t_b0_p42_108

private theorem ok_b0_p42_109 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_109 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_107 ok_b0_p42_108

private def t_b0_p42_110 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p42_110 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_110 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_111 : SlimCountTreeJ := .split 2 t_b0_p42_109 t_b0_p42_110

private theorem ok_b0_p42_111 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_111 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_109 ok_b0_p42_110

private def t_b0_p42_112 : SlimCountTreeJ := .split 1 t_b0_p42_106 t_b0_p42_111

private theorem ok_b0_p42_112 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_112 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_106 ok_b0_p42_111

private def t_b0_p42_113 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩))

private theorem ok_b0_p42_113 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_113 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_114 : SlimCountTreeJ := .split 3 t_b0_p42_112 t_b0_p42_113

private theorem ok_b0_p42_114 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_114 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_112 ok_b0_p42_113

private def t_b0_p42_115 : SlimCountTreeJ := .split 1 t_b0_p42_103 t_b0_p42_114

private theorem ok_b0_p42_115 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_115 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_103 ok_b0_p42_114

private def t_b0_p42_116 : SlimCountTreeJ := .split 3 t_b0_p42_96 t_b0_p42_115

private theorem ok_b0_p42_116 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_116 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_96 ok_b0_p42_115

private def t_b0_p42_117 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p42_117 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 400000⟩, lamU := ⟨138406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_117 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_118 : SlimCountTreeJ := .split 1 t_b0_p42_116 t_b0_p42_117

private theorem ok_b0_p42_118 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      spec_b0_p42.rootBoxShift t_b0_p42_118 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 400000⟩, lamU := ⟨138406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_116 ok_b0_p42_117

private def t_b0_p42_119 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 91441062588793477⟩), (false, ⟨false, 91032843559379220⟩), (false, ⟨false, 90828734044672091⟩), (true, ⟨false, 91441062588793477⟩), (true, ⟨false, 91032843559379220⟩), (true, ⟨false, 90828734044672091⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11405899], [0, 0, 0, 10391901], [0, 0, 0, 9377903], [0, 0, 0, 8363906], [0, 0, 0, 7349908]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))))

private theorem ok_b0_p42_119 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_119 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_120 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))))

private theorem ok_b0_p42_120 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_120 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_121 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 65875290524134578⟩), (false, ⟨false, 54445072723714734⟩), (false, ⟨false, 48729963823504812⟩), (false, ⟨false, 48015575210978571⟩), (false, ⟨false, 47993250566837126⟩), (true, ⟨false, 22860435600839687⟩), (true, ⟨false, 11430217800419843⟩), (true, ⟨false, 5715108900209921⟩), (true, ⟨false, 4286331675157440⟩), (true, ⟨false, 3571943062631200⟩), (true, ⟨false, 3393345909499640⟩), (true, ⟨false, 3348696621216750⟩), (true, ⟨false, 3326371977075305⟩), (true, ⟨false, 3315209655004582⟩)], [(false, ⟨false, 46748651655951567⟩), (false, ⟨false, 46437501928230177⟩), (false, ⟨false, 46281927064369482⟩), (false, ⟨false, 46204139632439134⟩), (false, ⟨false, 46165245916473960⟩), (false, ⟨false, 46145799058491373⟩), (false, ⟨false, 46136075629500080⟩), (false, ⟨false, 46131213915004433⟩), (false, ⟨false, 46128783057756610⟩), (false, ⟨false, 46127567629132698⟩), (true, ⟨false, 3108009051566795⟩), (true, ⟨false, 3004408749847902⟩), (true, ⟨false, 2952608598988455⟩), (true, ⟨false, 2926708523558732⟩), (true, ⟨false, 2913758485843870⟩), (true, ⟨false, 2907283466986439⟩), (true, ⟨false, 2905664712272081⟩), (true, ⟨false, 2904855334914902⟩), (false, ⟨false, 46078931493103982⟩), (false, ⟨false, 46054613425089624⟩), (false, ⟨false, 46042454391082445⟩), (false, ⟨false, 46036374874078855⟩), (false, ⟨false, 46033335115577060⟩), (false, ⟨false, 46031815236326163⟩), (false, ⟨false, 46031055296700714⟩), (true, ⟨false, 2882161152610879⟩), (true, ⟨false, 2870814061458867⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward))) (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 16000232], [0, 0, 0, 14980234], [0, 0, 0, 13960236], [0, 0, 0, 12940238], [0, 0, 0, 11920240]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 15984486], [0, 0, 0, 14957021], [0, 0, 0, 13929557], [0, 0, 0, 12902092], [0, 0, 0, 11874628]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68274765354565924⟩), (false, ⟨false, 66860544090076543⟩), (false, ⟨false, 66153433457831852⟩), (false, ⟨false, 65799878141709507⟩), (false, ⟨false, 65623100483648334⟩), (false, ⟨false, 65534711654617748⟩), (false, ⟨false, 65490517240102455⟩), (false, ⟨false, 65479468636473631⟩), (true, ⟨false, 33941310347745141⟩), (true, ⟨false, 31112867818766379⟩), (true, ⟨false, 30405757186521688⟩), (true, ⟨false, 30317368357491101⟩), (true, ⟨false, 30273173942975808⟩)], [(false, ⟨false, 65461498471098821⟩), (false, ⟨false, 65452513388411416⟩), (false, ⟨false, 65443534886595120⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 16221953], [0, 0, 0, 15194488], [0, 0, 0, 14167024], [0, 0, 0, 13139559], [0, 0, 0, 12112095]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))))) .leafJointInward)

private theorem ok_b0_p42_121 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_121 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_122 : SlimCountTreeJ := .split 1 t_b0_p42_120 t_b0_p42_121

private theorem ok_b0_p42_122 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_122 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨138406, 1600000⟩, lamU := ⟨207609, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨207609, 1600000⟩, lamU := ⟨276812, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_120 ok_b0_p42_121

private def t_b0_p42_123 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15978157], [0, 0, 0, 13250399], [0, 0, 0, 10522642], [0, 0, 0, 7794884], [0, 0, 0, 5067127]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward))

private theorem ok_b0_p42_123 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_123 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_124 : SlimCountTreeJ := .split 3 t_b0_p42_122 t_b0_p42_123

private theorem ok_b0_p42_124 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_124 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_122 ok_b0_p42_123

private def t_b0_p42_125 : SlimCountTreeJ := .split 1 t_b0_p42_119 t_b0_p42_124

private theorem ok_b0_p42_125 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_125 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨69203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 800000⟩, lamU := ⟨138406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_119 ok_b0_p42_124

private def t_b0_p42_126 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_126 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_126 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_127 : SlimCountTreeJ := .split 3 t_b0_p42_125 t_b0_p42_126

private theorem ok_b0_p42_127 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_127 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_125 ok_b0_p42_126

private def t_b0_p42_128 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p42_128 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 400000⟩, lamU := ⟨138406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ } t_b0_p42_128 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_129 : SlimCountTreeJ := .split 1 t_b0_p42_127 t_b0_p42_128

private theorem ok_b0_p42_129 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      spec_b0_p42.rootBoxShift t_b0_p42_129 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨69203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨69203, 400000⟩, lamU := ⟨138406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 50000⟩, a0U := ⟨7149, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_127 ok_b0_p42_128

private def t_b0_p42_130 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_130 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 7
      spec_b0_p42.rootBoxShift t_b0_p42_130 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_131 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_131 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 8
      spec_b0_p42.rootBoxShift t_b0_p42_131 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_132 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_132 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 9
      spec_b0_p42.rootBoxShift t_b0_p42_132 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_133 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_133 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 10
      spec_b0_p42.rootBoxShift t_b0_p42_133 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_134 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_134 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 11
      spec_b0_p42.rootBoxShift t_b0_p42_134 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_135 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_135 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 12
      spec_b0_p42.rootBoxShift t_b0_p42_135 = true := by
  prawitz_kernel_rfl

private def roots_b0_p42 : List SlimCountTreeJ :=
  [t_b0_p42_1, t_b0_p42_2, t_b0_p42_3, t_b0_p42_4, t_b0_p42_13, t_b0_p42_118, t_b0_p42_129, t_b0_p42_130, t_b0_p42_131, t_b0_p42_132, t_b0_p42_133, t_b0_p42_134, t_b0_p42_135]

private theorem roots_b0_p42_ok :
    checkJointCountForestFast spec_b0_p42 roots_b0_p42 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p42_eq rc0_b0_p42_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p42_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p42_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p42_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p42_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p42_13
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p42_118
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p42_129
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p42_130
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p42_131
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p42_132
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p42_133
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p42_134
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p42_135
    (by decide))))))))))))))

theorem b0_p42_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p42 P H) :
    Real.sqrt (spec_b0_p42.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p42.n H - gaussianCDF (H / Real.sqrt (spec_b0_p42.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p42_ok

end BerryEsseen.Data.Finite12To14.N12

end
