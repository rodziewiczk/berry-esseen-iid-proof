module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p49 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨49, 100⟩, pU := ⟨50, 100⟩,
    lamMax := ⟨58537, 500000⟩, d0 := ⟨41051, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨1037573, 1000000⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨17, 10⟩,
    outer0 := ⟨367283, 1000000⟩, outer1 := ⟨357283, 1000000⟩,
    hMinus := ⟨365267, 250000⟩, hPlus := ⟨365267, 250000⟩,
    dCap := ⟨278717, 500000⟩,
    bCharge := ⟨121561, 1000000⟩, gCharge := ⟨10617939, 1000000⟩, hCharge := ⟨465383, 125000⟩,
    gapA := ⟨890379, 1000000⟩, gapB := ⟨910013, 1000000⟩,
    quads := [
    { a := ⟨false, 55843, 125000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 17073, 1000000⟩, ⟨false, 36731, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p49 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_b0_p49_eq :
    sqN_b0_p49 = sqrtCheckedF (DInterval.ofNat spec_b0_p49.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p49 : ProbSlabCache :=
  { n := 12, pL := ⟨49, 100⟩, pU := ⟨50, 100⟩,
    massTbl := [(⟨false, 281474976710656⟩, ⟨false, 356978329587974⟩), (⟨false, 3377699720527872⟩, ⟨false, 4115750152896636⟩), (⟨false, 18577348462903296⟩, ⟨false, 21748915023640068⟩), (⟨false, 61924494876344320⟩, ⟨false, 69653387984206840⟩), (⟨false, 139330113471774720⟩, ⟨false, 150574235789388015⟩), (⟨false, 222928181554839552⟩, ⟨false, 231470982076235616⟩), (⟨false, 259459303438394136⟩, ⟨false, 260082878480646144⟩), (⟨false, 213672367537500960⟩, ⟨false, 222928181554839552⟩), (⟨false, 128308161879136800⟩, ⟨false, 139330113471774720⟩), (⟨false, 54789541891744660⟩, ⟨false, 61924494876344320⟩), (⟨false, 15792279721738146⟩, ⟨false, 18577348462903296⟩), (⟨false, 2758722660838392⟩, ⟨false, 3377699720527872⟩), (⟨false, 220878121537715⟩, ⟨false, 281474976710656⟩)],
    cumHiTbl := [⟨false, 356978329587974⟩, ⟨false, 4472728482484610⟩, ⟨false, 26221643506124678⟩, ⟨false, 95875031490331518⟩, ⟨false, 246449267279719533⟩, ⟨false, 477920249355955149⟩, ⟨false, 737379552794350209⟩, ⟨false, 951051920331851961⟩, ⟨false, 1079360082210989256⟩, ⟨false, 1134149624102734136⟩, ⟨false, 1149941903824472348⟩, ⟨false, 1152700626485310764⟩, ⟨false, 1152921504606848480⟩],
    cdfMidTbl := [⟨⟨false, 317173049113380⟩, ⟨false, 317173049113381⟩⟩, ⟨⟨false, 4047881785219272⟩, ⟨false, 4047881785219297⟩⟩, ⟨⟨false, 24160465020958464⟩, ⟨false, 24160465020958555⟩⟩, ⟨⟨false, 89874845890205244⟩, ⟨false, 89874845890205775⟩⟩, ⟨⟨false, 234804334391440539⟩, ⟨false, 234804334391441565⟩⟩, ⟨⟨false, 462099690615160059⟩, ⟨false, 462099690615161877⟩⟩, ⟨⟨false, 722026558375948287⟩, ⟨false, 722026558375951029⟩⟩, ⟨⟨false, 940409245009481247⟩, ⟨false, 940409245009484781⟩⟩, ⟨⟨false, 1074195668132747127⟩, ⟨false, 1074195668132751156⟩⟩, ⟨⟨false, 1132478862364664947⟩, ⟨false, 1132478862364669196⟩⟩, ⟨⟨false, 1149617583836822947⟩, ⟨false, 1149617583836827328⟩⟩, ⟨⟨false, 1152672009445722391⟩, ⟨false, 1152672009445726796⟩⟩, ⟨⟨false, 1152921504606845366⟩, ⟨false, 1152921504606849772⟩⟩] }

private theorem rc0_b0_p49_eq :
    rc0_b0_p49 = buildProbSlabCache spec_b0_p49.n
      spec_b0_p49.rootBoxShift.pL spec_b0_p49.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p49_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_1 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 0
      spec_b0_p49.rootBoxShift t_b0_p49_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_2 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 1
      spec_b0_p49.rootBoxShift t_b0_p49_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_3 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 2
      spec_b0_p49.rootBoxShift t_b0_p49_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_4 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 3
      spec_b0_p49.rootBoxShift t_b0_p49_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_5 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 4
      spec_b0_p49.rootBoxShift t_b0_p49_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_6 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) .leafJointInward))))

private theorem ok_b0_p49_6 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 5
      spec_b0_p49.rootBoxShift t_b0_p49_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_7 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)

private theorem ok_b0_p49_7 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ } t_b0_p49_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_8 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))) .leafJointInward)

private theorem ok_b0_p49_8 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ } t_b0_p49_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_9 : SlimCountTreeJ := .split 3 t_b0_p49_7 t_b0_p49_8

private theorem ok_b0_p49_9 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ } t_b0_p49_9 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_7 ok_b0_p49_8

private def t_b0_p49_10 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)

private theorem ok_b0_p49_10 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ } t_b0_p49_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_11 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [10], 4, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 28163437], [0, 0, 0, 25509504], [0, 0, 0, 22855570], [0, 0, 0, 20201637], [0, 0, 0, 17547703]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)))))

private theorem ok_b0_p49_11 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨58537, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ } t_b0_p49_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_12 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 6, true⟩))))

private theorem ok_b0_p49_12 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨58537, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ } t_b0_p49_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_13 : SlimCountTreeJ := .split 3 t_b0_p49_11 t_b0_p49_12

private theorem ok_b0_p49_13 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨58537, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ } t_b0_p49_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨58537, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨58537, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_11 ok_b0_p49_12

private def t_b0_p49_14 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p49_14 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨58537, 1000000⟩, lamU := ⟨117074, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ } t_b0_p49_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_15 : SlimCountTreeJ := .split 1 t_b0_p49_13 t_b0_p49_14

private theorem ok_b0_p49_15 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ } t_b0_p49_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨58537, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨58537, 1000000⟩, lamU := ⟨117074, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_13 ok_b0_p49_14

private def t_b0_p49_16 : SlimCountTreeJ := .split 3 t_b0_p49_10 t_b0_p49_15

private theorem ok_b0_p49_16 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ } t_b0_p49_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_10 ok_b0_p49_15

private def t_b0_p49_17 : SlimCountTreeJ := .split 2 t_b0_p49_9 t_b0_p49_16

private theorem ok_b0_p49_17 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ } t_b0_p49_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_9 ok_b0_p49_16

private def t_b0_p49_18 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_b0_p49_18 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ } t_b0_p49_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_19 : SlimCountTreeJ := .split 3 t_b0_p49_17 t_b0_p49_18

private theorem ok_b0_p49_19 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      spec_b0_p49.rootBoxShift t_b0_p49_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨58537, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨41051, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_17 ok_b0_p49_18

private def t_b0_p49_20 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p49_20 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 7
      spec_b0_p49.rootBoxShift t_b0_p49_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_21 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_21 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 8
      spec_b0_p49.rootBoxShift t_b0_p49_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_22 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_22 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 9
      spec_b0_p49.rootBoxShift t_b0_p49_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_23 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_23 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 10
      spec_b0_p49.rootBoxShift t_b0_p49_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_24 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_24 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 11
      spec_b0_p49.rootBoxShift t_b0_p49_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_25 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_25 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 12
      spec_b0_p49.rootBoxShift t_b0_p49_25 = true := by
  prawitz_kernel_rfl

private def roots_b0_p49 : List SlimCountTreeJ :=
  [t_b0_p49_1, t_b0_p49_2, t_b0_p49_3, t_b0_p49_4, t_b0_p49_5, t_b0_p49_6, t_b0_p49_19, t_b0_p49_20, t_b0_p49_21, t_b0_p49_22, t_b0_p49_23, t_b0_p49_24, t_b0_p49_25]

private theorem roots_b0_p49_ok :
    checkJointCountForestFast spec_b0_p49 roots_b0_p49 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p49_eq rc0_b0_p49_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p49_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p49_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p49_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p49_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p49_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p49_6
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p49_19
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p49_20
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p49_21
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p49_22
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p49_23
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p49_24
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p49_25
    (by decide))))))))))))))

theorem b0_p49_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p49 P H) :
    Real.sqrt (spec_b0_p49.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p49.n H - gaussianCDF (H / Real.sqrt (spec_b0_p49.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p49_ok

end BerryEsseen.Data.Finite12To14.N12

end
