module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p50 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨50, 100⟩, pU := ⟨51, 100⟩,
    lamMax := ⟨12863, 125000⟩, d0 := ⟨35309, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨1033003, 1000000⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨17, 10⟩,
    outer0 := ⟨178159, 500000⟩, outer1 := ⟨183159, 500000⟩,
    hMinus := ⟨72267, 50000⟩, hPlus := ⟨72267, 50000⟩,
    dCap := ⟨539727, 1000000⟩,
    bCharge := ⟨158711, 1000000⟩, gCharge := ⟨5395557, 500000⟩, hCharge := ⟨3702659, 1000000⟩,
    gapA := ⟨92251, 100000⟩, gapB := ⟨225713, 250000⟩,
    quads := [
    { a := ⟨false, 17303, 40000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 8603, 250000⟩, ⟨false, 14707, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p50 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_b0_p50_eq :
    sqN_b0_p50 = sqrtCheckedF (DInterval.ofNat spec_b0_p50.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p50 : ProbSlabCache :=
  { n := 12, pL := ⟨50, 100⟩, pU := ⟨51, 100⟩,
    massTbl := [(⟨false, 220878121537715⟩, ⟨false, 281474976710656⟩), (⟨false, 2758722660838392⟩, ⟨false, 3377699720527872⟩), (⟨false, 15792279721738146⟩, ⟨false, 18577348462903296⟩), (⟨false, 54789541891744660⟩, ⟨false, 61924494876344320⟩), (⟨false, 128308161879136800⟩, ⟨false, 139330113471774720⟩), (⟨false, 213672367537500960⟩, ⟨false, 222928181554839552⟩), (⟨false, 259459303438394136⟩, ⟨false, 260082878480646144⟩), (⟨false, 222928181554839552⟩, ⟨false, 231470982076235616⟩), (⟨false, 139330113471774720⟩, ⟨false, 150574235789388015⟩), (⟨false, 61924494876344320⟩, ⟨false, 69653387984206840⟩), (⟨false, 18577348462903296⟩, ⟨false, 21748915023640068⟩), (⟨false, 3377699720527872⟩, ⟨false, 4115750152896636⟩), (⟨false, 281474976710656⟩, ⟨false, 356978329587974⟩)],
    cumHiTbl := [⟨false, 281474976710656⟩, ⟨false, 3659174697238528⟩, ⟨false, 22236523160141824⟩, ⟨false, 84161018036486144⟩, ⟨false, 223491131508260864⟩, ⟨false, 446419313063100416⟩, ⟨false, 706502191543746560⟩, ⟨false, 929430373098586112⟩, ⟨false, 1068760486570360832⟩, ⟨false, 1130684981446705152⟩, ⟨false, 1149262329909608448⟩, ⟨false, 1152640029630136320⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 249495161122975⟩, ⟨false, 249495161122976⟩⟩, ⟨⟨false, 3303920770022419⟩, ⟨false, 3303920770022444⟩⟩, ⟨⟨false, 20442642242180419⟩, ⟨false, 20442642242180576⟩⟩, ⟨⟨false, 78725836474098239⟩, ⟨false, 78725836474098616⟩⟩, ⟨⟨false, 212512259597364119⟩, ⟨false, 212512259597364991⟩⟩, ⟨⟨false, 430894946230897079⟩, ⟨false, 430894946230898743⟩⟩, ⟨⟨false, 690821813991685307⟩, ⟨false, 690821813991687895⟩⟩, ⟨⟨false, 918117170215404827⟩, ⟨false, 918117170215408207⟩⟩, ⟨⟨false, 1063046658716640122⟩, ⟨false, 1063046658716643997⟩⟩, ⟨⟨false, 1128761039585886902⟩, ⟨false, 1128761039585891217⟩⟩, ⟨⟨false, 1148873622821626094⟩, ⟨false, 1148873622821630475⟩⟩, ⟨⟨false, 1152604331557731986⟩, ⟨false, 1152604331557736391⟩⟩, ⟨⟨false, 1152921504606845366⟩, ⟨false, 1152921504606849772⟩⟩] }

private theorem rc0_b0_p50_eq :
    rc0_b0_p50 = buildProbSlabCache spec_b0_p50.n
      spec_b0_p50.rootBoxShift.pL spec_b0_p50.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p50_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_1 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 0
      spec_b0_p50.rootBoxShift t_b0_p50_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_2 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 1
      spec_b0_p50.rootBoxShift t_b0_p50_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_3 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 2
      spec_b0_p50.rootBoxShift t_b0_p50_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_4 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 3
      spec_b0_p50.rootBoxShift t_b0_p50_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_5 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 4
      spec_b0_p50.rootBoxShift t_b0_p50_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_6 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, false⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) .leafJointInward))))

private theorem ok_b0_p50_6 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 5
      spec_b0_p50.rootBoxShift t_b0_p50_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_7 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)

private theorem ok_b0_p50_7 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ } t_b0_p50_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_8 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))) .leafJointInward)

private theorem ok_b0_p50_8 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ } t_b0_p50_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_9 : SlimCountTreeJ := .split 3 t_b0_p50_7 t_b0_p50_8

private theorem ok_b0_p50_9 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ } t_b0_p50_9 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_7 ok_b0_p50_8

private def t_b0_p50_10 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)

private theorem ok_b0_p50_10 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ } t_b0_p50_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_11 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [10], 4, true⟩))

private theorem ok_b0_p50_11 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨12863, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ } t_b0_p50_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_12 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))

private theorem ok_b0_p50_12 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨12863, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ } t_b0_p50_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_13 : SlimCountTreeJ := .split 3 t_b0_p50_11 t_b0_p50_12

private theorem ok_b0_p50_13 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨12863, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ } t_b0_p50_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨12863, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨12863, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_11 ok_b0_p50_12

private def t_b0_p50_14 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p50_14 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨12863, 250000⟩, lamU := ⟨25726, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ } t_b0_p50_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_15 : SlimCountTreeJ := .split 1 t_b0_p50_13 t_b0_p50_14

private theorem ok_b0_p50_15 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ } t_b0_p50_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨12863, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨12863, 250000⟩, lamU := ⟨25726, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_13 ok_b0_p50_14

private def t_b0_p50_16 : SlimCountTreeJ := .split 3 t_b0_p50_10 t_b0_p50_15

private theorem ok_b0_p50_16 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ } t_b0_p50_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_10 ok_b0_p50_15

private def t_b0_p50_17 : SlimCountTreeJ := .split 2 t_b0_p50_9 t_b0_p50_16

private theorem ok_b0_p50_17 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ } t_b0_p50_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_9 ok_b0_p50_16

private def t_b0_p50_18 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_b0_p50_18 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ } t_b0_p50_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_19 : SlimCountTreeJ := .split 3 t_b0_p50_17 t_b0_p50_18

private theorem ok_b0_p50_19 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      spec_b0_p50.rootBoxShift t_b0_p50_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨12863, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨35309, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_17 ok_b0_p50_18

private def t_b0_p50_20 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p50_20 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      spec_b0_p50.rootBoxShift t_b0_p50_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_21 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_21 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 8
      spec_b0_p50.rootBoxShift t_b0_p50_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_22 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_22 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 9
      spec_b0_p50.rootBoxShift t_b0_p50_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_23 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_23 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 10
      spec_b0_p50.rootBoxShift t_b0_p50_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_24 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_24 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 11
      spec_b0_p50.rootBoxShift t_b0_p50_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_25 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_25 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 12
      spec_b0_p50.rootBoxShift t_b0_p50_25 = true := by
  prawitz_kernel_rfl

private def roots_b0_p50 : List SlimCountTreeJ :=
  [t_b0_p50_1, t_b0_p50_2, t_b0_p50_3, t_b0_p50_4, t_b0_p50_5, t_b0_p50_6, t_b0_p50_19, t_b0_p50_20, t_b0_p50_21, t_b0_p50_22, t_b0_p50_23, t_b0_p50_24, t_b0_p50_25]

private theorem roots_b0_p50_ok :
    checkJointCountForestFast spec_b0_p50 roots_b0_p50 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p50_eq rc0_b0_p50_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p50_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p50_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p50_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p50_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p50_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p50_6
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p50_19
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p50_20
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p50_21
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p50_22
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p50_23
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p50_24
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p50_25
    (by decide))))))))))))))

theorem b0_p50_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p50 P H) :
    Real.sqrt (spec_b0_p50.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p50.n H - gaussianCDF (H / Real.sqrt (spec_b0_p50.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p50_ok

end BerryEsseen.Data.Finite12To14.N12

end
