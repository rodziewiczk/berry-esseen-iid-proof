module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p49 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨49, 100⟩, pU := ⟨50, 100⟩,
    lamMax := ⟨94997, 1000000⟩, d0 := ⟨1537, 50000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨1028307, 1000000⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨17, 10⟩,
    outer0 := ⟨73089, 200000⟩, outer1 := ⟨71089, 200000⟩,
    hMinus := ⟨178419, 125000⟩, hPlus := ⟨178419, 125000⟩,
    dCap := ⟨22921, 50000⟩,
    bCharge := ⟨15297, 125000⟩, gCharge := ⟨2732969, 250000⟩, hCharge := ⟨1768719, 500000⟩,
    gapA := ⟨912857, 1000000⟩, gapB := ⟨186507, 200000⟩,
    quads := [
    { a := ⟨false, 398143, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 793, 62500⟩, ⟨false, 16217, 500000⟩)),
    useAlloc := false }

private def sqN_b0_p49 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_b0_p49_eq :
    sqN_b0_p49 = sqrtCheckedF (DInterval.ofNat spec_b0_p49.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p49 : ProbSlabCache :=
  { n := 13, pL := ⟨49, 100⟩, pU := ⟨50, 100⟩,
    massTbl := [(⟨false, 140737488355328⟩, ⟨false, 182058948089867⟩), (⟨false, 1829587348619264⟩, ⟨false, 2273951959475404⟩), (⟨false, 10977524091715584⟩, ⟨false, 13108664236975788⟩), (⟨false, 40250921669623808⟩, ⟨false, 46180196233529072⟩), (⟨false, 100627304174059520⟩, ⟨false, 110923020364849550⟩), (⟨false, 181129147513307136⟩, ⟨false, 191831576395680936⟩), (⟨false, 241505530017742848⟩, ⟨false, 245745025970937636⟩), (⟨false, 236107966128938904⟩, ⟨false, 241505530017742848⟩), (⟨false, 170136622651734882⟩, ⟨false, 181129147513307136⟩), (⟨false, 90813665685566395⟩, ⟨false, 100627304174059520⟩), (⟨false, 34900938185041214⟩, ⟨false, 40250921669623808⟩), (⟨false, 9145165620679218⟩, ⟨false, 10977524091715584⟩), (⟨false, 1464421945795042⟩, ⟨false, 1829587348619264⟩), (⟨false, 108230279553480⟩, ⟨false, 140737488355328⟩)],
    cumHiTbl := [⟨false, 182058948089867⟩, ⟨false, 2456010907565271⟩, ⟨false, 15564675144541059⟩, ⟨false, 61744871378070131⟩, ⟨false, 172667891742919681⟩, ⟨false, 364499468138600617⟩, ⟨false, 610244494109538253⟩, ⟨false, 846352460238478873⟩, ⟨false, 1016489082890215042⟩, ⟨false, 1107302748575782152⟩, ⟨false, 1142203686760823652⟩, ⟨false, 1151348852381503026⟩, ⟨false, 1152813274327298094⟩, ⟨false, 1152921504606851575⟩],
    cdfMidTbl := [⟨⟨false, 160172389802256⟩, ⟨false, 160172389802258⟩⟩, ⟨⟨false, 2201180960846855⟩, ⟨false, 2201180960846870⟩⟩, ⟨⟨false, 14204736319267559⟩, ⟨false, 14204736319267652⟩⟩, ⟨⟨false, 57346227359928143⟩, ⟨false, 57346227359928522⟩⟩, ⟨⟨false, 163064237583328718⟩, ⟨false, 163064237583329812⟩⟩, ⟨⟨false, 349588489284418163⟩, ⟨false, 349588489284420544⟩⟩, ⟨⟨false, 593362758834356147⟩, ⟨false, 593362758834360244⟩⟩, ⟨⟨false, 832309815125880299⟩, ⟨false, 832309815125886112⟩⟩, ⟨⟨false, 1007971388686728245⟩, ⟨false, 1007971388686735345⟩⟩, ⟨⟨false, 1103628681219863435⟩, ⟨false, 1103628681219871250⟩⟩, ⟨⟨false, 1141133916708102525⟩, ⟨false, 1141133916708110626⟩⟩, ⟨⟨false, 1151160068769314955⟩, ⟨false, 1151160068769323134⟩⟩, ⟨⟨false, 1152798004502087281⟩, ⟨false, 1152798004502095473⟩⟩, ⟨⟨false, 1152921504606843153⟩, ⟨false, 1152921504606851347⟩⟩] }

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
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_6 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 5
      spec_b0_p49.rootBoxShift t_b0_p49_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_7 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)

private theorem ok_b0_p49_7 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_8 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩))))

private theorem ok_b0_p49_8 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨94997, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_9 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p49_9 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨94997, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_10 : SlimCountTreeJ := .split 3 t_b0_p49_8 t_b0_p49_9

private theorem ok_b0_p49_10 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨94997, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨94997, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨94997, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_8 ok_b0_p49_9

private def t_b0_p49_11 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p49_11 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨94997, 2000000⟩, lamU := ⟨189994, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_12 : SlimCountTreeJ := .split 1 t_b0_p49_10 t_b0_p49_11

private theorem ok_b0_p49_12 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨94997, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨94997, 2000000⟩, lamU := ⟨189994, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_10 ok_b0_p49_11

private def t_b0_p49_13 : SlimCountTreeJ := .split 3 t_b0_p49_7 t_b0_p49_12

private theorem ok_b0_p49_13 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_7 ok_b0_p49_12

private def t_b0_p49_14 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)

private theorem ok_b0_p49_14 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_15 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))

private theorem ok_b0_p49_15 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨94997, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_16 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 5, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p49_16 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨94997, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_17 : SlimCountTreeJ := .split 3 t_b0_p49_15 t_b0_p49_16

private theorem ok_b0_p49_17 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨94997, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨94997, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨94997, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_15 ok_b0_p49_16

private def t_b0_p49_18 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p49_18 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨94997, 2000000⟩, lamU := ⟨189994, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_19 : SlimCountTreeJ := .split 1 t_b0_p49_17 t_b0_p49_18

private theorem ok_b0_p49_19 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨94997, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨94997, 2000000⟩, lamU := ⟨189994, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_17 ok_b0_p49_18

private def t_b0_p49_20 : SlimCountTreeJ := .split 3 t_b0_p49_14 t_b0_p49_19

private theorem ok_b0_p49_20 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_14 ok_b0_p49_19

private def t_b0_p49_21 : SlimCountTreeJ := .split 2 t_b0_p49_13 t_b0_p49_20

private theorem ok_b0_p49_21 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_13 ok_b0_p49_20

private def t_b0_p49_22 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_b0_p49_22 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_23 : SlimCountTreeJ := .split 3 t_b0_p49_21 t_b0_p49_22

private theorem ok_b0_p49_23 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      spec_b0_p49.rootBoxShift t_b0_p49_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_21 ok_b0_p49_22

private def t_b0_p49_24 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 1, true⟩))) .leafJointInward)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩))) .leafJointInward)))

private theorem ok_b0_p49_24 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 7
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_25 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))

private theorem ok_b0_p49_25 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 7
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ } t_b0_p49_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_26 : SlimCountTreeJ := .split 3 t_b0_p49_24 t_b0_p49_25

private theorem ok_b0_p49_26 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 7
      spec_b0_p49.rootBoxShift t_b0_p49_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94997, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1537, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_24 ok_b0_p49_25

private def t_b0_p49_27 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_27 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 8
      spec_b0_p49.rootBoxShift t_b0_p49_27 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_28 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_28 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 9
      spec_b0_p49.rootBoxShift t_b0_p49_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_29 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_29 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 10
      spec_b0_p49.rootBoxShift t_b0_p49_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_30 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_30 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 11
      spec_b0_p49.rootBoxShift t_b0_p49_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_31 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_31 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 12
      spec_b0_p49.rootBoxShift t_b0_p49_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_32 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_32 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 13
      spec_b0_p49.rootBoxShift t_b0_p49_32 = true := by
  prawitz_kernel_rfl

private def roots_b0_p49 : List SlimCountTreeJ :=
  [t_b0_p49_1, t_b0_p49_2, t_b0_p49_3, t_b0_p49_4, t_b0_p49_5, t_b0_p49_6, t_b0_p49_23, t_b0_p49_26, t_b0_p49_27, t_b0_p49_28, t_b0_p49_29, t_b0_p49_30, t_b0_p49_31, t_b0_p49_32]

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
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p49_23
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p49_26
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p49_27
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p49_28
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p49_29
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p49_30
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p49_31
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p49_32
    (by decide)))))))))))))))

theorem b0_p49_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p49 P H) :
    Real.sqrt (spec_b0_p49.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p49.n H - gaussianCDF (H / Real.sqrt (spec_b0_p49.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p49_ok

end BerryEsseen.Data.Finite12To14.N13

end
