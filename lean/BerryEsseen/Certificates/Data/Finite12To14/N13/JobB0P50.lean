module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p50 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨50, 100⟩, pU := ⟨51, 100⟩,
    lamMax := ⟨20611, 250000⟩, d0 := ⟨13059, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨512291, 500000⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨17, 10⟩,
    outer0 := ⟨177333, 500000⟩, outer1 := ⟨182333, 500000⟩,
    hMinus := ⟨705831, 500000⟩, hPlus := ⟨705831, 500000⟩,
    dCap := ⟨224391, 500000⟩,
    bCharge := ⟨79817, 500000⟩, gCharge := ⟨345967, 31250⟩, hCharge := ⟨219201, 62500⟩,
    gapA := ⟨942581, 1000000⟩, gapB := ⟨184577, 200000⟩,
    quads := [
    { a := ⟨false, 38977, 100000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 3067, 100000⟩, ⟨false, 10887, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p50 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_b0_p50_eq :
    sqN_b0_p50 = sqrtCheckedF (DInterval.ofNat spec_b0_p50.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p50 : ProbSlabCache :=
  { n := 13, pL := ⟨50, 100⟩, pU := ⟨51, 100⟩,
    massTbl := [(⟨false, 108230279553480⟩, ⟨false, 140737488355328⟩), (⟨false, 1464421945795042⟩, ⟨false, 1829587348619264⟩), (⟨false, 9145165620679218⟩, ⟨false, 10977524091715584⟩), (⟨false, 34900938185041214⟩, ⟨false, 40250921669623808⟩), (⟨false, 90813665685566395⟩, ⟨false, 100627304174059520⟩), (⟨false, 170136622651734882⟩, ⟨false, 181129147513307136⟩), (⟨false, 236107966128938904⟩, ⟨false, 241505530017742848⟩), (⟨false, 241505530017742848⟩, ⟨false, 245745025970937636⟩), (⟨false, 181129147513307136⟩, ⟨false, 191831576395680936⟩), (⟨false, 100627304174059520⟩, ⟨false, 110923020364849550⟩), (⟨false, 40250921669623808⟩, ⟨false, 46180196233529072⟩), (⟨false, 10977524091715584⟩, ⟨false, 13108664236975788⟩), (⟨false, 1829587348619264⟩, ⟨false, 2273951959475404⟩), (⟨false, 140737488355328⟩, ⟨false, 182058948089867⟩)],
    cumHiTbl := [⟨false, 140737488355328⟩, ⟨false, 1970324836974592⟩, ⟨false, 12947848928690176⟩, ⟨false, 53198770598313984⟩, ⟨false, 153826074772373504⟩, ⟨false, 334955222285680640⟩, ⟨false, 576460752303423488⟩, ⟨false, 817966282321166336⟩, ⟨false, 999095429834473472⟩, ⟨false, 1099722734008532992⟩, ⟨false, 1139973655678156800⟩, ⟨false, 1150951179769872384⟩, ⟨false, 1152780767118491648⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 123500104755872⟩, ⟨false, 123500104755874⟩⟩, ⟨⟨false, 1761435837528198⟩, ⟨false, 1761435837528213⟩⟩, ⟨⟨false, 11787587898740628⟩, ⟨false, 11787587898740721⟩⟩, ⟨⟨false, 49292823386979718⟩, ⟨false, 49292823386980097⟩⟩, ⟨⟨false, 144950115920114908⟩, ⟨false, 144950115920116002⟩⟩, ⟨⟨false, 320611689480962854⟩, ⟨false, 320611689480965235⟩⟩, ⟨⟨false, 559558745772487006⟩, ⟨false, 559558745772491103⟩⟩, ⟨⟨false, 803333015322424990⟩, ⟨false, 803333015322430803⟩⟩, ⟨⟨false, 989857267023514435⟩, ⟨false, 989857267023521535⟩⟩, ⟨⟨false, 1095575277246915010⟩, ⟨false, 1095575277246922825⟩⟩, ⟨⟨false, 1138716768287575594⟩, ⟨false, 1138716768287583695⟩⟩, ⟨⟨false, 1150720323645996298⟩, ⟨false, 1150720323646004477⟩⟩, ⟨⟨false, 1152761332217040897⟩, ⟨false, 1152761332217049089⟩⟩, ⟨⟨false, 1152921504606843153⟩, ⟨false, 1152921504606851347⟩⟩] }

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
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_6 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 5
      spec_b0_p50.rootBoxShift t_b0_p50_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_7 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))) .leafJointInward))

private theorem ok_b0_p50_7 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20611, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨13059, 500000⟩ } t_b0_p50_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_8 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))) .leafJointInward))

private theorem ok_b0_p50_8 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20611, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨13059, 500000⟩ } t_b0_p50_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_9 : SlimCountTreeJ := .split 2 t_b0_p50_7 t_b0_p50_8

private theorem ok_b0_p50_9 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20611, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨13059, 500000⟩ } t_b0_p50_9 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20611, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨13059, 500000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20611, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨13059, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_7 ok_b0_p50_8

private def t_b0_p50_10 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p50_10 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20611, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨13059, 500000⟩ } t_b0_p50_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_11 : SlimCountTreeJ := .split 3 t_b0_p50_9 t_b0_p50_10

private theorem ok_b0_p50_11 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      spec_b0_p50.rootBoxShift t_b0_p50_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20611, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨13059, 500000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20611, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨13059, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_9 ok_b0_p50_10

private def t_b0_p50_12 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) .leafJointInward)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 2, true⟩))) .leafJointInward)))

private theorem ok_b0_p50_12 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20611, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨13059, 500000⟩ } t_b0_p50_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_13 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))))

private theorem ok_b0_p50_13 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20611, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨13059, 500000⟩ } t_b0_p50_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_14 : SlimCountTreeJ := .split 3 t_b0_p50_12 t_b0_p50_13

private theorem ok_b0_p50_14 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      spec_b0_p50.rootBoxShift t_b0_p50_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20611, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨13059, 500000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20611, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨13059, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_12 ok_b0_p50_13

private def t_b0_p50_15 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_15 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 8
      spec_b0_p50.rootBoxShift t_b0_p50_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_16 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_16 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 9
      spec_b0_p50.rootBoxShift t_b0_p50_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_17 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_17 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 10
      spec_b0_p50.rootBoxShift t_b0_p50_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_18 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_18 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 11
      spec_b0_p50.rootBoxShift t_b0_p50_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_19 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_19 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 12
      spec_b0_p50.rootBoxShift t_b0_p50_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_20 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_20 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 13
      spec_b0_p50.rootBoxShift t_b0_p50_20 = true := by
  prawitz_kernel_rfl

private def roots_b0_p50 : List SlimCountTreeJ :=
  [t_b0_p50_1, t_b0_p50_2, t_b0_p50_3, t_b0_p50_4, t_b0_p50_5, t_b0_p50_6, t_b0_p50_11, t_b0_p50_14, t_b0_p50_15, t_b0_p50_16, t_b0_p50_17, t_b0_p50_18, t_b0_p50_19, t_b0_p50_20]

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
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p50_11
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p50_14
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p50_15
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p50_16
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p50_17
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p50_18
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p50_19
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p50_20
    (by decide)))))))))))))))

theorem b0_p50_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p50 P H) :
    Real.sqrt (spec_b0_p50.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p50.n H - gaussianCDF (H / Real.sqrt (spec_b0_p50.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p50_ok

end BerryEsseen.Data.Finite12To14.N13

end
