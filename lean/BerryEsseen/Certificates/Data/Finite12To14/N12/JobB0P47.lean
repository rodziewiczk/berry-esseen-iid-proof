module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p47 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨47, 100⟩, pU := ⟨48, 100⟩,
    lamMax := ⟨165159, 1000000⟩, d0 := ⟨60649, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨1070911, 1000000⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨19, 10⟩,
    outer0 := ⟨195581, 500000⟩, outer1 := ⟨17699, 40000⟩,
    hMinus := ⟨675441, 500000⟩, hPlus := ⟨1294209, 1000000⟩,
    dCap := ⟨334559, 500000⟩,
    bCharge := ⟨967, 15625⟩, gCharge := ⟨500617, 50000⟩, hCharge := ⟨3676649, 1000000⟩,
    gapA := ⟨808903, 1000000⟩, gapB := ⟨226669, 250000⟩,
    quads := [
    { a := ⟨false, 447381, 1000000⟩, fPlus := ⟨false, 4141, 15625⟩, fMinus := ⟨false, 76567, 250000⟩, qBudget := ⟨471873, 1000000⟩ },
    { a := ⟨false, 491353, 1000000⟩, fPlus := ⟨false, 4141, 15625⟩, fMinus := ⟨false, 76567, 250000⟩, qBudget := ⟨277811, 500000⟩ },
    { a := ⟨false, 447487, 1000000⟩, fPlus := ⟨false, 265019, 1000000⟩, fMinus := ⟨false, 306337, 1000000⟩, qBudget := ⟨472113, 1000000⟩ },
    { a := ⟨false, 122871, 250000⟩, fPlus := ⟨false, 265019, 1000000⟩, fMinus := ⟨false, 306337, 1000000⟩, qBudget := ⟨555879, 1000000⟩ },
    { a := ⟨false, 68499, 200000⟩, fPlus := ⟨false, 264829, 1000000⟩, fMinus := ⟨false, 61787, 200000⟩, qBudget := ⟨96239, 200000⟩ },
    { a := ⟨false, 23751, 62500⟩, fPlus := ⟨false, 264829, 1000000⟩, fMinus := ⟨false, 61787, 200000⟩, qBudget := ⟨282791, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 2319, 200000⟩, ⟨false, 42837, 500000⟩)),
    useAlloc := false }

private def sqN_b0_p47 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_b0_p47_eq :
    sqN_b0_p47 = sqrtCheckedF (DInterval.ofNat spec_b0_p47.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p47 : ProbSlabCache :=
  { n := 12, pL := ⟨47, 100⟩, pU := ⟨48, 100⟩,
    massTbl := [(⟨false, 450650506434347⟩, ⟨false, 566382955047176⟩), (⟨false, 4991820994349688⟩, ⟨false, 6027169559369952⟩), (⟨false, 25343091202083072⟩, ⟨false, 29396666624474226⟩), (⟨false, 77978742160255640⟩, ⟨false, 86895807003162740⟩), (⟨false, 161955849102069330⟩, ⟨false, 173381728124235015⟩), (⟨false, 239196330981517536⟩, ⟨false, 246005772734764152⟩), (⟨false, 254515406382820968⟩, ⟨false, 257596048749327288⟩), (⟨false, 193459149865109304⟩, ⟨false, 203812258351116096⟩), (⟨false, 107223821269577100⟩, ⟨false, 117583995202567245⟩), (⟨false, 42260122429099520⟩, ⟨false, 48239587775412220⟩), (⟨false, 11242787287741548⟩, ⟨false, 13358655076267974⟩), (⟨false, 1812730711917156⟩, ⟨false, 2242012040772252⟩), (⟨false, 133959659528469⟩, ⟨false, 172462464674789⟩)],
    cumHiTbl := [⟨false, 566382955047176⟩, ⟨false, 6593552514417128⟩, ⟨false, 35990219138891354⟩, ⟨false, 122886026142054094⟩, ⟨false, 296267754266289109⟩, ⟨false, 542273527001053261⟩, ⟨false, 796788933383875153⟩, ⟨false, 990248083248985249⟩, ⟨false, 1097471904518562844⟩, ⟨false, 1139732026947662584⟩, ⟨false, 1150974814235404198⟩, ⟨false, 1152787544947321378⟩, ⟨false, 1152921504606849849⟩],
    cdfMidTbl := [⟨⟨false, 505488617542762⟩, ⟨false, 505488617542764⟩⟩, ⟨⟨false, 5993650750864174⟩, ⟨false, 5993650750864200⟩⟩, ⟨⟨false, 33303790890487438⟩, ⟨false, 33303790890487530⟩⟩, ⟨⟨false, 115667705597287758⟩, ⟨false, 115667705597288070⟩⟩, ⟨⟨false, 283337103393274218⟩, ⟨false, 283337103393275025⟩⟩, ⟨⟨false, 526058517345558738⟩, ⟨false, 526058517345561129⟩⟩, ⟨⟨false, 782264454295192794⟩, ⟨false, 782264454295196109⟩⟩, ⟨⟨false, 980954772745928994⟩, ⟨false, 980954772745933101⟩⟩, ⟨⟨false, 1093309417107952794⟩, ⟨false, 1093309417107957396⟩⟩, ⟨⟨false, 1138489062459877614⟩, ⟨false, 1138489062459882436⟩⟩, ⟨⟨false, 1150752109055400084⟩, ⟨false, 1150752109055404972⟩⟩, ⟨⟨false, 1152769406763754416⟩, ⟨false, 1152769406763759328⟩⟩, ⟨⟨false, 1152921504606844624⟩, ⟨false, 1152921504606849537⟩⟩] }

private theorem rc0_b0_p47_eq :
    rc0_b0_p47 = buildProbSlabCache spec_b0_p47.n
      spec_b0_p47.rootBoxShift.pL spec_b0_p47.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p47_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_1 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 0
      spec_b0_p47.rootBoxShift t_b0_p47_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_2 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 1
      spec_b0_p47.rootBoxShift t_b0_p47_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_3 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 2
      spec_b0_p47.rootBoxShift t_b0_p47_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_4 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 3
      spec_b0_p47.rootBoxShift t_b0_p47_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_5 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 4
      spec_b0_p47.rootBoxShift t_b0_p47_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_6 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)))

private theorem ok_b0_p47_6 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨165159, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ } t_b0_p47_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_7 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.ownSingle 3)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_b0_p47_7 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨165159, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ } t_b0_p47_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_8 : SlimCountTreeJ := .split 3 t_b0_p47_6 t_b0_p47_7

private theorem ok_b0_p47_8 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 5
      spec_b0_p47.rootBoxShift t_b0_p47_8 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨165159, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨165159, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_6 ok_b0_p47_7

private def t_b0_p47_9 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_b0_p47_9 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨165159, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ } t_b0_p47_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_10 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p47_10 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨165159, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ } t_b0_p47_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_11 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩))))

private theorem ok_b0_p47_11 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨165159, 4000000⟩, lamU := ⟨330318, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ } t_b0_p47_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_12 : SlimCountTreeJ := .split 1 t_b0_p47_10 t_b0_p47_11

private theorem ok_b0_p47_12 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨165159, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ } t_b0_p47_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨165159, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨165159, 4000000⟩, lamU := ⟨330318, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_10 ok_b0_p47_11

private def t_b0_p47_13 : SlimCountTreeJ := .split 3 t_b0_p47_9 t_b0_p47_12

private theorem ok_b0_p47_13 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨165159, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ } t_b0_p47_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨165159, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨165159, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_9 ok_b0_p47_12

private def t_b0_p47_14 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩))) .leafJointInward)) (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.ownSingle 7)⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩))) .leafJointInward)))

private theorem ok_b0_p47_14 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨165159, 2000000⟩, lamU := ⟨330318, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ } t_b0_p47_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_15 : SlimCountTreeJ := .split 1 t_b0_p47_13 t_b0_p47_14

private theorem ok_b0_p47_15 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨165159, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ } t_b0_p47_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨165159, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨165159, 2000000⟩, lamU := ⟨330318, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_13 ok_b0_p47_14

private def t_b0_p47_16 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p47_16 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨165159, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ } t_b0_p47_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_17 : SlimCountTreeJ := .split 3 t_b0_p47_15 t_b0_p47_16

private theorem ok_b0_p47_17 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      spec_b0_p47.rootBoxShift t_b0_p47_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨165159, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨165159, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨60649, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_15 ok_b0_p47_16

private def t_b0_p47_18 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_18 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 7
      spec_b0_p47.rootBoxShift t_b0_p47_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_19 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_19 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 8
      spec_b0_p47.rootBoxShift t_b0_p47_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_20 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_20 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 9
      spec_b0_p47.rootBoxShift t_b0_p47_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_21 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_21 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 10
      spec_b0_p47.rootBoxShift t_b0_p47_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_22 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_22 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 11
      spec_b0_p47.rootBoxShift t_b0_p47_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_23 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_23 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 12
      spec_b0_p47.rootBoxShift t_b0_p47_23 = true := by
  prawitz_kernel_rfl

private def roots_b0_p47 : List SlimCountTreeJ :=
  [t_b0_p47_1, t_b0_p47_2, t_b0_p47_3, t_b0_p47_4, t_b0_p47_5, t_b0_p47_8, t_b0_p47_17, t_b0_p47_18, t_b0_p47_19, t_b0_p47_20, t_b0_p47_21, t_b0_p47_22, t_b0_p47_23]

private theorem roots_b0_p47_ok :
    checkJointCountForestFast spec_b0_p47 roots_b0_p47 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p47_eq rc0_b0_p47_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p47_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p47_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p47_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p47_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p47_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p47_8
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p47_17
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p47_18
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p47_19
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p47_20
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p47_21
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p47_22
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p47_23
    (by decide))))))))))))))

theorem b0_p47_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p47 P H) :
    Real.sqrt (spec_b0_p47.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p47.n H - gaussianCDF (H / Real.sqrt (spec_b0_p47.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p47_ok

end BerryEsseen.Data.Finite12To14.N12

end
