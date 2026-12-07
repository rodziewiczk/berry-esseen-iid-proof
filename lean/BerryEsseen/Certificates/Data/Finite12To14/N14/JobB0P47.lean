module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p47 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨47, 100⟩, pU := ⟨48, 100⟩,
    lamMax := ⟨25461, 200000⟩, d0 := ⟨9993, 250000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨261101, 250000⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨9, 5⟩,
    outer0 := ⟨42031, 125000⟩, outer1 := ⟨387029, 1000000⟩,
    hMinus := ⟨1153597, 1000000⟩, hPlus := ⟨136179, 125000⟩,
    dCap := ⟨24441, 50000⟩,
    bCharge := ⟨31437, 500000⟩, gCharge := ⟨2664069, 250000⟩, hCharge := ⟨209117, 62500⟩,
    gapA := ⟨106781, 125000⟩, gapB := ⟨952537, 1000000⟩,
    quads := [
    { a := ⟨false, 403123, 1000000⟩, fPlus := ⟨false, 24463, 125000⟩, fMinus := ⟨false, 249607, 1000000⟩, qBudget := ⟨519293, 1000000⟩ },
    { a := ⟨false, 10687, 25000⟩, fPlus := ⟨false, 24463, 125000⟩, fMinus := ⟨false, 249607, 1000000⟩, qBudget := ⟨570913, 1000000⟩ },
    { a := ⟨false, 403209, 1000000⟩, fPlus := ⟨false, 19569, 100000⟩, fMinus := ⟨false, 124833, 500000⟩, qBudget := ⟨519533, 1000000⟩ },
    { a := ⟨false, 21379, 50000⟩, fPlus := ⟨false, 19569, 100000⟩, fMinus := ⟨false, 124833, 500000⟩, qBudget := ⟨142791, 250000⟩ },
    { a := ⟨false, 69821, 250000⟩, fPlus := ⟨false, 195161, 1000000⟩, fMinus := ⟨false, 251901, 1000000⟩, qBudget := ⟨105723, 200000⟩ },
    { a := ⟨false, 298867, 1000000⟩, fPlus := ⟨false, 195161, 1000000⟩, fMinus := ⟨false, 251901, 1000000⟩, qBudget := ⟨290313, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 4461, 200000⟩, ⟨false, 37997, 500000⟩)),
    useAlloc := false }

private def sqN_b0_p47 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_b0_p47_eq :
    sqN_b0_p47 = sqrtCheckedF (DInterval.ofNat spec_b0_p47.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p47 : ProbSlabCache :=
  { n := 14, pL := ⟨47, 100⟩, pU := ⟨48, 100⟩,
    massTbl := [(⟨false, 121855896939847⟩, ⟨false, 159096972072752⟩), (⟨false, 1574753129684168⟩, ⟨false, 1975203917431528⟩), (⟨false, 9448518778105043⟩, ⟨false, 11385373524062902⟩), (⟨false, 34886838565311096⟩, ⟨false, 40385853255166328⟩), (⟨false, 88558897896559090⟩, ⟨false, 98488142136420036⟩), (⟨false, 163493349962876934⟩, ⟨false, 174677082279687988⟩), (⟨false, 226375407640906524⟩, ⟨false, 232353477372038022⟩), (⟨false, 235484925854136816⟩, ⟨false, 238813616851949568⟩), (⟨false, 182722973127384690⟩, ⟨false, 192887921303498421⟩), (⟨false, 108024902352038672⟩, ⟨false, 118700259263690104⟩), (⟨false, 47897834061752675⟩, ⟨false, 54784735044780741⟩), (⟨false, 15445613728318228⟩, ⟨false, 18389281693352752⟩), (⟨false, 3424263420900686⟩, ⟨false, 4243680390773733⟩), (⟨false, 467170916639574⟩, ⟨false, 602652836559592⟩), (⟨false, 29591688789838⟩, ⟨false, 39735351861072⟩)],
    cumHiTbl := [⟨false, 159096972072752⟩, ⟨false, 2134300889504280⟩, ⟨false, 13519674413567182⟩, ⟨false, 53905527668733510⟩, ⟨false, 152393669805153546⟩, ⟨false, 327070752084841534⟩, ⟨false, 559424229456879556⟩, ⟨false, 794909155311019804⟩, ⟨false, 977632128438407497⟩, ⟨false, 1085657030790448171⟩, ⟨false, 1133554864852202848⟩, ⟨false, 1149000478580521440⟩, ⟨false, 1152424742001422308⟩, ⟨false, 1152891912918061910⟩, ⟨false, 1152921504606851750⟩],
    cdfMidTbl := [⟨⟨false, 139325300210223⟩, ⟨false, 139325300210225⟩⟩, ⟨⟨false, 1904112436206387⟩, ⟨false, 1904112436206417⟩⟩, ⟨⟨false, 12282741545517122⟩, ⟨false, 12282741545517334⟩⟩, ⟨⟨false, 49843494512546414⟩, ⟨false, 49843494512546990⟩⟩, ⟨⟨false, 143298225109083724⟩, ⟨false, 143298225109085301⟩⟩, ⟨⟨false, 312406785236152286⟩, ⟨false, 312406785236155865⟩⟩, ⟨⟨false, 541911259694316191⟩, ⟨false, 541911259694322773⟩⟩, ⟨⟨false, 779222008793914079⟩, ⟨false, 779222008793924093⟩⟩, ⟨⟨false, 967093018497761549⟩, ⟨false, 967093018497774566⟩⟩, ⟨⟨false, 1080412040223891769⟩, ⟨false, 1080412040223906788⟩⟩, ⟨⟨false, 1131675407195236297⟩, ⟨false, 1131675407195252317⟩⟩, ⟨⟨false, 1148541276848146029⟩, ⟨false, 1148541276848162777⟩⟩, ⟨⟨false, 1152356175936304187⟩, ⟨false, 1152356175936321026⟩⟩, ⟨⟨false, 1152887187530992867⟩, ⟨false, 1152887187531009734⟩⟩, ⟨⟨false, 1152921504606840095⟩, ⟨false, 1152921504606856963⟩⟩] }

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
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_6 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 5
      spec_b0_p47.rootBoxShift t_b0_p47_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_7 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 2 (.slim (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward))))

private theorem ok_b0_p47_7 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      spec_b0_p47.rootBoxShift t_b0_p47_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_8 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.ownSingle 10)⟩, [], [], 0, true⟩)) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩))))

private theorem ok_b0_p47_8 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 7
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨25461, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨9993, 250000⟩ } t_b0_p47_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_9 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward)

private theorem ok_b0_p47_9 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 7
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨25461, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨9993, 250000⟩ } t_b0_p47_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_10 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 24404357], [0, 0, 0, 22158190], [0, 0, 0, 19912024], [0, 0, 0, 17665857], [0, 0, 0, 15419691]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) .leafJointInward)

private theorem ok_b0_p47_10 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 7
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨25461, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨9993, 250000⟩ } t_b0_p47_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_11 : SlimCountTreeJ := .split 3 t_b0_p47_9 t_b0_p47_10

private theorem ok_b0_p47_11 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 7
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨25461, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨9993, 250000⟩ } t_b0_p47_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨25461, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨9993, 250000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨25461, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨9993, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_9 ok_b0_p47_10

private def t_b0_p47_12 : SlimCountTreeJ := .split 2 t_b0_p47_8 t_b0_p47_11

private theorem ok_b0_p47_12 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 7
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨25461, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨9993, 250000⟩ } t_b0_p47_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨25461, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨9993, 250000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨25461, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨9993, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_8 ok_b0_p47_11

private def t_b0_p47_13 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))))

private theorem ok_b0_p47_13 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 7
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨25461, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨9993, 250000⟩ } t_b0_p47_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_14 : SlimCountTreeJ := .split 3 t_b0_p47_12 t_b0_p47_13

private theorem ok_b0_p47_14 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 7
      spec_b0_p47.rootBoxShift t_b0_p47_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨25461, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨9993, 250000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨25461, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨9993, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_12 ok_b0_p47_13

private def t_b0_p47_15 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_15 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 8
      spec_b0_p47.rootBoxShift t_b0_p47_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_16 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_16 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 9
      spec_b0_p47.rootBoxShift t_b0_p47_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_17 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_17 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 10
      spec_b0_p47.rootBoxShift t_b0_p47_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_18 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_18 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 11
      spec_b0_p47.rootBoxShift t_b0_p47_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_19 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_19 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 12
      spec_b0_p47.rootBoxShift t_b0_p47_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_20 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_20 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 13
      spec_b0_p47.rootBoxShift t_b0_p47_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_21 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_21 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 14
      spec_b0_p47.rootBoxShift t_b0_p47_21 = true := by
  prawitz_kernel_rfl

private def roots_b0_p47 : List SlimCountTreeJ :=
  [t_b0_p47_1, t_b0_p47_2, t_b0_p47_3, t_b0_p47_4, t_b0_p47_5, t_b0_p47_6, t_b0_p47_7, t_b0_p47_14, t_b0_p47_15, t_b0_p47_16, t_b0_p47_17, t_b0_p47_18, t_b0_p47_19, t_b0_p47_20, t_b0_p47_21]

private theorem roots_b0_p47_ok :
    checkJointCountForestFast spec_b0_p47 roots_b0_p47 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p47_eq rc0_b0_p47_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p47_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p47_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p47_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p47_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p47_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p47_6
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p47_7
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p47_14
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p47_15
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p47_16
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p47_17
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p47_18
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p47_19
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p47_20
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_b0_p47_21
    (by decide))))))))))))))))

theorem b0_p47_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p47 P H) :
    Real.sqrt (spec_b0_p47.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p47.n H - gaussianCDF (H / Real.sqrt (spec_b0_p47.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p47_ok

end BerryEsseen.Data.Finite12To14.N14

end
