module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p48 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨48, 100⟩, pU := ⟨49, 100⟩,
    lamMax := ⟨94873, 1000000⟩, d0 := ⟨29117, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨1028131, 1000000⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨17, 10⟩,
    outer0 := ⟨187537, 500000⟩, outer1 := ⟨172537, 500000⟩,
    hMinus := ⟨506313, 500000⟩, hPlus := ⟨979651, 1000000⟩,
    dCap := ⟨41023, 100000⟩,
    bCharge := ⟨9047, 100000⟩, gCharge := ⟨10981933, 1000000⟩, hCharge := ⟨3370421, 1000000⟩,
    gapA := ⟨448477, 500000⟩, gapB := ⟨119503, 125000⟩,
    quads := [
    { a := ⟨false, 349939, 1000000⟩, fPlus := ⟨false, 21217, 125000⟩, fMinus := ⟨false, 3111, 15625⟩, qBudget := ⟨16809, 31250⟩ },
    { a := ⟨false, 22771, 62500⟩, fPlus := ⟨false, 21217, 125000⟩, fMinus := ⟨false, 3111, 15625⟩, qBudget := ⟨142951, 250000⟩ },
    { a := ⟨false, 87499, 250000⟩, fPlus := ⟨false, 42433, 250000⟩, fMinus := ⟨false, 24893, 125000⟩, qBudget := ⟨33633, 62500⟩ },
    { a := ⟨false, 182201, 500000⟩, fPlus := ⟨false, 42433, 250000⟩, fMinus := ⟨false, 24893, 125000⟩, qBudget := ⟨11441, 20000⟩ },
    { a := ⟨false, 56309, 250000⟩, fPlus := ⟨false, 42397, 250000⟩, fMinus := ⟨false, 200653, 1000000⟩, qBudget := ⟨273597, 500000⟩ },
    { a := ⟨false, 59117, 250000⟩, fPlus := ⟨false, 42397, 250000⟩, fMinus := ⟨false, 200653, 1000000⟩, qBudget := ⟨116273, 200000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 941, 125000⟩, ⟨false, 51739, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p48 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_b0_p48_eq :
    sqN_b0_p48 = sqrtCheckedF (DInterval.ofNat spec_b0_p48.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p48 : ProbSlabCache :=
  { n := 14, pL := ⟨48, 100⟩, pU := ⟨49, 100⟩,
    massTbl := [(⟨false, 92850063525831⟩, ⟨false, 121855896939848⟩), (⟨false, 1248924383896462⟩, ⟨false, 1574753129684196⟩), (⟨false, 7799655221000552⟩, ⟨false, 9448518778105134⟩), (⟨false, 29975145555217772⟩, ⟨false, 34886838565311460⟩), (⟨false, 79199036540501878⟩, ⟨false, 88558897896560091⟩), (⟨false, 152186383940570980⟩, ⟨false, 163493349962878936⟩), (⟨false, 219327435679059708⟩, ⟨false, 226375407640909527⟩), (⟨false, 238813616851946136⟩, ⟨false, 240830125451521320⟩), (⟨false, 192887921303495418⟩, ⟨false, 202462580955567933⟩), (⟨false, 118700259263688102⟩, ⟨false, 129681914598990754⟩), (⟨false, 54784735044779740⟩, ⟨false, 62298174660299578⟩), (⟨false, 18389281693352388⟩, ⟨false, 21765494177216972⟩), (⟨false, 4243680390773642⟩, ⟨false, 5227986346488360⟩), (⟨false, 602652836559564⟩, ⟨false, 772764196011864⟩), (⟨false, 39735351861070⟩, ⟨false, 53032836981206⟩)],
    cumHiTbl := [⟨false, 121855896939848⟩, ⟨false, 1696609026624044⟩, ⟨false, 11145127804729178⟩, ⟨false, 46031966370040638⟩, ⟨false, 134590864266600729⟩, ⟨false, 298084214229479665⟩, ⟨false, 524459621870389192⟩, ⟨false, 763273238722338760⟩, ⟨false, 956161160025837181⟩, ⟨false, 1074861419289527285⟩, ⟨false, 1129646154334308026⟩, ⟨false, 1148035436027660778⟩, ⟨false, 1152279116418434511⟩, ⟨false, 1152881769254994103⟩, ⟨false, 1152921504606855175⟩],
    cdfMidTbl := [⟨⟨false, 106439039394092⟩, ⟨false, 106439039394093⟩⟩, ⟨⟨false, 1509780937424934⟩, ⟨false, 1509780937424963⟩⟩, ⟨⟨false, 10100140808380706⟩, ⟨false, 10100140808380826⟩⟩, ⟨⟨false, 42459943040719014⟩, ⟨false, 42459943040719498⟩⟩, ⟨⟨false, 126265547365730583⟩, ⟨false, 126265547365733069⟩⟩, ⟨⟨false, 284112996288568257⟩, ⟨false, 284112996288572745⟩⟩, ⟨⟨false, 507091674135877641⟩, ⟨false, 507091674135885132⟩⟩, ⟨⟨false, 747079821167101089⟩, ⟨false, 747079821167112012⟩⟩, ⟨⟨false, 944837044266860412⟩, ⟨false, 944837044266874338⟩⟩, ⟨⟨false, 1068995300840818018⟩, ⟨false, 1068995300840833946⟩⟩, ⟨⟨false, 1127458169227584862⟩, ⟨false, 1127458169227601791⟩⟩, ⟨⟨false, 1147478992646883746⟩, ⟨false, 1147478992646901039⟩⟩, ⟨⟨false, 1152192633112106981⟩, ⟨false, 1152192633112124365⟩⟩, ⟨⟨false, 1152875565337837603⟩, ⟨false, 1152875565337855015⟩⟩, ⟨⟨false, 1152921504606836126⟩, ⟨false, 1152921504606853540⟩⟩] }

private theorem rc0_b0_p48_eq :
    rc0_b0_p48 = buildProbSlabCache spec_b0_p48.n
      spec_b0_p48.rootBoxShift.pL spec_b0_p48.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p48_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_1 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 0
      spec_b0_p48.rootBoxShift t_b0_p48_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_2 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 1
      spec_b0_p48.rootBoxShift t_b0_p48_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_3 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 2
      spec_b0_p48.rootBoxShift t_b0_p48_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_4 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 3
      spec_b0_p48.rootBoxShift t_b0_p48_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_5 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 4
      spec_b0_p48.rootBoxShift t_b0_p48_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_6 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 5
      spec_b0_p48.rootBoxShift t_b0_p48_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_7 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) .leafJointInward))))

private theorem ok_b0_p48_7 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      spec_b0_p48.rootBoxShift t_b0_p48_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_8 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))))) .leafJointInward))

private theorem ok_b0_p48_8 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 7
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94873, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨29117, 1000000⟩ } t_b0_p48_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_9 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))))) .leafJointInward))

private theorem ok_b0_p48_9 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 7
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94873, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨29117, 1000000⟩ } t_b0_p48_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_10 : SlimCountTreeJ := .split 2 t_b0_p48_8 t_b0_p48_9

private theorem ok_b0_p48_10 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 7
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94873, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨29117, 1000000⟩ } t_b0_p48_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94873, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨29117, 1000000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94873, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨29117, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_8 ok_b0_p48_9

private def t_b0_p48_11 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))))

private theorem ok_b0_p48_11 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 7
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94873, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨29117, 1000000⟩ } t_b0_p48_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_12 : SlimCountTreeJ := .split 3 t_b0_p48_10 t_b0_p48_11

private theorem ok_b0_p48_12 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 7
      spec_b0_p48.rootBoxShift t_b0_p48_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94873, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨29117, 1000000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨94873, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨29117, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_10 ok_b0_p48_11

private def t_b0_p48_13 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_13 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 8
      spec_b0_p48.rootBoxShift t_b0_p48_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_14 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_14 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 9
      spec_b0_p48.rootBoxShift t_b0_p48_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_15 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_15 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 10
      spec_b0_p48.rootBoxShift t_b0_p48_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_16 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_16 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 11
      spec_b0_p48.rootBoxShift t_b0_p48_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_17 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_17 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 12
      spec_b0_p48.rootBoxShift t_b0_p48_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_18 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_18 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 13
      spec_b0_p48.rootBoxShift t_b0_p48_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_19 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_19 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 14
      spec_b0_p48.rootBoxShift t_b0_p48_19 = true := by
  prawitz_kernel_rfl

private def roots_b0_p48 : List SlimCountTreeJ :=
  [t_b0_p48_1, t_b0_p48_2, t_b0_p48_3, t_b0_p48_4, t_b0_p48_5, t_b0_p48_6, t_b0_p48_7, t_b0_p48_12, t_b0_p48_13, t_b0_p48_14, t_b0_p48_15, t_b0_p48_16, t_b0_p48_17, t_b0_p48_18, t_b0_p48_19]

private theorem roots_b0_p48_ok :
    checkJointCountForestFast spec_b0_p48 roots_b0_p48 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p48_eq rc0_b0_p48_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p48_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p48_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p48_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p48_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p48_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p48_6
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p48_7
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p48_12
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p48_13
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p48_14
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p48_15
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p48_16
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p48_17
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p48_18
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_b0_p48_19
    (by decide))))))))))))))))

theorem b0_p48_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p48 P H) :
    Real.sqrt (spec_b0_p48.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p48.n H - gaussianCDF (H / Real.sqrt (spec_b0_p48.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p48_ok

end BerryEsseen.Data.Finite12To14.N14

end
