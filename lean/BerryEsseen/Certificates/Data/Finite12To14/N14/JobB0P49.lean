module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p49 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨49, 100⟩, pU := ⟨50, 100⟩,
    lamMax := ⟨20571, 250000⟩, d0 := ⟨24721, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨255723, 250000⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨17, 10⟩,
    outer0 := ⟨182187, 500000⟩, outer1 := ⟨177187, 500000⟩,
    hMinus := ⟨1400197, 1000000⟩, hPlus := ⟨1400197, 1000000⟩,
    dCap := ⟨397617, 1000000⟩,
    bCharge := ⟨30709, 250000⟩, gCharge := ⟨5557639, 500000⟩, hCharge := ⟨166971, 50000⟩,
    gapA := ⟨925979, 1000000⟩, gapB := ⟨945681, 1000000⟩,
    quads := [
    { a := ⟨false, 371957, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 10213, 1000000⟩, ⟨false, 30009, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p49 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_b0_p49_eq :
    sqN_b0_p49 = sqrtCheckedF (DInterval.ofNat spec_b0_p49.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p49 : ProbSlabCache :=
  { n := 14, pL := ⟨49, 100⟩, pU := ⟨50, 100⟩,
    massTbl := [(⟨false, 70368744177664⟩, ⟨false, 92850063525833⟩), (⟨false, 985162418487296⟩, ⟨false, 1248924383896490⟩), (⟨false, 6403555720167424⟩, ⟨false, 7799655221000643⟩), (⟨false, 25614222880669696⟩, ⟨false, 29975145555218136⟩), (⟨false, 70439112921841664⟩, ⟨false, 79199036540502879⟩), (⟨false, 140878225843683328⟩, ⟨false, 152186383940574984⟩), (⟨false, 211317338765524992⟩, ⟨false, 219327435679062711⟩), (⟨false, 240830125451517888⟩, ⟨false, 241505530017742848⟩), (⟨false, 202462580955564930⟩, ⟨false, 211317338765524992⟩), (⟨false, 129681914598988752⟩, ⟨false, 140878225843683328⟩), (⟨false, 62298174660298577⟩, ⟨false, 70439112921841664⟩), (⟨false, 21765494177216608⟩, ⟨false, 25614222880669696⟩), (⟨false, 5227986346488269⟩, ⟨false, 6403555720167424⟩), (⟨false, 772764196011836⟩, ⟨false, 985162418487296⟩), (⟨false, 53032836981205⟩, ⟨false, 70368744177664⟩)],
    cumHiTbl := [⟨false, 92850063525833⟩, ⟨false, 1341774447422323⟩, ⟨false, 9141429668422966⟩, ⟨false, 39116575223641102⟩, ⟨false, 118315611764143981⟩, ⟨false, 270501995704718965⟩, ⟨false, 489829431383781676⟩, ⟨false, 730659556835302996⟩, ⟨false, 933122137790870929⟩, ⟨false, 1062804052389861683⟩, ⟨false, 1125102227050161261⟩, ⟨false, 1146867721227378233⟩, ⟨false, 1152095707573866593⟩, ⟨false, 1152868471769878457⟩, ⟨false, 1152921504606859663⟩],
    cdfMidTbl := [⟨⟨false, 80887056850139⟩, ⟨false, 80887056850140⟩⟩, ⟨⟨false, 1190881718179763⟩, ⟨false, 1190881718179792⟩⟩, ⟨⟨false, 8262976416849218⟩, ⟨false, 8262976416849429⟩⟩, ⟨⟨false, 35991189294800986⟩, ⟨false, 35991189294801561⟩⟩, ⟨⟨false, 110733822522744667⟩, ⟨false, 110733822522746243⟩⟩, ⟨⟨false, 257258984692376913⟩, ⟨false, 257258984692380491⟩⟩, ⟨⟨false, 472694495407134246⟩, ⟨false, 472694495407140827⟩⟩, ⟨⟨false, 714031022261573262⟩, ⟨false, 714031022261583275⟩⟩, ⟨⟨false, 921018909774106389⟩, ⟨false, 921018909774119405⟩⟩, ⟨⟨false, 1056278321415958887⟩, ⟨false, 1056278321415973905⟩⟩, ⟨⟨false, 1122568825141420903⟩, ⟨false, 1122568825141436922⟩⟩, ⟨⟨false, 1146197123499011375⟩, ⟨false, 1146197123499027758⟩⟩, ⟨⟨false, 1151987226314361501⟩, ⟨false, 1151987226314377975⟩⟩, ⟨⟨false, 1152860372054985511⟩, ⟨false, 1152860372055002013⟩⟩, ⟨⟨false, 1152921504606839667⟩, ⟨false, 1152921504606856171⟩⟩] }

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
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_b0_p49_7 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 6
      spec_b0_p49.rootBoxShift t_b0_p49_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_8 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩))))) .leafJointInward))

private theorem ok_b0_p49_8 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 7
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20571, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨24721, 1000000⟩ } t_b0_p49_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_9 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩))))) .leafJointInward))

private theorem ok_b0_p49_9 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 7
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20571, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨24721, 1000000⟩ } t_b0_p49_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_10 : SlimCountTreeJ := .split 2 t_b0_p49_8 t_b0_p49_9

private theorem ok_b0_p49_10 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 7
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20571, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨24721, 1000000⟩ } t_b0_p49_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20571, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨24721, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20571, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨24721, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_8 ok_b0_p49_9

private def t_b0_p49_11 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))) (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p49_11 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 7
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20571, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨24721, 1000000⟩ } t_b0_p49_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_12 : SlimCountTreeJ := .split 3 t_b0_p49_10 t_b0_p49_11

private theorem ok_b0_p49_12 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 7
      spec_b0_p49.rootBoxShift t_b0_p49_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20571, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨24721, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨20571, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨24721, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_10 ok_b0_p49_11

private def t_b0_p49_13 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p49_13 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 8
      spec_b0_p49.rootBoxShift t_b0_p49_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_14 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_14 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 9
      spec_b0_p49.rootBoxShift t_b0_p49_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_15 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_15 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 10
      spec_b0_p49.rootBoxShift t_b0_p49_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_16 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_16 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 11
      spec_b0_p49.rootBoxShift t_b0_p49_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_17 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_17 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 12
      spec_b0_p49.rootBoxShift t_b0_p49_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_18 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_18 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 13
      spec_b0_p49.rootBoxShift t_b0_p49_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_19 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p49_19 :
    checkJointSubtreeFast sqN_b0_p49 rc0_b0_p49 spec_b0_p49 14
      spec_b0_p49.rootBoxShift t_b0_p49_19 = true := by
  prawitz_kernel_rfl

private def roots_b0_p49 : List SlimCountTreeJ :=
  [t_b0_p49_1, t_b0_p49_2, t_b0_p49_3, t_b0_p49_4, t_b0_p49_5, t_b0_p49_6, t_b0_p49_7, t_b0_p49_12, t_b0_p49_13, t_b0_p49_14, t_b0_p49_15, t_b0_p49_16, t_b0_p49_17, t_b0_p49_18, t_b0_p49_19]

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
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p49_7
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p49_12
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p49_13
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p49_14
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p49_15
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p49_16
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p49_17
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p49_18
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_b0_p49_19
    (by decide))))))))))))))))

theorem b0_p49_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p49 P H) :
    Real.sqrt (spec_b0_p49.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p49.n H - gaussianCDF (H / Real.sqrt (spec_b0_p49.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p49_ok

end BerryEsseen.Data.Finite12To14.N14

end
