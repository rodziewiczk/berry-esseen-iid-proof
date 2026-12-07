module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p35 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨35, 100⟩, pU := ⟨36, 100⟩,
    lamMax := ⟨514387, 1000000⟩, d0 := ⟨81573, 500000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨12, 5⟩,
    outer0 := ⟨91477, 200000⟩, outer1 := ⟨285539, 500000⟩,
    hMinus := ⟨980157, 500000⟩, hPlus := ⟨177069, 100000⟩,
    dCap := ⟨641999, 500000⟩,
    bCharge := ⟨19141, 250000⟩, gCharge := ⟨7400937, 1000000⟩, hCharge := ⟨93893, 40000⟩,
    gapA := ⟨84063, 200000⟩, gapB := ⟨94293, 100000⟩,
    quads := [
    { a := ⟨false, 1024033, 1000000⟩, fPlus := ⟨false, 2963, 6250⟩, fMinus := ⟨false, 917237, 1000000⟩, qBudget := ⟨430297, 1000000⟩ },
    { a := ⟨false, 1076867, 1000000⟩, fPlus := ⟨false, 2963, 6250⟩, fMinus := ⟨false, 917237, 1000000⟩, qBudget := ⟨490309, 1000000⟩ },
    { a := ⟨false, 1024449, 1000000⟩, fPlus := ⟨false, 473987, 1000000⟩, fMinus := ⟨false, 917607, 1000000⟩, qBudget := ⟨430561, 1000000⟩ },
    { a := ⟨false, 538657, 500000⟩, fPlus := ⟨false, 473987, 1000000⟩, fMinus := ⟨false, 917607, 1000000⟩, qBudget := ⟨98117, 200000⟩ },
    { a := ⟨false, 119479, 125000⟩, fPlus := ⟨false, 471889, 1000000⟩, fMinus := ⟨false, 37041, 40000⟩, qBudget := ⟨436567, 1000000⟩ },
    { a := ⟨false, 251463, 250000⟩, fPlus := ⟨false, 471889, 1000000⟩, fMinus := ⟨false, 37041, 40000⟩, qBudget := ⟨15527, 31250⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 79083, 500000⟩, ⟨false, 307221, 1000000⟩)),
    useAlloc := false }

private def sqN_bn_p35 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_bn_p35_eq :
    sqN_bn_p35 = sqrtCheckedF (DInterval.ofNat spec_bn_p35.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p35 : ProbSlabCache :=
  { n := 13, pL := ⟨35, 100⟩, pU := ⟨36, 100⟩,
    massTbl := [(⟨false, 3484491437270409⟩, ⟨false, 4262588178714594⟩), (⟨false, 25480343635039865⟩, ⟨false, 29838117251002164⟩), (⟨false, 85996159768259520⟩, ⟨false, 96400071118622388⟩), (⟨false, 177367079522035260⟩, ⟨false, 190328345541895418⟩), (⟨false, 249422455577861995⟩, ⟨false, 256211234383321360⟩), (⟨false, 248327811786910284⟩, ⟨false, 252540236272585833⟩), (⟨false, 178286634103421844⟩, ⟨false, 189405177204440340⟩), (⟨false, 96000495286458048⟩, ⟨false, 106540412177497584⟩), (⟨false, 38769430788760815⟩, ⟨false, 44946736387382115⟩), (⟨false, 11597692970996990⟩, ⟨false, 14045855121057045⟩), (⟨false, 2497964639907022⟩, ⟨false, 3160317402237996⟩), (⟨false, 366833968098156⟩, ⟨false, 484821419661540⟩), (⟨false, 32920997137002⟩, ⟨false, 45452008093271⟩), (⟨false, 1363591597391⟩, ⟨false, 1966673427113⟩)],
    cumHiTbl := [⟨false, 4262588178714594⟩, ⟨false, 34100705429716758⟩, ⟨false, 130500776548339146⟩, ⟨false, 320829122090234564⟩, ⟨false, 577040356473555924⟩, ⟨false, 825368168260467495⟩, ⟨false, 1003654802363891055⟩, ⟨false, 1099655297650350819⟩, ⟨false, 1138424728439114208⟩, ⟨false, 1150022421410111913⟩, ⟨false, 1152520386050019221⟩, ⟨false, 1152887220018117533⟩, ⟨false, 1152920141015254561⟩, ⟨false, 1152921504606851953⟩],
    cdfMidTbl := [⟨⟨false, 3855458476382254⟩, ⟨false, 3855458476382255⟩⟩, ⟨⟨false, 31441413311272329⟩, ⟨false, 31441413311272356⟩⟩, ⟨⟨false, 122539217649746535⟩, ⟨false, 122539217649746640⟩⟩, ⟨⟨false, 306382590229457951⟩, ⟨false, 306382590229458342⟩⟩, ⟨⟨false, 559345370329448626⟩, ⟨false, 559345370329449732⟩⟩, ⟨⟨false, 809955008288973184⟩, ⟨false, 809955008288975577⟩⟩, ⟨⟨false, 993864923484076996⟩, ⟨false, 993864923484081105⟩⟩, ⟨⟨false, 1095086659754249800⟩, ⟨false, 1095086659754255625⟩⟩, ⟨⟨false, 1136870050889030524⟩, ⟨false, 1136870050889037636⟩⟩, ⟨⟨false, 1149646195465126139⟩, ⟨false, 1149646195465133966⟩⟩, ⟨⟨false, 1152458928069475807⟩, ⟨false, 1152458928069483920⟩⟩, ⟨⟨false, 1152881135289156157⟩, ⟨false, 1152881135289164348⟩⟩, ⟨⟨false, 1152919864891995045⟩, ⟨false, 1152919864892003262⟩⟩, ⟨⟨false, 1152921504606843919⟩, ⟨false, 1152921504606852137⟩⟩] }

private theorem rc0_bn_p35_eq :
    rc0_bn_p35 = buildProbSlabCache spec_bn_p35.n
      spec_bn_p35.rootBoxShift.pL spec_bn_p35.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p35_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_1 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 0
      spec_bn_p35.rootBoxShift t_bn_p35_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_2 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 1
      spec_bn_p35.rootBoxShift t_bn_p35_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_3 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 2
      spec_bn_p35.rootBoxShift t_bn_p35_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_4 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 3
      spec_bn_p35.rootBoxShift t_bn_p35_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_5 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p35_5 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p35_6 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_7 : SlimCountTreeJ :=
  (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p35_7 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_8 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))) .leafJointInward))

private theorem ok_bn_p35_8 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_9 : SlimCountTreeJ := .split 1 t_bn_p35_7 t_bn_p35_8

private theorem ok_bn_p35_9 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_9 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_7 ok_bn_p35_8

private def t_bn_p35_10 : SlimCountTreeJ := .split 3 t_bn_p35_6 t_bn_p35_9

private theorem ok_bn_p35_10 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_6 ok_bn_p35_9

private def t_bn_p35_11 : SlimCountTreeJ := .split 1 t_bn_p35_5 t_bn_p35_10

private theorem ok_bn_p35_11 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_5 ok_bn_p35_10

private def t_bn_p35_12 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward)))) (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))))))

private theorem ok_bn_p35_12 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_12 = true := by
  prawitz_kernel_rfl

private def pc_bn_p35_13 : ProbSlabCache :=
  { n := 13, pL := ⟨70, 200⟩, pU := ⟨71, 200⟩,
    massTbl := [(⟨false, 3855458476382254⟩, ⟨false, 4262588178714594⟩), (⟨false, 27585954834890075⟩, ⟨false, 29838117251002164⟩), (⟨false, 91097804338474206⟩, ⟨false, 96400071118622388⟩), (⟨false, 183843372579711416⟩, ⟨false, 190328345541895418⟩), (⟨false, 252962780099990675⟩, ⟨false, 256211234383321360⟩), (⟨false, 248327811786910284⟩, ⟨false, 250609637959525845⟩), (⟨false, 178286634103421844⟩, ⟨false, 183909915195105528⟩), (⟨false, 96000495286458048⟩, ⟨false, 101221736270174520⟩), (⟨false, 38769430788760815⟩, ⟨false, 41783391134782011⟩), (⟨false, 11597692970996990⟩, ⟨false, 12776144576096330⟩), (⟨false, 2497964639907022⟩, ⟨false, 2812732604349954⟩), (⟨false, 366833968098156⟩, ⟨false, 422207219680428⟩), (⟨false, 32920997137002⟩, ⟨false, 38729602838914⟩), (⟨false, 1363591597391⟩, ⟨false, 1639714848875⟩)],
    cumHiTbl := [⟨false, 4262588178714594⟩, ⟨false, 34100705429716758⟩, ⟨false, 130500776548339146⟩, ⟨false, 320829122090234564⟩, ⟨false, 577040356473555924⟩, ⟨false, 825368168260467495⟩, ⟨false, 1003654802363891055⟩, ⟨false, 1099655297650350819⟩, ⟨false, 1138424728439114208⟩, ⟨false, 1150022421410111913⟩, ⟨false, 1152520386050019221⟩, ⟨false, 1152887220018117533⟩, ⟨false, 1152920141015254561⟩, ⟨false, 1152921504606851953⟩],
    cdfMidTbl := [⟨⟨false, 4054308441457524⟩, ⟨false, 4054308441457527⟩⟩, ⟨⟨false, 32747541542583559⟩, ⟨false, 32747541542583575⟩⟩, ⟨⟨false, 126471384027342721⟩, ⟨false, 126471384027342815⟩⟩, ⟨⟨false, 313557200879159175⟩, ⟨false, 313557200879159555⟩⟩, ⟨⟨false, 568181719953542490⟩, ⟨false, 568181719953543585⟩⟩, ⟨⟨false, 817694086521412896⟩, ⟨false, 817694086521415278⟩⟩, ⟨⟨false, 998807310130522116⟩, ⟨false, 998807310130527930⟩⟩, ⟨⟨false, 1097405628774864204⟩, ⟨false, 1097405628774871734⟩⟩, ⟨⟨false, 1137663436483895259⟩, ⟨false, 1137663436483904076⟩⟩, ⟨⟨false, 1149839221312237394⟩, ⟨false, 1149839221312247641⟩⟩, ⟨⟨false, 1152490627738177666⟩, ⟨false, 1152490627738188199⟩⟩, ⟨⟨false, 1152884290398118918⟩, ⟨false, 1152884290398129529⟩⟩, ⟨⟨false, 1152920008824793121⟩, ⟨false, 1152920008824803745⟩⟩, ⟨⟨false, 1152921504606842738⟩, ⟨false, 1152921504606853364⟩⟩] }

private theorem pc_bn_p35_13_eq :
    pc_bn_p35_13 = buildProbSlabCache spec_bn_p35.n ⟨70, 200⟩ ⟨71, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p35_14 : ProbSlabCache :=
  { n := 13, pL := ⟨71, 200⟩, pU := ⟨72, 200⟩,
    massTbl := [(⟨false, 3484491437270409⟩, ⟨false, 3855458476382255⟩), (⟨false, 25480343635039865⟩, ⟨false, 27585954834890101⟩), (⟨false, 85996159768259520⟩, ⟨false, 91097804338474284⟩), (⟨false, 177367079522035260⟩, ⟨false, 183843372579711702⟩), (⟨false, 249422455577861995⟩, ⟨false, 252962780099991390⟩), (⟨false, 250609637959524558⟩, ⟨false, 252540236272585833⟩), (⟨false, 183909915195103812⟩, ⟨false, 189405177204440340⟩), (⟨false, 101221736270172804⟩, ⟨false, 106540412177497584⟩), (⟨false, 41783391134780724⟩, ⟨false, 44946736387382115⟩), (⟨false, 12776144576095615⟩, ⟨false, 14045855121057045⟩), (⟨false, 2812732604349668⟩, ⟨false, 3160317402237996⟩), (⟨false, 422207219680350⟩, ⟨false, 484821419661540⟩), (⟨false, 38729602838888⟩, ⟨false, 45452008093271⟩), (⟨false, 1639714848874⟩, ⟨false, 1966673427113⟩)],
    cumHiTbl := [⟨false, 3855458476382255⟩, ⟨false, 31441413311272356⟩, ⟨false, 122539217649746640⟩, ⟨false, 306382590229458342⟩, ⟨false, 559345370329449732⟩, ⟨false, 809955008288975577⟩, ⟨false, 993864923484081105⟩, ⟨false, 1095086659754255625⟩, ⟨false, 1136870050889037636⟩, ⟨false, 1149646195465133966⟩, ⟨false, 1152458928069483920⟩, ⟨false, 1152881135289164348⟩, ⟨false, 1152919864892003262⟩, ⟨false, 1152921504606852137⟩],
    cdfMidTbl := [⟨⟨false, 3665645443469114⟩, ⟨false, 3665645443469116⟩⟩, ⟨⟨false, 30180956258290449⟩, ⟨false, 30180956258290464⟩⟩, ⟨⟨false, 118702888861857405⟩, ⟨false, 118702888861857498⟩⟩, ⟨⟨false, 299306001683401675⟩, ⟨false, 299306001683402340⟩⟩, ⟨⟨false, 550534067184187620⟩, ⟨false, 550534067184189715⟩⟩, ⟨⟨false, 802153149129332820⟩, ⟨false, 802153149129336202⟩⟩, ⟨⟨false, 988827746888895876⟩, ⟨false, 988827746888900974⟩⟩, ⟨⟨false, 1092697270155889932⟩, ⟨false, 1092697270155896746⟩⟩, ⟨⟨false, 1136043598445325246⟩, ⟨false, 1136043598445333347⟩⟩, ⟨⟨false, 1149442917393421041⟩, ⟨false, 1149442917393429857⟩⟩, ⟨⟨false, 1152425178264358961⟩, ⟨false, 1152425178264368063⟩⟩, ⟨⟨false, 1152877739252555759⟩, ⟨false, 1152877739252564939⟩⟩, ⟨⟨false, 1152919708267673880⟩, ⟨false, 1152919708267683073⟩⟩, ⟨⟨false, 1152921504606842359⟩, ⟨false, 1152921504606851554⟩⟩] }

private theorem pc_bn_p35_14_eq :
    pc_bn_p35_14 = buildProbSlabCache spec_bn_p35.n ⟨71, 200⟩ ⟨72, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p35_15 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p35_15 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨514387, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_16 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17704988], [0, 0, 0, 16769763], [0, 0, 0, 15834537], [0, 0, 0, 14899311], [0, 0, 0, 13964086]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13841416], [0, 0, 0, 12906191], [0, 0, 0, 11970965], [0, 0, 0, 11035739], [0, 0, 0, 10100514]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 133331123007752042⟩), (false, ⟨false, 127775659549095706⟩), (false, ⟨false, 124997927819767538⟩), (false, ⟨false, 123609061955103454⟩), (false, ⟨false, 122914629022771412⟩), (false, ⟨false, 122827824906229906⟩), (true, ⟨false, 141070898842941492⟩), (true, ⟨false, 129314990606029701⟩), (true, ⟨false, 123437036487573805⟩), (true, ⟨false, 123069664355170311⟩), (true, ⟨false, 122885978288968564⟩), (true, ⟨false, 122794135255867691⟩)], [(false, ⟨false, 122797837644289908⟩)], .fast⟩, [], [8], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13781815], [0, 0, 0, 12859259], [0, 0, 0, 11936703], [0, 0, 0, 11014147], [0, 0, 0, 10091591]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))))

private theorem ok_bn_p35_16 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨514387, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_17 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9652994], [0, 0, 0, 9014223], [0, 0, 0, 8375451], [0, 0, 0, 7736679], [0, 0, 0, 7097908]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9609440], [0, 0, 0, 8979322], [0, 0, 0, 8349203], [0, 0, 0, 7719085], [0, 0, 0, 7088967]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p35_17 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨514387, 32000000⟩, lamU := ⟨1028774, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_17 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_18 : SlimCountTreeJ := .split 1 t_bn_p35_16 t_bn_p35_17

private theorem ok_bn_p35_18 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨514387, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨514387, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨514387, 32000000⟩, lamU := ⟨1028774, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_16 ok_bn_p35_17

private def t_bn_p35_19 : SlimCountTreeJ := .split 3 t_bn_p35_15 t_bn_p35_18

private theorem ok_bn_p35_19 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨514387, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨514387, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨514387, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_15 ok_bn_p35_18

private def t_bn_p35_20 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)))))

private theorem ok_bn_p35_20 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨514387, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_21 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)))) (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9561904], [0, 0, 0, 8940499], [0, 0, 0, 8319094], [0, 0, 0, 7697688], [0, 0, 0, 7076283]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 136635700812191605⟩), (false, ⟨false, 130942546611683621⟩), (false, ⟨false, 128095969511429629⟩), (false, ⟨false, 126672680961302633⟩), (false, ⟨false, 126494769892536758⟩), (false, ⟨false, 126405814358153821⟩), (false, ⟨false, 126361336590962352⟩), (true, ⟨false, 136662433254099571⟩), (true, ⟨false, 130968165201845422⟩), (true, ⟨false, 128121031175718347⟩), (true, ⟨false, 126697464162654810⟩), (true, ⟨false, 126341572409388925⟩)], [(false, ⟨false, 126330486655271199⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 12911163], [0, 0, 0, 11685883], [0, 0, 0, 10460603], [0, 0, 0, 9235323], [0, 0, 0, 8010043]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩))))

private theorem ok_bn_p35_21 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨514387, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_22 : SlimCountTreeJ := .split 3 t_bn_p35_20 t_bn_p35_21

private theorem ok_bn_p35_22 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨514387, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨514387, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨514387, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_20 ok_bn_p35_21

private def t_bn_p35_23 : SlimCountTreeJ := .split 0 t_bn_p35_19 t_bn_p35_22

private theorem ok_bn_p35_23 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨514387, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_23 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨514387, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨514387, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_13_eq pc_bn_p35_14_eq ok_bn_p35_19 ok_bn_p35_22

private def t_bn_p35_24 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21813526], [0, 0, 0, 20878300], [0, 0, 0, 19943074], [0, 0, 0, 19007849], [0, 0, 0, 18072623]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 14982547], [0, 0, 0, 14343775], [0, 0, 0, 13705004], [0, 0, 0, 13066232], [0, 0, 0, 12427460]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21645635], [0, 0, 0, 20723079], [0, 0, 0, 19800523], [0, 0, 0, 18877967], [0, 0, 0, 17955411]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 14866693], [0, 0, 0, 14236575], [0, 0, 0, 13606457], [0, 0, 0, 12976339], [0, 0, 0, 12346221]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_24 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨514387, 16000000⟩, lamU := ⟨1028774, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_24 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_25 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 130512875751400131⟩), (false, ⟨false, 125074839261758458⟩), (false, ⟨false, 124395084700553249⟩), (false, ⟨false, 124055207419950644⟩), (true, ⟨false, 132253967665257650⟩), (true, ⟨false, 126743385679205247⟩), (true, ⟨false, 125365740182692146⟩), (true, ⟨false, 124676917434435596⟩), (true, ⟨false, 124332506060307321⟩), (true, ⟨false, 124160300373243183⟩), (true, ⟨false, 124074197529711114⟩)], [(true, ⟨false, 124043905977579836⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 13302512], [0, 0, 0, 12024968], [0, 0, 0, 10747425], [0, 0, 0, 9469882], [0, 0, 0, 8192338]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 132253967665257650⟩), (false, ⟨false, 126743385679205247⟩), (false, ⟨false, 125365740182692146⟩), (false, ⟨false, 125279637339160077⟩), (true, ⟨false, 132253967665257650⟩), (true, ⟨false, 126743385679205247⟩), (true, ⟨false, 125365740182692146⟩), (true, ⟨false, 125279637339160077⟩)], [(false, ⟨false, 125249051490200321⟩), (true, ⟨false, 125249051490200321⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 13188341], [0, 0, 0, 11928105], [0, 0, 0, 10667869], [0, 0, 0, 9407633], [0, 0, 0, 8147396]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_25 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨514387, 16000000⟩, lamU := ⟨1028774, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_25 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_26 : SlimCountTreeJ := .split 3 t_bn_p35_24 t_bn_p35_25

private theorem ok_bn_p35_26 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨514387, 16000000⟩, lamU := ⟨1028774, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨514387, 16000000⟩, lamU := ⟨1028774, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨514387, 16000000⟩, lamU := ⟨1028774, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_24 ok_bn_p35_25

private def t_bn_p35_27 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21471209], [0, 0, 0, 20561409], [0, 0, 0, 19651610], [0, 0, 0, 18741810], [0, 0, 0, 17832010]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 14746371], [0, 0, 0, 14124966], [0, 0, 0, 13503560], [0, 0, 0, 12882155], [0, 0, 0, 12260750]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p35_27 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨514387, 16000000⟩, lamU := ⟨1028774, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_27 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_28 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 132253967665257650⟩), (false, ⟨false, 126743385679205247⟩), (false, ⟨false, 126571179992141109⟩), (false, ⟨false, 126485077148609040⟩), (false, ⟨false, 126442025726843005⟩), (true, ⟨false, 132253967665257650⟩), (true, ⟨false, 126743385679205247⟩), (true, ⟨false, 126571179992141109⟩), (true, ⟨false, 126485077148609040⟩), (true, ⟨false, 126442025726843005⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 13070650], [0, 0, 0, 11827839], [0, 0, 0, 10585028], [0, 0, 0, 9342217], [0, 0, 0, 8099406]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8558379], [0, 0, 0, 7693250], [0, 0, 0, 6828120], [0, 0, 0, 5962990], [0, 0, 0, 5097861]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 149153085755818349⟩), (false, ⟨false, 138499293916117038⟩), (false, ⟨false, 133172397996266383⟩), (false, ⟨false, 130508950036341055⟩), (false, ⟨false, 129177226056378391⟩), (false, ⟨false, 128844295061387725⟩), (false, ⟨false, 128802678687013891⟩), (true, ⟨false, 149153085755818349⟩), (true, ⟨false, 138499293916117038⟩), (true, ⟨false, 133172397996266383⟩), (true, ⟨false, 130508950036341055⟩), (true, ⟨false, 129177226056378391⟩), (true, ⟨false, 128844295061387725⟩), (true, ⟨false, 128802678687013891⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 9171493], [0, 0, 0, 8306363], [0, 0, 0, 7441234], [0, 0, 0, 6576104], [0, 0, 0, 5710975]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p35_28 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨514387, 16000000⟩, lamU := ⟨1028774, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_29 : SlimCountTreeJ := .split 3 t_bn_p35_27 t_bn_p35_28

private theorem ok_bn_p35_29 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨514387, 16000000⟩, lamU := ⟨1028774, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨514387, 16000000⟩, lamU := ⟨1028774, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨514387, 16000000⟩, lamU := ⟨1028774, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_27 ok_bn_p35_28

private def t_bn_p35_30 : SlimCountTreeJ := .split 0 t_bn_p35_26 t_bn_p35_29

private theorem ok_bn_p35_30 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 16000000⟩, lamU := ⟨1028774, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_30 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨514387, 16000000⟩, lamU := ⟨1028774, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨514387, 16000000⟩, lamU := ⟨1028774, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_13_eq pc_bn_p35_14_eq ok_bn_p35_26 ok_bn_p35_29

private def t_bn_p35_31 : SlimCountTreeJ := .split 1 t_bn_p35_23 t_bn_p35_30

private theorem ok_bn_p35_31 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨514387, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 16000000⟩, lamU := ⟨1028774, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_23 ok_bn_p35_30

private def t_bn_p35_32 : SlimCountTreeJ := .split 3 t_bn_p35_12 t_bn_p35_31

private theorem ok_bn_p35_32 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_12 ok_bn_p35_31

private def t_bn_p35_33 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 122240886643422181⟩), (false, ⟨false, 113124918004700431⟩), (false, ⟨false, 110845925845019993⟩), (false, ⟨false, 109706429765179774⟩), (false, ⟨false, 109136681725259665⟩), (false, ⟨false, 109065463220269651⟩), (true, ⟨false, 109391623664660994⟩), (true, ⟨false, 91159686387217495⟩), (true, ⟨false, 88880694227537057⟩), (true, ⟨false, 88310946187616947⟩), (true, ⟨false, 88026072167656892⟩), (true, ⟨false, 87883635157676865⟩), (true, ⟨false, 87848025905181858⟩)], [], .fast⟩, [], [6], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 122263112061042382⟩), (false, ⟨false, 113152699776725682⟩), (false, ⟨false, 110875096705646507⟩), (false, ⟨false, 110305695937876713⟩), (false, ⟨false, 110234520841905488⟩), (false, ⟨false, 110198933293919876⟩), (true, ⟨false, 109324947411800392⟩), (true, ⟨false, 91104122843166993⟩), (true, ⟨false, 89965321307627405⟩), (true, ⟨false, 89395920539857611⟩), (true, ⟨false, 89111220155972714⟩), (true, ⟨false, 88968869964030266⟩), (true, ⟨false, 88897694868059042⟩), (true, ⟨false, 88862107320073430⟩)], [(false, ⟨false, 110175187989074983⟩)], .fast⟩, [], [6], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_33 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_34 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 33839550], [0, 0, 0, 31969099], [0, 0, 0, 30098648], [0, 0, 0, 28228197], [0, 0, 0, 26357745]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23324328], [0, 0, 0, 22046785], [0, 0, 0, 20769241], [0, 0, 0, 19491698], [0, 0, 0, 18214155]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23096732], [0, 0, 0, 21836496], [0, 0, 0, 20576259], [0, 0, 0, 19316023], [0, 0, 0, 18055787]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_34 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_35 : SlimCountTreeJ := .split 3 t_bn_p35_33 t_bn_p35_34

private theorem ok_bn_p35_35 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_33 ok_bn_p35_34

private def t_bn_p35_36 : SlimCountTreeJ :=
  (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22863895], [0, 0, 0, 21621084], [0, 0, 0, 20378273], [0, 0, 0, 19135462], [0, 0, 0, 17892651]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22626057], [0, 0, 0, 21400777], [0, 0, 0, 20175497], [0, 0, 0, 18950217], [0, 0, 0, 17724937]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))))

private theorem ok_bn_p35_36 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_36 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_37 : SlimCountTreeJ := .split 0 t_bn_p35_35 t_bn_p35_36

private theorem ok_bn_p35_37 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_37 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_13_eq pc_bn_p35_14_eq ok_bn_p35_35 ok_bn_p35_36

private def t_bn_p35_38 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 118456587999924061⟩), (false, ⟨false, 109864033229941755⟩), (false, ⟨false, 107715894537446178⟩), (false, ⟨false, 106641825191198390⟩), (false, ⟨false, 106373307854636443⟩), (false, ⟨false, 106339743187566199⟩), (true, ⟨false, 103110657239787671⟩), (true, ⟨false, 85925547699823059⟩), (true, ⟨false, 81629270314831906⟩), (true, ⟨false, 81562140980691419⟩), (true, ⟨false, 81528576313621175⟩)], [(false, ⟨false, 106317527901329033⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 19121907], [0, 0, 0, 18670892], [0, 0, 0, 18219876], [0, 0, 0, 17768861], [0, 0, 0, 17317845]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 118483104455867108⟩), (false, ⟨false, 109897178799870563⟩), (false, ⟨false, 107750697385871427⟩), (false, ⟨false, 107482387209121535⟩), (false, ⟨false, 107415309664934062⟩), (true, ⟨false, 103031107871958531⟩), (true, ⟨false, 85859256559965442⟩), (true, ⟨false, 83712775145966306⟩), (true, ⟨false, 82639534438966738⟩), (true, ⟨false, 82505379350591792⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 18912036], [0, 0, 0, 18467130], [0, 0, 0, 18022225], [0, 0, 0, 17577320], [0, 0, 0, 17132414]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 118456587999924061⟩), (false, ⟨false, 109864033229941755⟩), (false, ⟨false, 107715894537446178⟩), (false, ⟨false, 106641825191198390⟩), (false, ⟨false, 106373307854636443⟩), (false, ⟨false, 106339743187566199⟩), (true, ⟨false, 103110657239787671⟩), (true, ⟨false, 85925547699823059⟩), (true, ⟨false, 81629270314831906⟩), (true, ⟨false, 81562140980691419⟩), (true, ⟨false, 81528576313621175⟩)], [(false, ⟨false, 106317527901329033⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 24527207], [0, 0, 0, 23249664], [0, 0, 0, 21972120], [0, 0, 0, 20694577], [0, 0, 0, 19417034]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16454853], [0, 0, 0, 15565042], [0, 0, 0, 14675232], [0, 0, 0, 13785421], [0, 0, 0, 12895610]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) .leafJointInward))))

private theorem ok_bn_p35_38 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_38 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_39 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_39 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_40 : SlimCountTreeJ := .split 2 t_bn_p35_38 t_bn_p35_39

private theorem ok_bn_p35_40 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_40 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_38 ok_bn_p35_39

private def t_bn_p35_41 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 118510101914466011⟩), (false, ⟨false, 109930925623119192⟩), (false, ⟨false, 108858528586700839⟩), (false, ⟨false, 108590429327596251⟩), (false, ⟨false, 108523404512820104⟩), (false, ⟨false, 108489892105432030⟩), (true, ⟨false, 102950115496161821⟩), (true, ⟨false, 85791762913468184⟩), (true, ⟨false, 83646968840631479⟩), (true, ⟨false, 83512919211079184⟩), (true, ⟨false, 83445894396303037⟩), (true, ⟨false, 83412381988914963⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 18699417], [0, 0, 0, 18260663], [0, 0, 0, 17821909], [0, 0, 0, 17383156], [0, 0, 0, 16944402]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 118537589543750201⟩), (false, ⟨false, 109965285159724430⟩), (false, ⟨false, 109697400647723624⟩), (false, ⟨false, 109563458391723221⟩), (false, ⟨false, 109496487263723020⟩), (true, ⟨false, 102867652608309250⟩), (true, ⟨false, 85723043840257708⟩), (true, ⟨false, 84651505792254486⟩), (true, ⟨false, 84383621280253680⟩), (true, ⟨false, 84316650152253478⟩), (true, ⟨false, 84283164588253377⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 20214069], [0, 0, 0, 19348939], [0, 0, 0, 18483810], [0, 0, 0, 17618680], [0, 0, 0, 16753551]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 118499573967748725⟩), (false, ⟨false, 114208669828735655⟩), (false, ⟨false, 112063217759229120⟩), (false, ⟨false, 110990491724475852⟩), (false, ⟨false, 110454128707099218⟩), (false, ⟨false, 110185947198410901⟩), (true, ⟨false, 102981699336313678⟩), (true, ⟨false, 85818082780261398⟩), (true, ⟨false, 85281719762884764⟩), (true, ⟨false, 85147629008540605⟩), (true, ⟨false, 85080583631368526⟩), (true, ⟨false, 85047060942782486⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16802926], [0, 0, 0, 15934772], [0, 0, 0, 15066617], [0, 0, 0, 14198463], [0, 0, 0, 13330308]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 114728520075645341⟩), (false, ⟨false, 106673436854207329⟩), (false, ⟨false, 105666551451527577⟩), (false, ⟨false, 105635086282693834⟩), (true, ⟨false, 96660998657256144⟩), (true, ⟨false, 80550832214380120⟩), (true, ⟨false, 78537061409020617⟩), (true, ⟨false, 77530176006340865⟩), (true, ⟨false, 77278454655670927⟩), (true, ⟨false, 77152593980335958⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17063249], [0, 0, 0, 16185742], [0, 0, 0, 15308234], [0, 0, 0, 14430727], [0, 0, 0, 13553220]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 114760401214558616⟩), (false, ⟨false, 106713288277848922⟩), (false, ⟨false, 106650420208030877⟩), (false, ⟨false, 106618986173121855⟩), (true, ⟨false, 96565355240516319⟩), (true, ⟨false, 80471129367096932⟩), (true, ⟨false, 78459351132919508⟩), (true, ⟨false, 78207878853647330⟩), (true, ⟨false, 78082142714011241⟩), (true, ⟨false, 78019274644193196⟩), (true, ⟨false, 77987840609284174⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16871086], [0, 0, 0, 16005957], [0, 0, 0, 15140827], [0, 0, 0, 14275698], [0, 0, 0, 13410568]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))) .leafJointInward)

private theorem ok_bn_p35_41 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_41 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_42 : SlimCountTreeJ := .split 0 t_bn_p35_40 t_bn_p35_41

private theorem ok_bn_p35_42 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_42 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_13_eq pc_bn_p35_14_eq ok_bn_p35_40 ok_bn_p35_41

private def t_bn_p35_43 : SlimCountTreeJ := .split 1 t_bn_p35_37 t_bn_p35_42

private theorem ok_bn_p35_43 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_37 ok_bn_p35_42

private def t_bn_p35_44 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_44 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_44 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_45 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12892522], [0, 0, 0, 11614978], [0, 0, 0, 10337435], [0, 0, 0, 9059892], [0, 0, 0, 7782348]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [297821, 0, 0, 0], [1854134, 0, 0, 0], [3410448, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12806040], [0, 0, 0, 11545803], [0, 0, 0, 10285567], [0, 0, 0, 9025331], [0, 0, 0, 7765095]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 19185539], [0, 0, 0, 17315088], [0, 0, 0, 15444637], [0, 0, 0, 13574185], [0, 0, 0, 11703734]⟩) (.active ⟨[0, 0, 0, 0], [121411, 0, 0, 0], [2400010, 0, 0, 0], [4678609, 0, 0, 0], [6957208, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13014843], [0, 0, 0, 11754606], [0, 0, 0, 10494370], [0, 0, 0, 9234134], [0, 0, 0, 7973898]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_45 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_45 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_46 : SlimCountTreeJ := .split 3 t_bn_p35_44 t_bn_p35_45

private theorem ok_bn_p35_46 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_44 ok_bn_p35_45

private def t_bn_p35_47 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_47 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_47 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_48 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12715280], [0, 0, 0, 11472469], [0, 0, 0, 10229658], [0, 0, 0, 8986847], [0, 0, 0, 7744036]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18477496], [0, 0, 0, 16683563], [0, 0, 0, 14889631], [0, 0, 0, 13095698], [0, 0, 0, 11301766]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12921408], [0, 0, 0, 11678597], [0, 0, 0, 10435786], [0, 0, 0, 9192975], [0, 0, 0, 7950165]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_48 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_48 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_49 : SlimCountTreeJ := .split 3 t_bn_p35_47 t_bn_p35_48

private theorem ok_bn_p35_49 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_49 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_47 ok_bn_p35_48

private def t_bn_p35_50 : SlimCountTreeJ := .split 0 t_bn_p35_46 t_bn_p35_49

private theorem ok_bn_p35_50 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_50 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_13_eq pc_bn_p35_14_eq ok_bn_p35_46 ok_bn_p35_49

private def t_bn_p35_51 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12939493], [0, 0, 0, 12046527], [0, 0, 0, 11153561], [0, 0, 0, 10260595], [0, 0, 0, 9367629]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 114654094173846079⟩), (false, ⟨false, 106580404476958251⟩), (false, ⟨false, 105571193264847272⟩), (false, ⟨false, 105318890461819527⟩), (true, ⟨false, 96884276362653930⟩), (true, ⟨false, 80736896968878275⟩), (true, ⟨false, 78718474544656318⟩), (true, ⟨false, 77709263332545339⟩), (true, ⟨false, 77204657726489850⟩), (true, ⟨false, 77078506324975977⟩), (true, ⟨false, 77046968474597509⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13732378], [0, 0, 0, 12839412], [0, 0, 0, 11946446], [0, 0, 0, 11053480], [0, 0, 0, 10160514]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9367629], [0, 0, 0, 8474662], [0, 0, 0, 7581696], [0, 0, 0, 6688730], [0, 0, 0, 5795764]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [573863, 0, 0, 0], [1667660, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6907745], [0, 0, 0, 6259429], [0, 0, 0, 5611113], [0, 0, 0, 4962798], [0, 0, 0, 4314482]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [359646, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 17987894], [0, 0, 0, 16758330], [0, 0, 0, 15528765], [0, 0, 0, 14299201], [0, 0, 0, 13069637]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 114716384447940999⟩), (false, ⟨false, 110687325883758950⟩), (false, ⟨false, 108672796601667925⟩), (false, ⟨false, 107665531960622413⟩), (false, ⟨false, 107413715800361035⟩), (false, ⟨false, 107350761760295690⟩), (true, ⟨false, 96697405540369169⟩), (true, ⟨false, 80581171283640974⟩), (true, ⟨false, 79573906642595461⟩), (true, ⟨false, 79070274322072705⟩), (true, ⟨false, 78818458161811327⟩), (true, ⟨false, 78786981141778654⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13447830], [0, 0, 0, 12579676], [0, 0, 0, 11711521], [0, 0, 0, 10843367], [0, 0, 0, 9975212]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9228036], [0, 0, 0, 8359881], [0, 0, 0, 7491727], [0, 0, 0, 6623572], [0, 0, 0, 5755418]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6803644], [0, 0, 0, 6173342], [0, 0, 0, 5543040], [0, 0, 0, 4912738], [0, 0, 0, 4282436]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) .leafJointInward))

private theorem ok_bn_p35_51 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_51 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_52 : SlimCountTreeJ := .split 1 t_bn_p35_50 t_bn_p35_51

private theorem ok_bn_p35_52 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_50 ok_bn_p35_51

private def t_bn_p35_53 : SlimCountTreeJ := .split 3 t_bn_p35_43 t_bn_p35_52

private theorem ok_bn_p35_53 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_53 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_43 ok_bn_p35_52

private def t_bn_p35_54 : SlimCountTreeJ := .split 1 t_bn_p35_32 t_bn_p35_53

private theorem ok_bn_p35_54 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_54 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_32 ok_bn_p35_53

private def t_bn_p35_55 : SlimCountTreeJ := .split 3 t_bn_p35_11 t_bn_p35_54

private theorem ok_bn_p35_55 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_55 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_11 ok_bn_p35_54

private def t_bn_p35_56 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_56 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 16⟩, uShiftU := ⟨1, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_57 : SlimCountTreeJ :=
  (.split 3 (.slim (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)))) (.split 4 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward))))

private theorem ok_bn_p35_57 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨81573, 1000000⟩ } t_bn_p35_57 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_58 : SlimCountTreeJ :=
  (.split 3 (.slim (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 4 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p35_58 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨81573, 1000000⟩, a0U := ⟨163146, 1000000⟩ } t_bn_p35_58 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_59 : SlimCountTreeJ := .split 4 t_bn_p35_57 t_bn_p35_58

private theorem ok_bn_p35_59 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨81573, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨81573, 1000000⟩, a0U := ⟨163146, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_57 ok_bn_p35_58

private def t_bn_p35_60 : SlimCountTreeJ := .split 3 t_bn_p35_56 t_bn_p35_59

private theorem ok_bn_p35_60 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_60 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 16⟩, uShiftU := ⟨1, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_56 ok_bn_p35_59

private def t_bn_p35_61 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_61 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_61 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_62 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p35_62 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_62 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_63 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 7, true⟩)) .leafJointInward) (.slim (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 117559082369117911⟩), (false, ⟨false, 105803174132206119⟩), (false, ⟨false, 104333685602592145⟩), (false, ⟨false, 103966313470188651⟩), (false, ⟨false, 103782627403986904⟩), (false, ⟨false, 103690784370886031⟩), (false, ⟨false, 103667823612610812⟩), (false, ⟨false, 103656343233473203⟩), (true, ⟨false, 23511816473823583⟩), (true, ⟨false, 11755908236911791⟩), (true, ⟨false, 8816931177683843⟩), (true, ⟨false, 8449559045280349⟩), (true, ⟨false, 8265872979078602⟩), (true, ⟨false, 8219951462528165⟩), (true, ⟨false, 8196990704252947⟩), (true, ⟨false, 8185510325115338⟩)], [(false, ⟨false, 103646959368885137⟩)], (.coupledZero 11)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p35_63 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨4115096, 32000000⟩, lamU := ⟨4629483, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_63 = true := by
  prawitz_kernel_rfl

private def pc_bn_p35_64 : ProbSlabCache :=
  { n := 13, pL := ⟨142, 400⟩, pU := ⟨143, 400⟩,
    massTbl := [(⟨false, 3665645443469114⟩, ⟨false, 3855458476382255⟩), (⟨false, 26515310814821335⟩, ⟨false, 27585954834890101⟩), (⟨false, 88521932603566956⟩, ⟨false, 91097804338474284⟩), (⟨false, 180603112821544270⟩, ⟨false, 183843372579711702⟩), (⟨false, 251228065500785945⟩, ⟨false, 252962780099991390⟩), (⟨false, 250609637959524558⟩, ⟨false, 251619081945146487⟩), (⟨false, 183909915195103812⟩, ⟨false, 186674597759564772⟩), (⟨false, 101221736270172804⟩, ⟨false, 103869523266995772⟩), (⟨false, 41783391134780724⟩, ⟨false, 43346328289436601⟩), (⟨false, 12776144576095615⟩, ⟨false, 13399318948096510⟩), (⟨false, 2812732604349668⟩, ⟨false, 2982260870938206⟩), (⟨false, 422207219680350⟩, ⟨false, 452560988196876⟩), (⟨false, 38729602838888⟩, ⟨false, 41969015118134⟩), (⟨false, 1639714848874⟩, ⟨false, 1796339168481⟩)],
    cumHiTbl := [⟨false, 3855458476382255⟩, ⟨false, 31441413311272356⟩, ⟨false, 122539217649746640⟩, ⟨false, 306382590229458342⟩, ⟨false, 559345370329449732⟩, ⟨false, 809955008288975577⟩, ⟨false, 993864923484081105⟩, ⟨false, 1095086659754255625⟩, ⟨false, 1136870050889037636⟩, ⟨false, 1149646195465133966⟩, ⟨false, 1152458928069483920⟩, ⟨false, 1152881135289164348⟩, ⟨false, 1152919864892003262⟩, ⟨false, 1152921504606852137⟩],
    cdfMidTbl := [⟨⟨false, 3759446306436004⟩, ⟨false, 3759446306436006⟩⟩, ⟨⟨false, 30805560025553263⟩, ⟨false, 30805560025553291⟩⟩, ⟨⟨false, 120609160918156237⟩, ⟨false, 120609160918156343⟩⟩, ⟨⟨false, 302832001564311689⟩, ⟨false, 302832001564312081⟩⟩, ⟨⟨false, 554936417021371569⟩, ⟨false, 554936417021372676⟩⟩, ⟨⟨false, 806061786204811749⟩, ⟨false, 806061786204814143⟩⟩, ⟨⟨false, 991358175116863881⟩, ⟨false, 991358175116867991⟩⟩, ⟨⟨false, 1093900836941979393⟩, ⟨false, 1093900836941985219⟩⟩, ⟨⟨false, 1136461019398520142⟩, ⟨false, 1136461019398527255⟩⟩, ⟨⟨false, 1149545865137585957⟩, ⟨false, 1149545865137593785⟩⟩, ⟨⟨false, 1152442316427398609⟩, ⟨false, 1152442316427406723⟩⟩, ⟨⟨false, 1152879468387290867⟩, ⟨false, 1152879468387299059⟩⟩, ⟨⟨false, 1152919788228251799⟩, ⟨false, 1152919788228260004⟩⟩, ⟨⟨false, 1152921504606843862⟩, ⟨false, 1152921504606852069⟩⟩] }

private theorem pc_bn_p35_64_eq :
    pc_bn_p35_64 = buildProbSlabCache spec_bn_p35.n ⟨142, 400⟩ ⟨143, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p35_65 : ProbSlabCache :=
  { n := 13, pL := ⟨143, 400⟩, pU := ⟨144, 400⟩,
    massTbl := [(⟨false, 3484491437270409⟩, ⟨false, 3665645443469116⟩), (⟨false, 25480343635039865⟩, ⟨false, 26515310814821348⟩), (⟨false, 85996159768259520⟩, ⟨false, 88521932603567034⟩), (⟨false, 177367079522035260⟩, ⟨false, 180603112821544842⟩), (⟨false, 249422455577861995⟩, ⟨false, 251228065500787375⟩), (⟨false, 251619081945145200⟩, ⟨false, 252540236272585833⟩), (⟨false, 186674597759563056⟩, ⟨false, 189405177204440340⟩), (⟨false, 103869523266994056⟩, ⟨false, 106540412177497584⟩), (⟨false, 43346328289435314⟩, ⟨false, 44946736387382115⟩), (⟨false, 13399318948095795⟩, ⟨false, 14045855121057045⟩), (⟨false, 2982260870937920⟩, ⟨false, 3160317402237996⟩), (⟨false, 452560988196798⟩, ⟨false, 484821419661540⟩), (⟨false, 41969015118121⟩, ⟨false, 45452008093271⟩), (⟨false, 1796339168479⟩, ⟨false, 1966673427113⟩)],
    cumHiTbl := [⟨false, 3665645443469116⟩, ⟨false, 30180956258290464⟩, ⟨false, 118702888861857498⟩, ⟨false, 299306001683402340⟩, ⟨false, 550534067184189715⟩, ⟨false, 802153149129336202⟩, ⟨false, 988827746888900974⟩, ⟨false, 1092697270155896746⟩, ⟨false, 1136043598445333347⟩, ⟨false, 1149442917393429857⟩, ⟨false, 1152425178264368063⟩, ⟨false, 1152877739252564939⟩, ⟨false, 1152919708267683073⟩, ⟨false, 1152921504606851554⟩],
    cdfMidTbl := [⟨⟨false, 3574009111873671⟩, ⟨false, 3574009111873673⟩⟩, ⟨⟨false, 29567436005442221⟩, ⟨false, 29567436005442236⟩⟩, ⟨⟨false, 116820225694964717⟩, ⟨false, 116820225694964810⟩⟩, ⟨⟨false, 295804668222464755⟩, ⟨false, 295804668222465134⟩⟩, ⟨⟨false, 546138659476813900⟩, ⟨false, 546138659476814994⟩⟩, ⟨⟨false, 798229380494351731⟩, ⟨false, 798229380494354112⟩⟩, ⟨⟨false, 986273661019453303⟩, ⟨false, 986273661019457400⟩⟩, ⟨⟨false, 1091475821859031963⟩, ⟨false, 1091475821859037776⟩⟩, ⟨⟨false, 1135617664199615236⟩, ⟨false, 1135617664199622336⟩⟩, ⟨⟨false, 1149337296809261056⟩, ⟨false, 1149337296809269586⟩⟩, ⟨⟨false, 1152407499194421538⟩, ⟨false, 1152407499194430354⟩⟩, ⟨⟨false, 1152875945810339104⟩, ⟨false, 1152875945810348076⟩⟩, ⟨⟨false, 1152919624880764172⟩, ⟨false, 1152919624880773157⟩⟩, ⟨⟨false, 1152921504606841843⟩, ⟨false, 1152921504606850830⟩⟩] }

private theorem pc_bn_p35_65_eq :
    pc_bn_p35_65 = buildProbSlabCache spec_bn_p35.n ⟨143, 400⟩ ⟨144, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p35_66 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_66 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_64 spec_bn_p35 4
      { pL := ⟨142, 400⟩, pU := ⟨143, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_66 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_67 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p35_67 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_65 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨81573, 1000000⟩ } t_bn_p35_67 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_68 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.split 4 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14842296], [0, 0, 0, 14763783], [0, 0, 0, 14685270], [0, 0, 0, 14606756], [0, 0, 0, 14528243]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))))

private theorem ok_bn_p35_68 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_65 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨81573, 2000000⟩ } t_bn_p35_68 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_69 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p35_69 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_65 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨81573, 2000000⟩, a0U := ⟨163146, 2000000⟩ } t_bn_p35_69 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_70 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p35_70 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_65 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨163146, 4000000⟩, a0U := ⟨244719, 4000000⟩ } t_bn_p35_70 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_71 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(true, ⟨false, 26450793533051530⟩), (true, ⟨false, 19838095149788647⟩), (true, ⟨false, 16531745958157206⟩), (true, ⟨false, 15705158660249345⟩), (true, ⟨false, 15601835248010862⟩), (true, ⟨false, 15550173541891621⟩), (true, ⟨false, 15537258115361810⟩)], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(true, ⟨false, 26450793533051530⟩), (true, ⟨false, 19838095149788647⟩), (true, ⟨false, 16531745958157206⟩), (true, ⟨false, 15705158660249345⟩), (true, ⟨false, 15601835248010862⟩), (true, ⟨false, 15550173541891621⟩), (true, ⟨false, 15537258115361810⟩)], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p35_71 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_65 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨244719, 4000000⟩, a0U := ⟨326292, 4000000⟩ } t_bn_p35_71 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_72 : SlimCountTreeJ := .split 4 t_bn_p35_70 t_bn_p35_71

private theorem ok_bn_p35_72 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_65 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨81573, 2000000⟩, a0U := ⟨163146, 2000000⟩ } t_bn_p35_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨163146, 4000000⟩, a0U := ⟨244719, 4000000⟩ }) (rBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨244719, 4000000⟩, a0U := ⟨326292, 4000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_70 ok_bn_p35_71

private def t_bn_p35_73 : SlimCountTreeJ := .split 3 t_bn_p35_69 t_bn_p35_72

private theorem ok_bn_p35_73 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_65 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨81573, 2000000⟩, a0U := ⟨163146, 2000000⟩ } t_bn_p35_73 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨81573, 2000000⟩, a0U := ⟨163146, 2000000⟩ }) (rBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨81573, 2000000⟩, a0U := ⟨163146, 2000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_69 ok_bn_p35_72

private def t_bn_p35_74 : SlimCountTreeJ := .split 4 t_bn_p35_68 t_bn_p35_73

private theorem ok_bn_p35_74 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_65 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨81573, 1000000⟩ } t_bn_p35_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨81573, 2000000⟩ }) (rBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨81573, 2000000⟩, a0U := ⟨163146, 2000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_68 ok_bn_p35_73

private def t_bn_p35_75 : SlimCountTreeJ := .split 3 t_bn_p35_67 t_bn_p35_74

private theorem ok_bn_p35_75 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_65 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨81573, 1000000⟩ } t_bn_p35_75 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨81573, 1000000⟩ }) (rBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨81573, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_67 ok_bn_p35_74

private def t_bn_p35_76 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 114620105309889963⟩), (false, ⟨false, 104333685602592145⟩), (false, ⟨false, 101762080675767690⟩), (false, ⟨false, 101119179444061576⟩), (false, ⟨false, 100797728828208519⟩), (false, ⟨false, 100637003520281991⟩), (false, ⟨false, 100596822193300359⟩), (false, ⟨false, 100576731529809543⟩), (true, ⟨false, 20572839414595635⟩), (true, ⟨false, 10286419707297817⟩), (true, ⟨false, 7714814780473362⟩), (true, ⟨false, 6429012317061135⟩), (true, ⟨false, 5786111085355021⟩), (true, ⟨false, 5625385777428492⟩), (true, ⟨false, 5545023123465228⟩), (true, ⟨false, 5504841796483596⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p35_76 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_65 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨81573, 1000000⟩, a0U := ⟨163146, 1000000⟩ } t_bn_p35_76 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_77 : SlimCountTreeJ := .split 4 t_bn_p35_75 t_bn_p35_76

private theorem ok_bn_p35_77 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_65 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_77 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨81573, 1000000⟩ }) (rBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨81573, 1000000⟩, a0U := ⟨163146, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_75 ok_bn_p35_76

private def t_bn_p35_78 : SlimCountTreeJ := .split 0 t_bn_p35_66 t_bn_p35_77

private theorem ok_bn_p35_78 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_78 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨142, 400⟩, pU := ⟨143, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_64_eq pc_bn_p35_65_eq ok_bn_p35_66 ok_bn_p35_77

private def t_bn_p35_79 : SlimCountTreeJ := .split 1 t_bn_p35_63 t_bn_p35_78

private theorem ok_bn_p35_79 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨4115096, 32000000⟩, lamU := ⟨4629483, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨4629483, 32000000⟩, lamU := ⟨5143870, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_63 ok_bn_p35_78

private def t_bn_p35_80 : SlimCountTreeJ := .split 3 t_bn_p35_62 t_bn_p35_79

private theorem ok_bn_p35_80 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_80 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_62 ok_bn_p35_79

private def t_bn_p35_81 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_81 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_81 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_82 : SlimCountTreeJ := .split 2 t_bn_p35_80 t_bn_p35_81

private theorem ok_bn_p35_82 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_82 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_80 ok_bn_p35_81

private def t_bn_p35_83 : SlimCountTreeJ := .split 0 t_bn_p35_61 t_bn_p35_82

private theorem ok_bn_p35_83 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_83 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_13_eq pc_bn_p35_14_eq ok_bn_p35_61 ok_bn_p35_82

private def t_bn_p35_84 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_84 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2571935, 16000000⟩, lamU := ⟨3086322, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_84 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_85 : SlimCountTreeJ := .split 1 t_bn_p35_83 t_bn_p35_84

private theorem ok_bn_p35_85 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_85 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2571935, 16000000⟩, lamU := ⟨3086322, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_83 ok_bn_p35_84

private def t_bn_p35_86 : SlimCountTreeJ := .split 3 t_bn_p35_60 t_bn_p35_85

private theorem ok_bn_p35_86 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_86 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_60 ok_bn_p35_85

private def t_bn_p35_87 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_87 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 8000000⟩, lamU := ⟨2057548, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_87 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_88 : SlimCountTreeJ := .split 1 t_bn_p35_86 t_bn_p35_87

private theorem ok_bn_p35_88 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_88 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 8000000⟩, lamU := ⟨2057548, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_86 ok_bn_p35_87

private def t_bn_p35_89 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_89 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_89 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_90 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_90 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_90 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_91 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_91 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_91 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_92 : SlimCountTreeJ := .split 3 t_bn_p35_90 t_bn_p35_91

private theorem ok_bn_p35_92 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_92 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_90 ok_bn_p35_91

private def t_bn_p35_93 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_93 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_93 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_94 : SlimCountTreeJ := .split 2 t_bn_p35_92 t_bn_p35_93

private theorem ok_bn_p35_94 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_94 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_92 ok_bn_p35_93

private def t_bn_p35_95 : SlimCountTreeJ := .split 0 t_bn_p35_89 t_bn_p35_94

private theorem ok_bn_p35_95 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_95 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_13_eq pc_bn_p35_14_eq ok_bn_p35_89 ok_bn_p35_94

private def t_bn_p35_96 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_96 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2571935, 16000000⟩, lamU := ⟨3086322, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_96 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_97 : SlimCountTreeJ := .split 1 t_bn_p35_95 t_bn_p35_96

private theorem ok_bn_p35_97 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_97 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2571935, 16000000⟩, lamU := ⟨3086322, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_95 ok_bn_p35_96

private def t_bn_p35_98 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_98 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_98 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_99 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 18730108], [0, 0, 0, 17504827], [0, 0, 0, 16279547], [0, 0, 0, 15054267], [0, 0, 0, 13828987]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_99 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_99 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_100 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13713608], [0, 0, 0, 12470797], [0, 0, 0, 11227986], [0, 0, 0, 9985175], [0, 0, 0, 8742365]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [1059530, 0, 0, 0], [2607010, 0, 0, 0], [4154491, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13606707], [0, 0, 0, 12381427], [0, 0, 0, 11156147], [0, 0, 0, 9930867], [0, 0, 0, 8705587]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [1026410, 0, 0, 0], [2568758, 0, 0, 0], [4111107, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 84977758048865764⟩), (false, ⟨false, 81839308881639524⟩), (false, ⟨false, 80270084298026404⟩), (false, ⟨false, 79485472006219844⟩), (false, ⟨false, 79093165860316564⟩), (true, ⟨false, 50215186675619833⟩), (true, ⟨false, 37661390006714874⟩), (true, ⟨false, 34522940839488634⟩), (true, ⟨false, 33738328547682074⟩), (true, ⟨false, 33346022401778794⟩), (true, ⟨false, 33247945865302974⟩)], [(false, ⟨false, 79082342961271869⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 7674655], [0, 0, 0, 7046549], [0, 0, 0, 6418444], [0, 0, 0, 5790338], [0, 0, 0, 5162232]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [366394, 0, 0, 0], [1157036, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_100 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_100 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_101 : SlimCountTreeJ := .split 3 t_bn_p35_99 t_bn_p35_100

private theorem ok_bn_p35_101 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_101 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_99 ok_bn_p35_100

private def t_bn_p35_102 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_102 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_102 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_103 : SlimCountTreeJ := .split 2 t_bn_p35_101 t_bn_p35_102

private theorem ok_bn_p35_103 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_103 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_101 ok_bn_p35_102

private def t_bn_p35_104 : SlimCountTreeJ := .split 0 t_bn_p35_98 t_bn_p35_103

private theorem ok_bn_p35_104 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_104 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_13_eq pc_bn_p35_14_eq ok_bn_p35_98 ok_bn_p35_103

private def t_bn_p35_105 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_105 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2571935, 16000000⟩, lamU := ⟨3086322, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_105 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_106 : SlimCountTreeJ := .split 1 t_bn_p35_104 t_bn_p35_105

private theorem ok_bn_p35_106 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_106 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2571935, 16000000⟩, lamU := ⟨3086322, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_104 ok_bn_p35_105

private def t_bn_p35_107 : SlimCountTreeJ := .split 3 t_bn_p35_97 t_bn_p35_106

private theorem ok_bn_p35_107 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_107 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_97 ok_bn_p35_106

private def t_bn_p35_108 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_108 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 8000000⟩, lamU := ⟨2057548, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_108 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_109 : SlimCountTreeJ := .split 1 t_bn_p35_107 t_bn_p35_108

private theorem ok_bn_p35_109 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_109 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 8000000⟩, lamU := ⟨2057548, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_107 ok_bn_p35_108

private def t_bn_p35_110 : SlimCountTreeJ := .split 3 t_bn_p35_88 t_bn_p35_109

private theorem ok_bn_p35_110 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_110 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_88 ok_bn_p35_109

private def t_bn_p35_111 : SlimCountTreeJ := .split 1 t_bn_p35_55 t_bn_p35_110

private theorem ok_bn_p35_111 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨514387, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_111 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_55 ok_bn_p35_110

private def t_bn_p35_112 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7114106], [0, 0, 0, 8136495], [0, 0, 0, 9685637], [0, 0, 0, 11234779], [0, 0, 0, 12783920]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7084619], [0, 0, 0, 7919956], [0, 0, 0, 9459303], [0, 0, 0, 10998651], [0, 0, 0, 12537999]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7279599], [0, 0, 0, 8212899], [0, 0, 0, 9762041], [0, 0, 0, 11311182], [0, 0, 0, 12860324]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5256615], [0, 0, 0, 5923920], [0, 0, 0, 7017718], [0, 0, 0, 8111515], [0, 0, 0, 9205312]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5229045], [0, 0, 0, 5840444], [0, 0, 0, 6927326], [0, 0, 0, 8014208], [0, 0, 0, 9101090]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p35_112 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_112 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_113 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p35_113 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_113 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_114 : SlimCountTreeJ := .split 3 t_bn_p35_112 t_bn_p35_113

private theorem ok_bn_p35_114 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_114 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_112 ok_bn_p35_113

private def t_bn_p35_115 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 144009875902169441⟩), (false, ⟨false, 133723456194871624⟩), (false, ⟨false, 128580246341222715⟩), (false, ⟨false, 127294443877810488⟩), (false, ⟨false, 126651542646104374⟩), (false, ⟨false, 126571179992141109⟩), (false, ⟨false, 126530998665159477⟩), (true, ⟨false, 144009875902169441⟩), (true, ⟨false, 133723456194871624⟩), (true, ⟨false, 128580246341222715⟩), (true, ⟨false, 127294443877810488⟩), (true, ⟨false, 126651542646104374⟩), (true, ⟨false, 126571179992141109⟩), (true, ⟨false, 126530998665159477⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 4241364], [0, 0, 0, 4817865], [0, 0, 0, 5615666], [0, 0, 0, 6413466], [0, 0, 0, 7211267]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 144009875902169441⟩), (false, ⟨false, 133723456194871624⟩), (false, ⟨false, 128580246341222715⟩), (false, ⟨false, 127937345109516601⟩), (false, ⟨false, 127776619801590072⟩), (false, ⟨false, 127736438474608440⟩), (true, ⟨false, 144009875902169441⟩), (true, ⟨false, 133723456194871624⟩), (true, ⟨false, 128580246341222715⟩), (true, ⟨false, 127937345109516601⟩), (true, ⟨false, 127776619801590072⟩), (true, ⟨false, 127736438474608440⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 4217657], [0, 0, 0, 4775171], [0, 0, 0, 5570831], [0, 0, 0, 6366491], [0, 0, 0, 7162152]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7993808], [0, 0, 0, 8754386], [0, 0, 0, 10310699], [0, 0, 0, 11867013], [0, 0, 0, 13423326]⟩) (.active ⟨[3616583, 0, 0, 0], [3134776, 0, 0, 0], [1857232, 0, 0, 0], [579689, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7973898], [0, 0, 0, 8698716], [0, 0, 0, 10250854], [0, 0, 0, 11802992], [0, 0, 0, 13355130]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5036254], [0, 0, 0, 5626659], [0, 0, 0, 6217064], [0, 0, 0, 6807468], [0, 0, 0, 7397873]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 7, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) .leafJointInward))))

private theorem ok_bn_p35_115 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_115 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_116 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3877166], [0, 0, 0, 4338513], [0, 0, 0, 5131786], [0, 0, 0, 5925059], [0, 0, 0, 6718331]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3865123], [0, 0, 0, 3237019], [0, 0, 0, 2608913], [0, 0, 0, 1980807], [0, 0, 0, 1352702]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 323605], [0, 0, 0, 951711], [0, 0, 0, 1579816], [0, 0, 0, 2207922]⟩))⟩, [], [4], 5, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) .leafJointInward))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 809330], [0, 0, 0, 454973], [0, 0, 0, 100616], [0, 0, 0, 0], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 2723560], [0, 0, 0, 3077917], [0, 0, 0, 3432274], [0, 0, 0, 3786631], [0, 0, 0, 4140988]⟩))⟩, [], [4, 6], 5, true⟩)))))

private theorem ok_bn_p35_116 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_116 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_117 : SlimCountTreeJ := .split 0 t_bn_p35_115 t_bn_p35_116

private theorem ok_bn_p35_117 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_117 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_13_eq pc_bn_p35_14_eq ok_bn_p35_115 ok_bn_p35_116

private def t_bn_p35_118 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4207870], [0, 0, 0, 4572907], [0, 0, 0, 5367031], [0, 0, 0, 6161156], [0, 0, 0, 6955280]⟩) (.active ⟨[241687, 0, 0, 0], [22459, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6034520], [0, 0, 0, 6391832], [0, 0, 0, 7487745], [0, 0, 0, 8583658], [0, 0, 0, 9679571]⟩) (.active ⟨[1786253, 0, 0, 0], [2882166, 0, 0, 0], [3978079, 0, 0, 0], [5073992, 0, 0, 0], [6169905, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 3031155], [0, 0, 0, 3377239], [0, 0, 0, 3723323], [0, 0, 0, 4069408], [0, 0, 0, 4415492]⟩) (.active ⟨[0, 0, 0, 505940], [0, 0, 0, 159855], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupled 14 ⟨[1449096, 0, 0], [1613161, 0, 0], [1777227, 0, 0], [1941292, 0, 0], [2105358, 0, 0]⟩)⟩, [], [4], 3, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p35_118 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_118 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_119 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4178577], [0, 0, 0, 4510350], [0, 0, 0, 5299453], [0, 0, 0, 6088557], [0, 0, 0, 6877660]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6013227], [0, 0, 0, 6349499], [0, 0, 0, 7442124], [0, 0, 0, 8534748], [0, 0, 0, 9627373]⟩) (.active ⟨[1762990, 0, 0, 0], [1641836, 0, 0, 0], [764329, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5989257], [0, 0, 0, 6304979], [0, 0, 0, 7393979], [0, 0, 0, 8482980], [0, 0, 0, 9571981]⟩) (.active ⟨[1737485, 0, 0, 0], [1645636, 0, 0, 0], [780506, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 2997328], [0, 0, 0, 3341224], [0, 0, 0, 3685120], [0, 0, 0, 4029017], [0, 0, 0, 4372913]⟩) (.active ⟨[0, 0, 0, 508187], [0, 0, 0, 164291], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupled 14 ⟨[374746, 0, 0], [243377, 0, 0], [112008, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [6], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3920683], [0, 0, 0, 4366738], [0, 0, 0, 4812793], [0, 0, 0, 5258848], [0, 0, 0, 5704902]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))))) .leafJointInward)

private theorem ok_bn_p35_119 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_119 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_120 : SlimCountTreeJ := .split 0 t_bn_p35_118 t_bn_p35_119

private theorem ok_bn_p35_120 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_120 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_13_eq pc_bn_p35_14_eq ok_bn_p35_118 ok_bn_p35_119

private def t_bn_p35_121 : SlimCountTreeJ := .split 1 t_bn_p35_117 t_bn_p35_120

private theorem ok_bn_p35_121 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_121 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_117 ok_bn_p35_120

private def t_bn_p35_122 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 7532634], [0, 0, 0, 8123039], [0, 0, 0, 8713443], [0, 0, 0, 9303848], [0, 0, 0, 9894253]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5767097], [0, 0, 0, 6215116], [0, 0, 0, 6663136], [0, 0, 0, 7111155], [0, 0, 0, 7559175]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5711611], [0, 0, 0, 6156798], [0, 0, 0, 6601985], [0, 0, 0, 7047171], [0, 0, 0, 7492358]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)))

private theorem ok_bn_p35_122 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_122 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_123 : SlimCountTreeJ := .split 3 t_bn_p35_121 t_bn_p35_122

private theorem ok_bn_p35_123 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_123 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_121 ok_bn_p35_122

private def t_bn_p35_124 : SlimCountTreeJ := .split 1 t_bn_p35_114 t_bn_p35_123

private theorem ok_bn_p35_124 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_124 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_114 ok_bn_p35_123

private def t_bn_p35_125 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p35_125 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_125 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_126 : SlimCountTreeJ := .split 3 t_bn_p35_124 t_bn_p35_125

private theorem ok_bn_p35_126 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_126 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_124 ok_bn_p35_125

private def t_bn_p35_127 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_127 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_127 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_128 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6172693], [0, 0, 0, 5927600], [0, 0, 0, 6473913], [0, 0, 0, 7020225], [0, 0, 0, 7566537]⟩) (.active ⟨[1914278, 0, 0, 0], [2460590, 0, 0, 0], [3006903, 0, 0, 0], [3553215, 0, 0, 0], [4099527, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7566537], [0, 0, 0, 8112849], [0, 0, 0, 8659162], [0, 0, 0, 9205474], [0, 0, 0, 9751786]⟩) (.active ⟨[4099527, 0, 0, 0], [4645839, 0, 0, 0], [5192152, 0, 0, 0], [5738464, 0, 0, 0], [6284776, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6146725], [0, 0, 0, 5884427], [0, 0, 0, 6428928], [0, 0, 0, 6973428], [0, 0, 0, 7517929]⟩) (.active ⟨[1888113, 0, 0, 0], [2262347, 0, 0, 0], [1829782, 0, 0, 0], [1397217, 0, 0, 0], [964653, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7517929], [0, 0, 0, 8062429], [0, 0, 0, 8606929], [0, 0, 0, 9151430], [0, 0, 0, 9695930]⟩) (.active ⟨[964653, 0, 0, 0], [532088, 0, 0, 0], [99523, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4576622], [0, 0, 0, 4757488], [0, 0, 0, 5548129], [0, 0, 0, 6338771], [0, 0, 0, 7129413]⟩) (.active ⟨[541370, 0, 0, 0], [1332012, 0, 0, 0], [2122654, 0, 0, 0], [2913295, 0, 0, 0], [3703937, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_128 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_128 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_129 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7080041], [0, 0, 0, 7873313], [0, 0, 0, 8666586], [0, 0, 0, 9459859], [0, 0, 0, 10253131]⟩) (.active ⟨[3613031, 0, 0, 0], [4406303, 0, 0, 0], [5199576, 0, 0, 0], [5992849, 0, 0, 0], [6786121, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7039488], [0, 0, 0, 7830130], [0, 0, 0, 8620771], [0, 0, 0, 9411413], [0, 0, 0, 10202055]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5300478], [0, 0, 0, 5888294], [0, 0, 0, 6476109], [0, 0, 0, 7063925], [0, 0, 0, 7651740]⟩) (.active ⟨[1875002, 0, 0, 0], [2462818, 0, 0, 0], [3050633, 0, 0, 0], [3638449, 0, 0, 0], [4226264, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_129 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_129 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_130 : SlimCountTreeJ := .split 3 t_bn_p35_128 t_bn_p35_129

private theorem ok_bn_p35_130 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_130 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_128 ok_bn_p35_129

private def t_bn_p35_131 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_131 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_131 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_132 : SlimCountTreeJ := .split 2 t_bn_p35_130 t_bn_p35_131

private theorem ok_bn_p35_132 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_132 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_130 ok_bn_p35_131

private def t_bn_p35_133 : SlimCountTreeJ := .split 0 t_bn_p35_127 t_bn_p35_132

private theorem ok_bn_p35_133 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_133 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_13_eq pc_bn_p35_14_eq ok_bn_p35_127 ok_bn_p35_132

private def t_bn_p35_134 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_134 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2571935, 16000000⟩, lamU := ⟨3086322, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_134 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_135 : SlimCountTreeJ := .split 1 t_bn_p35_133 t_bn_p35_134

private theorem ok_bn_p35_135 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_135 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2057548, 16000000⟩, lamU := ⟨2571935, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨2571935, 16000000⟩, lamU := ⟨3086322, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_133 ok_bn_p35_134

private def t_bn_p35_136 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 110927398403256914⟩), (false, ⟨false, 107159460848296341⟩), (false, ⟨false, 105275492070816055⟩), (false, ⟨false, 104804499876445983⟩), (false, ⟨false, 104569003779260947⟩), (false, ⟨false, 104451255730668429⟩), (false, ⟨false, 104421818718520299⟩), (true, ⟨false, 90430501319053739⟩), (true, ⟨false, 75358751099211449⟩), (true, ⟨false, 73474782321731162⟩), (true, ⟨false, 73003790127361090⟩), (true, ⟨false, 72768294030176054⟩), (true, ⟨false, 72650545981583536⟩)], [], (.normalized 17 (.active ⟨[0, 0, 0, 3629965], [0, 0, 0, 3899808], [0, 0, 0, 4169652], [0, 0, 0, 4439495], [0, 0, 0, 4709339]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupled 17 ⟨[976124, 0, 0], [1051110, 0, 0], [1126097, 0, 0], [1201084, 0, 0], [1276071, 0, 0]⟩)⟩, [], [6], 5, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩)))) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p35_136 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_136 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_137 : SlimCountTreeJ := .split 3 t_bn_p35_135 t_bn_p35_136

private theorem ok_bn_p35_137 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_137 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_135 ok_bn_p35_136

private def t_bn_p35_138 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_138 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 8000000⟩, lamU := ⟨2057548, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_138 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_139 : SlimCountTreeJ := .split 1 t_bn_p35_137 t_bn_p35_138

private theorem ok_bn_p35_139 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_139 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 8000000⟩, lamU := ⟨2057548, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_137 ok_bn_p35_138

private def t_bn_p35_140 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4], 3, true⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p35_140 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_140 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_141 : SlimCountTreeJ := .split 3 t_bn_p35_139 t_bn_p35_140

private theorem ok_bn_p35_141 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_141 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_139 ok_bn_p35_140

private def t_bn_p35_142 : SlimCountTreeJ := .split 1 t_bn_p35_126 t_bn_p35_141

private theorem ok_bn_p35_142 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨514387, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_142 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_126 ok_bn_p35_141

private def t_bn_p35_143 : SlimCountTreeJ := .split 3 t_bn_p35_111 t_bn_p35_142

private theorem ok_bn_p35_143 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨514387, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_143 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨514387, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨514387, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_111 ok_bn_p35_142

private def t_bn_p35_144 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_144 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 2000000⟩, lamU := ⟨1028774, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_144 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_145 : SlimCountTreeJ := .split 1 t_bn_p35_143 t_bn_p35_144

private theorem ok_bn_p35_145 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      spec_bn_p35.rootBoxShift t_bn_p35_145 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨514387, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 2000000⟩, lamU := ⟨1028774, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_143 ok_bn_p35_144

private def t_bn_p35_146 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward)))))

private theorem ok_bn_p35_146 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_146 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_147 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 133614254160486309⟩), (false, ⟨false, 128046993570466046⟩), (false, ⟨false, 125263363275455914⟩), (false, ⟨false, 124567455701703381⟩), (false, ⟨false, 124480467254984314⟩), (true, ⟨false, 141070898842941492⟩), (true, ⟨false, 129314990606029701⟩), (true, ⟨false, 126376013546801753⟩), (true, ⟨false, 124906525017187779⟩), (true, ⟨false, 124539152884784285⟩), (true, ⟨false, 124493231368233848⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15807573], [0, 0, 0, 13616061], [0, 0, 0, 11424550], [0, 0, 0, 9233038], [0, 0, 0, 7041527]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [8], 3, true⟩))) (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10982607], [0, 0, 0, 9391515], [0, 0, 0, 7800422], [0, 0, 0, 6209330], [0, 0, 0, 4618238]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩))))))

private theorem ok_bn_p35_147 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_147 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_148 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14329521], [0, 0, 0, 13531144], [0, 0, 0, 12732767], [0, 0, 0, 11934390], [0, 0, 0, 11136013]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 144009875902169441⟩), (false, ⟨false, 133723456194871624⟩), (false, ⟨false, 128580246341222715⟩), (false, ⟨false, 127937345109516601⟩), (false, ⟨false, 127776619801590072⟩), (false, ⟨false, 127736438474608440⟩), (true, ⟨false, 144009875902169441⟩), (true, ⟨false, 133723456194871624⟩), (true, ⟨false, 128580246341222715⟩), (true, ⟨false, 127937345109516601⟩), (true, ⟨false, 127776619801590072⟩), (true, ⟨false, 127736438474608440⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14758357], [0, 0, 0, 13961841], [0, 0, 0, 13165325], [0, 0, 0, 12368808], [0, 0, 0, 11572292]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)) .leafJointInward))))

private theorem ok_bn_p35_148 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 5
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_148 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_149 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward))))

private theorem ok_bn_p35_149 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_14 spec_bn_p35 5
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_149 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_150 : SlimCountTreeJ := .split 0 t_bn_p35_148 t_bn_p35_149

private theorem ok_bn_p35_150 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_150 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_13_eq pc_bn_p35_14_eq ok_bn_p35_148 ok_bn_p35_149

private def t_bn_p35_151 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 24644054], [0, 0, 0, 23548298], [0, 0, 0, 22452543], [0, 0, 0, 21356787], [0, 0, 0, 20261031]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18023023], [0, 0, 0, 17227477], [0, 0, 0, 16431931], [0, 0, 0, 15636385], [0, 0, 0, 14840839]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14747917], [0, 0, 0, 13952371], [0, 0, 0, 13156824], [0, 0, 0, 12361278], [0, 0, 0, 11565732]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17914121], [0, 0, 0, 17122494], [0, 0, 0, 16330866], [0, 0, 0, 15539239], [0, 0, 0, 14747611]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 114728520075645341⟩), (false, ⟨false, 106673436854207329⟩), (false, ⟨false, 105666551451527577⟩), (false, ⟨false, 105635086282693834⟩), (true, ⟨false, 96660998657256144⟩), (true, ⟨false, 80550832214380120⟩), (true, ⟨false, 78537061409020617⟩), (true, ⟨false, 77530176006340865⟩), (true, ⟨false, 77278454655670927⟩), (true, ⟨false, 77152593980335958⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18624933], [0, 0, 0, 17830528], [0, 0, 0, 17036123], [0, 0, 0, 16241718], [0, 0, 0, 15447313]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 114760401214558616⟩), (false, ⟨false, 106713288277848922⟩), (false, ⟨false, 106650420208030877⟩), (false, ⟨false, 106618986173121855⟩), (true, ⟨false, 96565355240516319⟩), (true, ⟨false, 80471129367096932⟩), (true, ⟨false, 78459351132919508⟩), (true, ⟨false, 78207878853647330⟩), (true, ⟨false, 78082142714011241⟩), (true, ⟨false, 78019274644193196⟩), (true, ⟨false, 77987840609284174⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18614067], [0, 0, 0, 17822020], [0, 0, 0, 17029973], [0, 0, 0, 16237927], [0, 0, 0, 15445880]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 118481315075798212⟩), (false, ⟨false, 114188128575291328⟩), (false, ⟨false, 112041535325037886⟩), (false, ⟨false, 111504887012474525⟩), (false, ⟨false, 111437805973404105⟩), (true, ⟨false, 103036476012165217⟩), (true, ⟨false, 94450103011151449⟩), (true, ⟨false, 90156916510644565⟩), (true, ⟨false, 88010323260391123⟩), (true, ⟨false, 86937026635264402⟩), (true, ⟨false, 86400378322701041⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15345284], [0, 0, 0, 14553656], [0, 0, 0, 13762029], [0, 0, 0, 12970401], [0, 0, 0, 12178774]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward))

private theorem ok_bn_p35_151 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_151 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_152 : SlimCountTreeJ := .split 1 t_bn_p35_150 t_bn_p35_151

private theorem ok_bn_p35_152 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_152 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 16000000⟩, lamU := ⟨1543161, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 16000000⟩, lamU := ⟨2057548, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_150 ok_bn_p35_151

private def t_bn_p35_153 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 138866666048520532⟩), (false, ⟨false, 133907142261073370⟩), (false, ⟨false, 132667261314211579⟩), (false, ⟨false, 132047320840780684⟩), (false, ⟨false, 131892335722422960⟩), (false, ⟨false, 131814843163244098⟩), (false, ⟨false, 131776096883654667⟩), (true, ⟨false, 138866666048520532⟩), (true, ⟨false, 133907142261073370⟩), (true, ⟨false, 132667261314211579⟩), (true, ⟨false, 132047320840780684⟩), (true, ⟨false, 131892335722422960⟩), (true, ⟨false, 131814843163244098⟩), (true, ⟨false, 131776096883654667⟩)], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_153 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_153 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_154 : SlimCountTreeJ := .split 3 t_bn_p35_152 t_bn_p35_153

private theorem ok_bn_p35_154 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_154 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_152 ok_bn_p35_153

private def t_bn_p35_155 : SlimCountTreeJ := .split 1 t_bn_p35_147 t_bn_p35_154

private theorem ok_bn_p35_155 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_155 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨514387, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 8000000⟩, lamU := ⟨1028774, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_147 ok_bn_p35_154

private def t_bn_p35_156 : SlimCountTreeJ := .split 3 t_bn_p35_146 t_bn_p35_155

private theorem ok_bn_p35_156 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_156 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_146 ok_bn_p35_155

private def t_bn_p35_157 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p35_157 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_157 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_158 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward)))) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p35_158 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_158 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_159 : SlimCountTreeJ := .split 3 t_bn_p35_157 t_bn_p35_158

private theorem ok_bn_p35_159 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_159 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_157 ok_bn_p35_158

private def t_bn_p35_160 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_160 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 8000000⟩, lamU := ⟨2057548, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_160 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_161 : SlimCountTreeJ := .split 1 t_bn_p35_159 t_bn_p35_160

private theorem ok_bn_p35_161 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_161 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 8000000⟩, lamU := ⟨2057548, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_159 ok_bn_p35_160

private def t_bn_p35_162 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 2 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15008142], [0, 0, 0, 14216514], [0, 0, 0, 13424887], [0, 0, 0, 12633259], [0, 0, 0, 11841632]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 107132718449872632⟩), (false, ⟨false, 103625190165546011⟩), (false, ⟨false, 101871426023382700⟩), (false, ⟨false, 101432984987841872⟩), (false, ⟨false, 101405582423120570⟩), (true, ⟨false, 84180678823838897⟩), (true, ⟨false, 70150565686532414⟩), (true, ⟨false, 68396801544369103⟩), (true, ⟨false, 67519919473287448⟩), (true, ⟨false, 67081478437746620⟩), (true, ⟨false, 66862257919976206⟩), (true, ⟨false, 66752647661090999⟩), (true, ⟨false, 66697842531648396⟩), (true, ⟨false, 66670439966927094⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15638521], [0, 0, 0, 14846893], [0, 0, 0, 14055266], [0, 0, 0, 13263639], [0, 0, 0, 12472011]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p35_162 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_162 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_163 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11878780], [0, 0, 0, 10295525], [0, 0, 0, 8712270], [0, 0, 0, 7129015], [0, 0, 0, 5545761]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p35_163 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_163 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_164 : SlimCountTreeJ := .split 3 t_bn_p35_162 t_bn_p35_163

private theorem ok_bn_p35_164 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_164 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_162 ok_bn_p35_163

private def t_bn_p35_165 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_165 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 8000000⟩, lamU := ⟨2057548, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_165 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_166 : SlimCountTreeJ := .split 1 t_bn_p35_164 t_bn_p35_165

private theorem ok_bn_p35_166 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_166 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1028774, 8000000⟩, lamU := ⟨1543161, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨1543161, 8000000⟩, lamU := ⟨2057548, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_164 ok_bn_p35_165

private def t_bn_p35_167 : SlimCountTreeJ := .split 3 t_bn_p35_161 t_bn_p35_166

private theorem ok_bn_p35_167 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_167 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_161 ok_bn_p35_166

private def t_bn_p35_168 : SlimCountTreeJ := .split 1 t_bn_p35_156 t_bn_p35_167

private theorem ok_bn_p35_168 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨514387, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_168 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_156 ok_bn_p35_167

private def t_bn_p35_169 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p35_169 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_169 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_170 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3128740], [0, 0, 0, 2773564], [0, 0, 0, 3568775], [0, 0, 0, 4363985], [0, 0, 0, 5159196]⟩) (.active ⟨[0, 0, 0, 296735], [0, 0, 0, 651910], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [3], 3, true⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward))

private theorem ok_bn_p35_170 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_170 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_171 : SlimCountTreeJ := .split 1 t_bn_p35_169 t_bn_p35_170

private theorem ok_bn_p35_171 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨514387, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_171 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨514387, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 4000000⟩, lamU := ⟨1028774, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_169 ok_bn_p35_170

private def t_bn_p35_172 : SlimCountTreeJ := .split 3 t_bn_p35_168 t_bn_p35_171

private theorem ok_bn_p35_172 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨514387, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_172 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨514387, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨514387, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_168 ok_bn_p35_171

private def t_bn_p35_173 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_173 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 2000000⟩, lamU := ⟨1028774, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ } t_bn_p35_173 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_174 : SlimCountTreeJ := .split 1 t_bn_p35_172 t_bn_p35_173

private theorem ok_bn_p35_174 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      spec_bn_p35.rootBoxShift t_bn_p35_174 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨514387, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨514387, 2000000⟩, lamU := ⟨1028774, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨81573, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_172 ok_bn_p35_173

private def t_bn_p35_175 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_bn_p35_175 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 6
      spec_bn_p35.rootBoxShift t_bn_p35_175 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_176 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_176 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 7
      spec_bn_p35.rootBoxShift t_bn_p35_176 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_177 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_177 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 8
      spec_bn_p35.rootBoxShift t_bn_p35_177 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_178 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_178 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 9
      spec_bn_p35.rootBoxShift t_bn_p35_178 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_179 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_179 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 10
      spec_bn_p35.rootBoxShift t_bn_p35_179 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_180 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_180 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 11
      spec_bn_p35.rootBoxShift t_bn_p35_180 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_181 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_181 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 12
      spec_bn_p35.rootBoxShift t_bn_p35_181 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_182 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_182 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 13
      spec_bn_p35.rootBoxShift t_bn_p35_182 = true := by
  prawitz_kernel_rfl

private def roots_bn_p35 : List SlimCountTreeJ :=
  [t_bn_p35_1, t_bn_p35_2, t_bn_p35_3, t_bn_p35_4, t_bn_p35_145, t_bn_p35_174, t_bn_p35_175, t_bn_p35_176, t_bn_p35_177, t_bn_p35_178, t_bn_p35_179, t_bn_p35_180, t_bn_p35_181, t_bn_p35_182]

private theorem roots_bn_p35_ok :
    checkJointCountForestFast spec_bn_p35 roots_bn_p35 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p35_eq rc0_bn_p35_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p35_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p35_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p35_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p35_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p35_145
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p35_174
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p35_175
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p35_176
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p35_177
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p35_178
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p35_179
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p35_180
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p35_181
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p35_182
    (by decide)))))))))))))))

theorem bn_p35_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p35 P H) :
    Real.sqrt (spec_bn_p35.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p35.n H - gaussianCDF (H / Real.sqrt (spec_bn_p35.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p35_ok

end BerryEsseen.Data.Finite12To14.N13

end
