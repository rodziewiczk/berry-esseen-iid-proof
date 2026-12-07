module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p36 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨36, 100⟩, pU := ⟨37, 100⟩,
    lamMax := ⟨60443, 100000⟩, d0 := ⟨6799, 31250⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨12, 5⟩,
    outer0 := ⟨51513, 100000⟩, outer1 := ⟨302739, 500000⟩,
    hMinus := ⟨452653, 250000⟩, hPlus := ⟨452653, 250000⟩,
    dCap := ⟨176573, 125000⟩,
    bCharge := ⟨50277, 1000000⟩, gCharge := ⟨6261537, 1000000⟩, hCharge := ⟨2253871, 1000000⟩,
    gapA := ⟨387699, 1000000⟩, gapB := ⟨798709, 1000000⟩,
    quads := [
    { a := ⟨false, 262047, 250000⟩, fPlus := ⟨false, 30141, 50000⟩, fMinus := ⟨false, 32067, 31250⟩, qBudget := ⟨6207, 15625⟩ },
    { a := ⟨false, 44177, 40000⟩, fPlus := ⟨false, 30141, 50000⟩, fMinus := ⟨false, 32067, 31250⟩, qBudget := ⟨457031, 1000000⟩ },
    { a := ⟨false, 524307, 500000⟩, fPlus := ⟨false, 301391, 500000⟩, fMinus := ⟨false, 513273, 500000⟩, qBudget := ⟨49689, 125000⟩ },
    { a := ⟨false, 276221, 250000⟩, fPlus := ⟨false, 301391, 500000⟩, fMinus := ⟨false, 513273, 500000⟩, qBudget := ⟨457307, 1000000⟩ },
    { a := ⟨false, 246557, 250000⟩, fPlus := ⟨false, 601911, 1000000⟩, fMinus := ⟨false, 129461, 125000⟩, qBudget := ⟨201759, 500000⟩ },
    { a := ⟨false, 259993, 250000⟩, fPlus := ⟨false, 601911, 1000000⟩, fMinus := ⟨false, 129461, 125000⟩, qBudget := ⟨231793, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 108321, 1000000⟩, ⟨false, 307221, 1000000⟩)),
    useAlloc := false }

private def sqN_bn_p36 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_bn_p36_eq :
    sqN_bn_p36 = sqrtCheckedF (DInterval.ofNat spec_bn_p36.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p36 : ProbSlabCache :=
  { n := 12, pL := ⟨36, 100⟩, pU := ⟨37, 100⟩,
    massTbl := [(⟨false, 4506987289461335⟩, ⟨false, 5444517870735016⟩), (⟨false, 31763529468584640⟩, ⟨false, 36750495627461364⟩), (⟨false, 102601242013602750⟩, ⟨false, 113696845847458632⟩), (⟨false, 200859574312343980⟩, ⟨false, 213181585963984880⟩), (⟨false, 265421580341311350⟩, ⟨false, 269807944735668735⟩), (⟨false, 242827150262100624⟩, ⟨false, 249412024701677376⟩), (⟨false, 159355317359503188⟩, ⟨false, 170893424332630692⟩), (⟨false, 76832028012617856⟩, ⟨false, 86027982317106984⟩), (⟨false, 27011259848185965⟩, ⟨false, 31577731604493525⟩), (⟨false, 6752814962046340⟩, ⟨false, 8242511953201240⟩), (⟨false, 1139537524845324⟩, ⟨false, 1452252106040274⟩), (⟨false, 116543610495540⟩, ⟨false, 155074539461736⟩), (⟨false, 5462981741978⟩, ⟨false, 7589626931328⟩)],
    cumHiTbl := [⟨false, 5444517870735016⟩, ⟨false, 42195013498196380⟩, ⟨false, 155891859345655012⟩, ⟨false, 369073445309639892⟩, ⟨false, 638881390045308627⟩, ⟨false, 881708540307410835⟩, ⟨false, 1041063857666915871⟩, ⟨false, 1117895885679534519⟩, ⟨false, 1144907145527720979⟩, ⟨false, 1151659960489767539⟩, ⟨false, 1152799498014612929⟩, ⟨false, 1152916041625108493⟩, ⟨false, 1152921504606850472⟩],
    cdfMidTbl := [⟨⟨false, 4955465345061198⟩, ⟨false, 4955465345061199⟩⟩, ⟨⟨false, 39136470402333702⟩, ⟨false, 39136470402333727⟩⟩, ⟨⟨false, 147196891902293598⟩, ⟨false, 147196891902293755⟩⟩, ⟨⟨false, 354241793988830838⟩, ⟨false, 354241793988831435⟩⟩, ⟨⟨false, 622014433104686943⟩, ⟨false, 622014433104688035⟩⟩, ⟨⟨false, 868280923252182783⟩, ⟨false, 868280923252184667⟩⟩, ⟨⟨false, 1033428136461330183⟩, ⟨false, 1033428136461332991⟩⟩, ⟨⟨false, 1114794255005318967⟩, ⟨false, 1114794255005323359⟩⟩, ⟨⟨false, 1144025193261771537⟩, ⟨false, 1144025193261776424⟩⟩, ⟨⟨false, 1151492764539885297⟩, ⟨false, 1151492764539890624⟩⟩, ⟨⟨false, 1152780479587056069⟩, ⟨false, 1152780479587061462⟩⟩, ⟨⟨false, 1152915058253403189⟩, ⟨false, 1152915058253408606⟩⟩, ⟨⟨false, 1152921504606843701⟩, ⟨false, 1152921504606849119⟩⟩] }

private theorem rc0_bn_p36_eq :
    rc0_bn_p36 = buildProbSlabCache spec_bn_p36.n
      spec_bn_p36.rootBoxShift.pL spec_bn_p36.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p36_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_1 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 0
      spec_bn_p36.rootBoxShift t_bn_p36_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_2 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 1
      spec_bn_p36.rootBoxShift t_bn_p36_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_3 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 2
      spec_bn_p36.rootBoxShift t_bn_p36_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_4 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))))

private theorem ok_bn_p36_4 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 3
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨60443, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_5 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 3
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_6 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 3
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_7 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4], 4, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_7 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 3
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_8 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], (.coupledZero 24)⟩, [], [4], 6, true⟩)) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) .leafJointInward) .leafJointInward)))

private theorem ok_bn_p36_8 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 3
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_9 : SlimCountTreeJ := .split 1 t_bn_p36_7 t_bn_p36_8

private theorem ok_bn_p36_9 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 3
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_9 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_7 ok_bn_p36_8

private def t_bn_p36_10 : SlimCountTreeJ := .split 3 t_bn_p36_6 t_bn_p36_9

private theorem ok_bn_p36_10 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 3
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_6 ok_bn_p36_9

private def t_bn_p36_11 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_11 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 3
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 800000⟩, lamU := ⟨241772, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_12 : SlimCountTreeJ := .split 1 t_bn_p36_10 t_bn_p36_11

private theorem ok_bn_p36_12 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 3
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 800000⟩, lamU := ⟨241772, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_10 ok_bn_p36_11

private def t_bn_p36_13 : SlimCountTreeJ := .split 3 t_bn_p36_5 t_bn_p36_12

private theorem ok_bn_p36_13 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 3
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_5 ok_bn_p36_12

private def t_bn_p36_14 : SlimCountTreeJ := .split 1 t_bn_p36_4 t_bn_p36_13

private theorem ok_bn_p36_14 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 3
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨60443, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨60443, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_4 ok_bn_p36_13

private def t_bn_p36_15 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_15 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 3
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 200000⟩, lamU := ⟨120886, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_16 : SlimCountTreeJ := .split 1 t_bn_p36_14 t_bn_p36_15

private theorem ok_bn_p36_16 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 3
      spec_bn_p36.rootBoxShift t_bn_p36_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨60443, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 200000⟩, lamU := ⟨120886, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_14 ok_bn_p36_15

private def t_bn_p36_17 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_bn_p36_17 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨60443, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_17 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_18 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p36_18 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_18 = true := by
  prawitz_kernel_rfl

private def pc_bn_p36_19 : ProbSlabCache :=
  { n := 12, pL := ⟨72, 200⟩, pU := ⟨73, 200⟩,
    massTbl := [(⟨false, 4955465345061198⟩, ⟨false, 5444517870735016⟩), (⟨false, 34181005057272504⟩, ⟨false, 36750495627461364⟩), (⟨false, 108060421499959896⟩, ⟨false, 113696845847458632⟩), (⟨false, 207044902086537240⟩, ⟨false, 213181585963984880⟩), (⟨false, 267772639115856105⟩, ⟨false, 269807944735668735⟩), (⟨false, 242827150262100624⟩, ⟨false, 246266490147496632⟩), (⟨false, 159355317359503188⟩, ⟨false, 165147213209148324⟩), (⟨false, 76832028012617856⟩, ⟨false, 81366118543990368⟩), (⟨false, 27011259848185965⟩, ⟨false, 29230938256453065⟩), (⟨false, 6752814962046340⟩, ⟨false, 7467571278114200⟩), (⟨false, 1139537524845324⟩, ⟨false, 1287715047170838⟩), (⟨false, 116543610495540⟩, ⟨false, 134578666347144⟩), (⟨false, 5462981741978⟩, ⟨false, 6446353440513⟩)],
    cumHiTbl := [⟨false, 5444517870735016⟩, ⟨false, 42195013498196380⟩, ⟨false, 155891859345655012⟩, ⟨false, 369073445309639892⟩, ⟨false, 638881390045308627⟩, ⟨false, 881708540307410835⟩, ⟨false, 1041063857666915871⟩, ⟨false, 1117895885679534519⟩, ⟨false, 1144907145527720979⟩, ⟨false, 1151659960489767539⟩, ⟨false, 1152799498014612929⟩, ⟨false, 1152916041625108493⟩, ⟨false, 1152921504606850472⟩],
    cdfMidTbl := [⟨⟨false, 5194718390528185⟩, ⟨false, 5194718390528186⟩⟩, ⟨⟨false, 40641032114132269⟩, ⟨false, 40641032114132282⟩⟩, ⟨⟨false, 151497640720305787⟩, ⟨false, 151497640720305866⟩⟩, ⟨⟨false, 361618009973837227⟩, ⟨false, 361618009973837526⟩⟩, ⟨⟨false, 630448482401149627⟩, ⟨false, 630448482401150421⟩⟩, ⟨⟨false, 875031500452664539⟩, ⟨false, 875031500452666917⟩⟩, ⟨⟨false, 1037287554911676283⟩, ⟨false, 1037287554911679585⟩⟩, ⟨⟨false, 1116370337757244411⟩, ⟨false, 1116370337757249297⟩⟩, ⟨⟨false, 1144475738523439141⟩, ⟨false, 1144475738523444522⟩⟩, ⟨⟨false, 1151578628477422921⟩, ⟨false, 1151578628477428522⟩⟩, ⟨⟨false, 1152790297940161315⟩, ⟨false, 1152790297940166982⟩⟩, ⟨⟨false, 1152915568579802707⟩, ⟨false, 1152915568579808398⟩⟩, ⟨⟨false, 1152921504606844538⟩, ⟨false, 1152921504606850230⟩⟩] }

private theorem pc_bn_p36_19_eq :
    pc_bn_p36_19 = buildProbSlabCache spec_bn_p36.n ⟨72, 200⟩ ⟨73, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p36_20 : ProbSlabCache :=
  { n := 12, pL := ⟨73, 200⟩, pU := ⟨74, 200⟩,
    massTbl := [(⟨false, 4506987289461335⟩, ⟨false, 4955465345061199⟩), (⟨false, 31763529468584640⟩, ⟨false, 34181005057272528⟩), (⟨false, 102601242013602750⟩, ⟨false, 108060421499960028⟩), (⟨false, 200859574312343980⟩, ⟨false, 207044902086537680⟩), (⟨false, 265421580341311350⟩, ⟨false, 267772639115856600⟩), (⟨false, 246266490147495840⟩, ⟨false, 249412024701677376⟩), (⟨false, 165147213209147400⟩, ⟨false, 170893424332630692⟩), (⟨false, 81366118543988784⟩, ⟨false, 86027982317106984⟩), (⟨false, 29230938256452570⟩, ⟨false, 31577731604493525⟩), (⟨false, 7467571278113760⟩, ⟨false, 8242511953201240⟩), (⟨false, 1287715047170772⟩, ⟨false, 1452252106040274⟩), (⟨false, 134578666347120⟩, ⟨false, 155074539461736⟩), (⟨false, 6446353440512⟩, ⟨false, 7589626931328⟩)],
    cumHiTbl := [⟨false, 4955465345061199⟩, ⟨false, 39136470402333727⟩, ⟨false, 147196891902293755⟩, ⟨false, 354241793988831435⟩, ⟨false, 622014433104688035⟩, ⟨false, 868280923252184667⟩, ⟨false, 1033428136461332991⟩, ⟨false, 1114794255005323359⟩, ⟨false, 1144025193261776424⟩, ⟨false, 1151492764539890624⟩, ⟨false, 1152780479587061462⟩, ⟨false, 1152915058253408606⟩, ⟨false, 1152921504606849119⟩],
    cdfMidTbl := [⟨⟨false, 4726352380651871⟩, ⟨false, 4726352380651873⟩⟩, ⟨⟨false, 37680050402272031⟩, ⟨false, 37680050402272057⟩⟩, ⟨⟨false, 142988607123536411⟩, ⟨false, 142988607123536569⟩⟩, ⟨⟨false, 346945890891993091⟩, ⟨false, 346945890891993469⟩⟩, ⟨⟨false, 613581747043838821⟩, ⟨false, 613581747043840189⟩⟩, ⟨⟨false, 861458242565238181⟩, ⟨false, 861458242565241133⟩⟩, ⟨⟨false, 1029485195062945561⟩, ⟨false, 1029485195062949437⟩⟩, ⟨⟨false, 1113166602235717057⟩, ⟨false, 1113166602235721725⟩⟩, ⟨⟨false, 1143554860275236272⟩, ⟨false, 1143554860275241435⟩⟩, ⟨⟨false, 1151402157476482192⟩, ⟨false, 1151402157476487575⟩⟩, ⟨⟨false, 1152770006514327790⟩, ⟨false, 1152770006514333305⟩⟩, ⟨⟨false, 1152914507993712118⟩, ⟨false, 1152914507993717657⟩⟩, ⟨⟨false, 1152921504606844363⟩, ⟨false, 1152921504606849903⟩⟩] }

private theorem pc_bn_p36_20_eq :
    pc_bn_p36_20 = buildProbSlabCache spec_bn_p36.n ⟨73, 200⟩ ⟨74, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p36_21 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p36_21 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_21 = true := by
  prawitz_kernel_rfl

private def pc_bn_p36_22 : ProbSlabCache :=
  { n := 12, pL := ⟨144, 400⟩, pU := ⟨145, 400⟩,
    massTbl := [(⟨false, 5194718390528185⟩, ⟨false, 5444517870735016⟩), (⟨false, 35446313723604084⟩, ⟨false, 36750495627461364⟩), (⟨false, 110856608606173518⟩, ⟨false, 113696845847458632⟩), (⟨false, 210120369253531440⟩, ⟨false, 213181585963984880⟩), (⟨false, 268830472427312400⟩, ⟨false, 269807944735668735⟩), (⟨false, 242827150262100624⟩, ⟨false, 244583018051516496⟩), (⟨false, 159355317359503188⟩, ⟨false, 162256054459012668⟩), (⟨false, 76832028012617856⟩, ⟨false, 79082782845569712⟩), (⟨false, 27011259848185965⟩, ⟨false, 28105400766195225⟩), (⟨false, 6752814962046340⟩, ⟨false, 7102889953984000⟩), (⟨false, 1139537524845324⟩, ⟨false, 1211669462738460⟩), (⟨false, 116543610495540⟩, ⟨false, 125270639641416⟩), (⟨false, 5462981741978⟩, ⟨false, 5936027041832⟩)],
    cumHiTbl := [⟨false, 5444517870735016⟩, ⟨false, 42195013498196380⟩, ⟨false, 155891859345655012⟩, ⟨false, 369073445309639892⟩, ⟨false, 638881390045308627⟩, ⟨false, 881708540307410835⟩, ⟨false, 1041063857666915871⟩, ⟨false, 1117895885679534519⟩, ⟨false, 1144907145527720979⟩, ⟨false, 1151659960489767539⟩, ⟨false, 1152799498014612929⟩, ⟨false, 1152916041625108493⟩, ⟨false, 1152921504606850472⟩],
    cdfMidTbl := [⟨⟨false, 5318273864345754⟩, ⟨false, 5318273864345755⟩⟩, ⟨⟨false, 41411764591451562⟩, ⟨false, 41411764591451587⟩⟩, ⟨⟨false, 153683004338486172⟩, ⟨false, 153683004338486263⟩⟩, ⟨⟨false, 365335895968577512⟩, ⟨false, 365335895968577823⟩⟩, ⟨⟨false, 634665236051682682⟩, ⟨false, 634665236051683488⟩⟩, ⟨⟨false, 878379300346062130⟩, ⟨false, 878379300346063728⟩⟩, ⟨⟨false, 1039186068796006054⟩, ⟨false, 1039186068796008576⟩⟩, ⟨⟨false, 1117139363873502046⟩, ⟨false, 1117139363873505360⟩⟩, ⟨⟨false, 1144693794251922046⟩, ⟨false, 1144693794251925855⟩⟩, ⟨⟨false, 1151619848071763906⟩, ⟨false, 1151619848071768155⟩⟩, ⟨⟨false, 1152794973054504164⟩, ⟨false, 1152794973054508545⟩⟩, ⟨⟨false, 1152915809603165228⟩, ⟨false, 1152915809603169633⟩⟩, ⟨⟨false, 1152921504606844786⟩, ⟨false, 1152921504606849192⟩⟩] }

private theorem pc_bn_p36_22_eq :
    pc_bn_p36_22 = buildProbSlabCache spec_bn_p36.n ⟨144, 400⟩ ⟨145, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p36_23 : ProbSlabCache :=
  { n := 12, pL := ⟨145, 400⟩, pU := ⟨146, 400⟩,
    massTbl := [(⟨false, 4955465345061198⟩, ⟨false, 5194718390528186⟩), (⟨false, 34181005057272504⟩, ⟨false, 35446313723604096⟩), (⟨false, 108060421499959896⟩, ⟨false, 110856608606173584⟩), (⟨false, 207044902086537240⟩, ⟨false, 210120369253531660⟩), (⟨false, 267772639115856105⟩, ⟨false, 268830472427312895⟩), (⟨false, 244583018051514912⟩, ⟨false, 246266490147496632⟩), (⟨false, 162256054459011744⟩, ⟨false, 165147213209148324⟩), (⟨false, 79082782845568128⟩, ⟨false, 81366118543990368⟩), (⟨false, 28105400766194730⟩, ⟨false, 29230938256453065⟩), (⟨false, 7102889953983780⟩, ⟨false, 7467571278114200⟩), (⟨false, 1211669462738394⟩, ⟨false, 1287715047170838⟩), (⟨false, 125270639641392⟩, ⟨false, 134578666347144⟩), (⟨false, 5936027041831⟩, ⟨false, 6446353440513⟩)],
    cumHiTbl := [⟨false, 5194718390528186⟩, ⟨false, 40641032114132282⟩, ⟨false, 151497640720305866⟩, ⟨false, 361618009973837526⟩, ⟨false, 630448482401150421⟩, ⟨false, 875031500452666917⟩, ⟨false, 1037287554911679585⟩, ⟨false, 1116370337757249297⟩, ⟨false, 1144475738523444522⟩, ⟨false, 1151578628477428522⟩, ⟨false, 1152790297940166982⟩, ⟨false, 1152915568579808398⟩, ⟨false, 1152921504606850230⟩],
    cdfMidTbl := [⟨⟨false, 5073799297333362⟩, ⟨false, 5073799297333363⟩⟩, ⟨⟨false, 39882654201632178⟩, ⟨false, 39882654201632203⟩⟩, ⟨⟨false, 149335644917408688⟩, ⟨false, 149335644917408779⟩⟩, ⟨⟨false, 357919929778515128⟩, ⟨false, 357919929778515439⟩⟩, ⟨⟨false, 626231443556136563⟩, ⟨false, 626231443556137864⟩⟩, ⟨⟨false, 871665315491029787⟩, ⟨false, 871665315491031880⟩⟩, ⟨⟨false, 1035368261506542383⟩, ⟨false, 1035368261506545400⟩⟩, ⟨⟨false, 1115588677937383223⟩, ⟨false, 1115588677937387032⟩⟩, ⟨⟨false, 1144252898444965058⟩, ⟨false, 1144252898444969362⟩⟩, ⟨⟨false, 1151536276019910398⟩, ⟨false, 1151536276019914922⟩⟩, ⟨⟨false, 1152785468283746750⟩, ⟨false, 1152785468283751406⟩⟩, ⟨⟨false, 1152915318238658822⟩, ⟨false, 1152915318238663514⟩⟩, ⟨⟨false, 1152921504606844712⟩, ⟨false, 1152921504606849405⟩⟩] }

private theorem pc_bn_p36_23_eq :
    pc_bn_p36_23 = buildProbSlabCache spec_bn_p36.n ⟨145, 400⟩ ⟨146, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p36_24 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7284577], [0, 0, 0, 6968437], [0, 0, 0, 6652298], [0, 0, 0, 6336159], [0, 0, 0, 6439937]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12596222], [0, 0, 0, 11670502], [0, 0, 0, 10744783], [0, 0, 0, 9819064], [0, 0, 0, 9457258]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7288464], [0, 0, 0, 6974001], [0, 0, 0, 6659537], [0, 0, 0, 6345073], [0, 0, 0, 6400676]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12591658], [0, 0, 0, 11670846], [0, 0, 0, 10750033], [0, 0, 0, 9829220], [0, 0, 0, 9399757]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)))))

private theorem ok_bn_p36_24 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_22 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨60443, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_24 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_25 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16457894], [0, 0, 0, 15532175], [0, 0, 0, 14606455], [0, 0, 0, 13680736], [0, 0, 0, 12755017]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16432821], [0, 0, 0, 15512008], [0, 0, 0, 14591195], [0, 0, 0, 13670382], [0, 0, 0, 12749569]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 151179926033855423⟩), (false, ⟨false, 144880762449111447⟩), (false, ⟨false, 141731180656739459⟩), (false, ⟨false, 141534331794716209⟩), (false, ⟨false, 141435907363704584⟩), (true, ⟨false, 185189182445428082⟩), (true, ⟨false, 154324318704523401⟩), (true, ⟨false, 146608102769297231⟩), (true, ⟨false, 142749994801684146⟩), (true, ⟨false, 141785467809780874⟩), (true, ⟨false, 141544336061805056⟩), (true, ⟨false, 141423770187817147⟩)], [(false, ⟨false, 141401377112883367⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 7434049], [0, 0, 0, 6987618], [0, 0, 0, 6541187], [0, 0, 0, 6094756], [0, 0, 0, 5648325]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12670626], [0, 0, 0, 11749813], [0, 0, 0, 10829000], [0, 0, 0, 9908188], [0, 0, 0, 9428262]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12749569], [0, 0, 0, 11828756], [0, 0, 0, 10907944], [0, 0, 0, 9987131], [0, 0, 0, 9456742]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p36_25 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_22 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨60443, 6400000⟩, lamU := ⟨120886, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_25 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_26 : SlimCountTreeJ := .split 1 t_bn_p36_24 t_bn_p36_25

private theorem ok_bn_p36_26 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_22 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨60443, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨60443, 6400000⟩, lamU := ⟨120886, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_24 ok_bn_p36_25

private def t_bn_p36_27 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7291454], [0, 0, 0, 6978677], [0, 0, 0, 6665901], [0, 0, 0, 6353125], [0, 0, 0, 6360765]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12585707], [0, 0, 0, 11669836], [0, 0, 0, 10753964], [0, 0, 0, 9838093], [0, 0, 0, 9341304]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7286353], [0, 0, 0, 6974693], [0, 0, 0, 6663032], [0, 0, 0, 6351372], [0, 0, 0, 6330983]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7287300], [0, 0, 0, 6976490], [0, 0, 0, 6665679], [0, 0, 0, 6354868], [0, 0, 0, 6310615]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12578379], [0, 0, 0, 11667483], [0, 0, 0, 10756586], [0, 0, 0, 9845690], [0, 0, 0, 9281914]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)))))

private theorem ok_bn_p36_27 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_23 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨60443, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_27 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_28 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16406215], [0, 0, 0, 15490344], [0, 0, 0, 14574472], [0, 0, 0, 13658600], [0, 0, 0, 12742729]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16378092], [0, 0, 0, 15467195], [0, 0, 0, 14556299], [0, 0, 0, 13645402], [0, 0, 0, 12734506]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12664230], [0, 0, 0, 11748359], [0, 0, 0, 10832487], [0, 0, 0, 9916615], [0, 0, 0, 9369788]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12742729], [0, 0, 0, 11826857], [0, 0, 0, 10910985], [0, 0, 0, 9995114], [0, 0, 0, 9398248]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12656455], [0, 0, 0, 11745558], [0, 0, 0, 10834662], [0, 0, 0, 9923765], [0, 0, 0, 9310375]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12734506], [0, 0, 0, 11823609], [0, 0, 0, 10912713], [0, 0, 0, 10001816], [0, 0, 0, 9338813]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p36_28 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_23 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨60443, 6400000⟩, lamU := ⟨120886, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_29 : SlimCountTreeJ := .split 1 t_bn_p36_27 t_bn_p36_28

private theorem ok_bn_p36_29 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_23 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨60443, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨60443, 6400000⟩, lamU := ⟨120886, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_27 ok_bn_p36_28

private def t_bn_p36_30 : SlimCountTreeJ := .split 0 t_bn_p36_26 t_bn_p36_29

private theorem ok_bn_p36_30 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_30 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_22_eq pc_bn_p36_23_eq ok_bn_p36_26 ok_bn_p36_29

private def t_bn_p36_31 : SlimCountTreeJ := .split 3 t_bn_p36_21 t_bn_p36_30

private theorem ok_bn_p36_31 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_21 ok_bn_p36_30

private def t_bn_p36_32 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))))))

private theorem ok_bn_p36_32 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_22 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_32 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_33 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))))))

private theorem ok_bn_p36_33 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_23 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_34 : SlimCountTreeJ := .split 0 t_bn_p36_32 t_bn_p36_33

private theorem ok_bn_p36_34 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_34 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_22_eq pc_bn_p36_23_eq ok_bn_p36_32 ok_bn_p36_33

private def t_bn_p36_35 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16537255], [0, 0, 0, 15611535], [0, 0, 0, 14685816], [0, 0, 0, 13760097], [0, 0, 0, 12834378]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16616591], [0, 0, 0, 15690872], [0, 0, 0, 14765152], [0, 0, 0, 13839433], [0, 0, 0, 12913714]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16511739], [0, 0, 0, 15590926], [0, 0, 0, 14670114], [0, 0, 0, 13749301], [0, 0, 0, 12828488]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16590633], [0, 0, 0, 15669821], [0, 0, 0, 14749008], [0, 0, 0, 13828195], [0, 0, 0, 12907382]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8796900], [0, 0, 0, 8166885], [0, 0, 0, 7536869], [0, 0, 0, 6906853], [0, 0, 0, 6513279]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 150632126812108817⟩), (false, ⟨false, 144355788194937616⟩), (false, ⟨false, 143571245867791215⟩), (false, ⟨false, 143178974704218015⟩), (true, ⟨false, 179310159690940965⟩), (true, ⟨false, 149425133075784137⟩), (true, ⟨false, 145689504748889533⟩), (true, ⟨false, 143821690585442231⟩), (true, ⟨false, 143354737044580405⟩), (true, ⟨false, 143237998659364948⟩), (true, ⟨false, 143179629466757220⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 13106274], [0, 0, 0, 12473995], [0, 0, 0, 11841716], [0, 0, 0, 11209438], [0, 0, 0, 10577159]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8904809], [0, 0, 0, 8274793], [0, 0, 0, 7644777], [0, 0, 0, 7014762], [0, 0, 0, 6552042]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))))

private theorem ok_bn_p36_35 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_22 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_35 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_36 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16484689], [0, 0, 0, 15568817], [0, 0, 0, 14652946], [0, 0, 0, 13737074], [0, 0, 0, 12821203]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16563139], [0, 0, 0, 15647267], [0, 0, 0, 14731396], [0, 0, 0, 13815524], [0, 0, 0, 12899653]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16456119], [0, 0, 0, 15545223], [0, 0, 0, 14634326], [0, 0, 0, 13723429], [0, 0, 0, 12812533]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16534122], [0, 0, 0, 15623226], [0, 0, 0, 14712329], [0, 0, 0, 13801433], [0, 0, 0, 12890536]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 153907126211266347⟩), (false, ⟨false, 147494329285796915⟩), (false, ⟨false, 144287930823062199⟩), (false, ⟨false, 144237830847081969⟩), (true, ⟨false, 182249671068184523⟩), (true, ⟨false, 151874725890153769⟩), (true, ⟨false, 144280989595646080⟩), (true, ⟨false, 144221663530845238⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 10494292], [0, 0, 0, 9871069], [0, 0, 0, 9247845], [0, 0, 0, 8624621], [0, 0, 0, 8001398]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8892327], [0, 0, 0, 8269104], [0, 0, 0, 7645880], [0, 0, 0, 7022657], [0, 0, 0, 6399434]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p36_36 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_23 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_36 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_37 : SlimCountTreeJ := .split 0 t_bn_p36_35 t_bn_p36_36

private theorem ok_bn_p36_37 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_37 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_22_eq pc_bn_p36_23_eq ok_bn_p36_35 ok_bn_p36_36

private def t_bn_p36_38 : SlimCountTreeJ := .split 3 t_bn_p36_34 t_bn_p36_37

private theorem ok_bn_p36_38 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_34 ok_bn_p36_37

private def t_bn_p36_39 : SlimCountTreeJ := .split 1 t_bn_p36_31 t_bn_p36_38

private theorem ok_bn_p36_39 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_31 ok_bn_p36_38

private def t_bn_p36_40 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p36_40 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_40 = true := by
  prawitz_kernel_rfl

private def pc_bn_p36_41 : ProbSlabCache :=
  { n := 12, pL := ⟨146, 400⟩, pU := ⟨147, 400⟩,
    massTbl := [(⟨false, 4726352380651872⟩, ⟨false, 4955465345061199⟩), (⟨false, 32953698021620160⟩, ⟨false, 34181005057272528⟩), (⟨false, 105308556721264380⟩, ⟨false, 108060421499960028⟩), (⟨false, 203957283768456680⟩, ⟨false, 207044902086537680⟩), (⟨false, 266635856151846225⟩, ⟨false, 267772639115856600⟩), (⟨false, 246266490147495840⟩, ⟨false, 247876495521400944⟩), (⟨false, 165147213209147400⟩, ⟨false, 168026952497708304⟩), (⟨false, 81366118543988784⟩, ⟨false, 83681407172772288⟩), (⟨false, 29230938256452570⟩, ⟨false, 30388258039519710⟩), (⟨false, 7467571278113760⟩, ⟨false, 7847297201246140⟩), (⟨false, 1287715047170772⟩, ⟨false, 1367849037845730⟩), (⟨false, 134578666347120⟩, ⟨false, 144501479384352⟩), (⟨false, 6446353440512⟩, ⟨false, 6996613132246⟩)],
    cumHiTbl := [⟨false, 4955465345061199⟩, ⟨false, 39136470402333727⟩, ⟨false, 147196891902293755⟩, ⟨false, 354241793988831435⟩, ⟨false, 622014433104688035⟩, ⟨false, 868280923252184667⟩, ⟨false, 1033428136461332991⟩, ⟨false, 1114794255005323359⟩, ⟨false, 1144025193261776424⟩, ⟨false, 1151492764539890624⟩, ⟨false, 1152780479587061462⟩, ⟨false, 1152915058253408606⟩, ⟨false, 1152921504606849119⟩],
    cdfMidTbl := [⟨⟨false, 4839666192048626⟩, ⟨false, 4839666192048628⟩⟩, ⟨⟨false, 38402321677734950⟩, ⟨false, 38402321677734976⟩⟩, ⟨⟨false, 145081255238254688⟩, ⟨false, 145081255238254780⟩⟩, ⟨⟨false, 350583737376533948⟩, ⟨false, 350583737376534260⟩⟩, ⟨⟨false, 617797763707225553⟩, ⟨false, 617797763707226360⟩⟩, ⟨⟨false, 864878504424835121⟩, ⟨false, 864878504424836720⟩⟩, ⟨⟨false, 1031467130069744897⟩, ⟨false, 1031467130069747420⟩⟩, ⟨⟨false, 1113986939560799129⟩, ⟨false, 1113986939560802444⟩⟩, ⟨⟨false, 1143792541361685194⟩, ⟨false, 1143792541361689004⟩⟩, ⟨⟨false, 1151448067399519594⟩, ⟨false, 1151448067399523624⟩⟩, ⟨⟨false, 1152775327239215098⟩, ⟨false, 1152775327239219194⟩⟩, ⟨⟨false, 1152914788287459946⟩, ⟨false, 1152914788287464066⟩⟩, ⟨⟨false, 1152921504606844519⟩, ⟨false, 1152921504606848640⟩⟩] }

private theorem pc_bn_p36_41_eq :
    pc_bn_p36_41 = buildProbSlabCache spec_bn_p36.n ⟨146, 400⟩ ⟨147, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p36_42 : ProbSlabCache :=
  { n := 12, pL := ⟨147, 400⟩, pU := ⟨148, 400⟩,
    massTbl := [(⟨false, 4506987289461335⟩, ⟨false, 4726352380651873⟩), (⟨false, 31763529468584640⟩, ⟨false, 32953698021620184⟩), (⟨false, 102601242013602750⟩, ⟨false, 105308556721264512⟩), (⟨false, 200859574312343980⟩, ⟨false, 203957283768456900⟩), (⟨false, 265421580341311350⟩, ⟨false, 266635856151846720⟩), (⟨false, 247876495521399360⟩, ⟨false, 249412024701677376⟩), (⟨false, 168026952497707380⟩, ⟨false, 170893424332630692⟩), (⟨false, 83681407172771496⟩, ⟨false, 86027982317106984⟩), (⟨false, 30388258039519215⟩, ⟨false, 31577731604493525⟩), (⟨false, 7847297201245920⟩, ⟨false, 8242511953201240⟩), (⟨false, 1367849037845598⟩, ⟨false, 1452252106040274⟩), (⟨false, 144501479384328⟩, ⟨false, 155074539461736⟩), (⟨false, 6996613132245⟩, ⟨false, 7589626931328⟩)],
    cumHiTbl := [⟨false, 4726352380651873⟩, ⟨false, 37680050402272057⟩, ⟨false, 142988607123536569⟩, ⟨false, 346945890891993469⟩, ⟨false, 613581747043840189⟩, ⟨false, 861458242565241133⟩, ⟨false, 1029485195062949437⟩, ⟨false, 1113166602235721725⟩, ⟨false, 1143554860275241435⟩, ⟨false, 1151402157476487575⟩, ⟨false, 1152770006514333305⟩, ⟨false, 1152914507993717657⟩, ⟨false, 1152921504606849903⟩],
    cdfMidTbl := [⟨⟨false, 4615475323420547⟩, ⟨false, 4615475323420549⟩⟩, ⟨⟨false, 36969500362843787⟩, ⟨false, 36969500362843813⟩⟩, ⟨⟨false, 140918818435050119⟩, ⟨false, 140918818435050211⟩⟩, ⟨⟨false, 343328381677959999⟩, ⟨false, 343328381677960531⟩⟩, ⟨⟨false, 609366693762081609⟩, ⟨false, 609366693762082636⟩⟩, ⟨⟨false, 858020324066448369⟩, ⟨false, 858020324066450188⟩⟩, ⟨⟨false, 1027482286633615485⟩, ⟨false, 1027482286633618228⟩⟩, ⟨⟨false, 1112333113718165781⟩, ⟨false, 1112333113718169316⟩⟩, ⟨⟨false, 1143312066676015326⟩, ⟨false, 1143312066676019356⟩⟩, ⟨⟨false, 1151355007157921106⟩, ⟨false, 1151355007157925356⟩⟩, ⟨⟨false, 1152764512569106560⟩, ⟨false, 1152764512569110876⟩⟩, ⟨⟨false, 1152914217014218968⟩, ⟨false, 1152914217014223296⟩⟩, ⟨⟨false, 1152921504606844077⟩, ⟨false, 1152921504606848406⟩⟩] }

private theorem pc_bn_p36_42_eq :
    pc_bn_p36_42 = buildProbSlabCache spec_bn_p36.n ⟨147, 400⟩ ⟨148, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p36_43 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7288026], [0, 0, 0, 6978068], [0, 0, 0, 6668109], [0, 0, 0, 6358151], [0, 0, 0, 6290090]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7288530], [0, 0, 0, 6979428], [0, 0, 0, 6670325], [0, 0, 0, 6361222], [0, 0, 0, 6269409]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12569685], [0, 0, 0, 11663796], [0, 0, 0, 10757908], [0, 0, 0, 9852019], [0, 0, 0, 9221602]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7288815], [0, 0, 0, 6980570], [0, 0, 0, 6672326], [0, 0, 0, 6364081], [0, 0, 0, 6248575]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7288881], [0, 0, 0, 6981497], [0, 0, 0, 6674113], [0, 0, 0, 6366729], [0, 0, 0, 6227587]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12559635], [0, 0, 0, 11658786], [0, 0, 0, 10757938], [0, 0, 0, 9857089], [0, 0, 0, 9160385]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))))

private theorem ok_bn_p36_43 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_41 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨60443, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_43 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_44 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16348466], [0, 0, 0, 15442578], [0, 0, 0, 14536689], [0, 0, 0, 13630800], [0, 0, 0, 12724912]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16317353], [0, 0, 0, 15416504], [0, 0, 0, 14515656], [0, 0, 0, 13614807], [0, 0, 0, 12713958]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12647310], [0, 0, 0, 11741422], [0, 0, 0, 10835533], [0, 0, 0, 9929645], [0, 0, 0, 9250040]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12724912], [0, 0, 0, 11819023], [0, 0, 0, 10913135], [0, 0, 0, 10007246], [0, 0, 0, 9278453]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12636809], [0, 0, 0, 11735960], [0, 0, 0, 10835111], [0, 0, 0, 9934262], [0, 0, 0, 9188796]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)))))

private theorem ok_bn_p36_44 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_41 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨60443, 6400000⟩, lamU := ⟨120886, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_44 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_45 : SlimCountTreeJ := .split 1 t_bn_p36_43 t_bn_p36_44

private theorem ok_bn_p36_45 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_41 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨60443, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨60443, 6400000⟩, lamU := ⟨120886, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_43 ok_bn_p36_44

private def t_bn_p36_46 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7288728], [0, 0, 0, 6982207], [0, 0, 0, 6675687], [0, 0, 0, 6369166], [0, 0, 0, 6206448]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7288358], [0, 0, 0, 6982703], [0, 0, 0, 6677048], [0, 0, 0, 6371394], [0, 0, 0, 6185160]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12548242], [0, 0, 0, 11652464], [0, 0, 0, 10756686], [0, 0, 0, 9860908], [0, 0, 0, 9098278]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7287771], [0, 0, 0, 6982985], [0, 0, 0, 6678199], [0, 0, 0, 6373413], [0, 0, 0, 6163722]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7286968], [0, 0, 0, 6983053], [0, 0, 0, 6679138], [0, 0, 0, 6375223], [0, 0, 0, 6142138]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12535516], [0, 0, 0, 11644839], [0, 0, 0, 10754162], [0, 0, 0, 9863485], [0, 0, 0, 9035298]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))))

private theorem ok_bn_p36_46 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_42 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨60443, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_46 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_47 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16284768], [0, 0, 0, 15388990], [0, 0, 0, 14493212], [0, 0, 0, 13597434], [0, 0, 0, 12701656]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12624961], [0, 0, 0, 11729183], [0, 0, 0, 10833405], [0, 0, 0, 9937627], [0, 0, 0, 9126662]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))))

private theorem ok_bn_p36_47 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_42 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨60443, 6400000⟩, lamU := ⟨120886, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_47 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_48 : SlimCountTreeJ := .split 1 t_bn_p36_46 t_bn_p36_47

private theorem ok_bn_p36_48 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_42 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_48 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨0, 6400000⟩, lamU := ⟨60443, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨60443, 6400000⟩, lamU := ⟨120886, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_46 ok_bn_p36_47

private def t_bn_p36_49 : SlimCountTreeJ := .split 0 t_bn_p36_45 t_bn_p36_48

private theorem ok_bn_p36_49 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_49 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_41_eq pc_bn_p36_42_eq ok_bn_p36_45 ok_bn_p36_48

private def t_bn_p36_50 : SlimCountTreeJ := .split 3 t_bn_p36_40 t_bn_p36_49

private theorem ok_bn_p36_50 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_40 ok_bn_p36_49

private def t_bn_p36_51 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))))))

private theorem ok_bn_p36_51 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_41 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_51 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_52 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))))

private theorem ok_bn_p36_52 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_42 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_52 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_53 : SlimCountTreeJ := .split 0 t_bn_p36_51 t_bn_p36_52

private theorem ok_bn_p36_53 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_53 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_41_eq pc_bn_p36_42_eq ok_bn_p36_51 ok_bn_p36_52

private def t_bn_p36_54 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16426044], [0, 0, 0, 15520155], [0, 0, 0, 14614267], [0, 0, 0, 13708378], [0, 0, 0, 12802490]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16503598], [0, 0, 0, 15597709], [0, 0, 0, 14691821], [0, 0, 0, 13785932], [0, 0, 0, 12880044]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 155832291195246054⟩), (false, ⟨false, 149339279062110801⟩), (false, ⟨false, 146092772995543175⟩), (false, ⟨false, 145686959737222221⟩), (false, ⟨false, 145484053108061744⟩), (false, ⟨false, 145382599793481506⟩), (false, ⟨false, 145331873136191387⟩), (true, ⟨false, 182249671068184523⟩), (true, ⟨false, 151874725890153769⟩), (true, ⟨false, 148077857742899924⟩), (true, ⟨false, 146179423669273002⟩), (true, ⟨false, 145704815150866271⟩), (true, ⟨false, 145467510891662906⟩), (true, ⟨false, 145348858762061223⟩)], [(false, ⟨false, 145296391721851496⟩), (true, ⟨false, 145313373200840016⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 7372558], [0, 0, 0, 6937379], [0, 0, 0, 6502201], [0, 0, 0, 6067022], [0, 0, 0, 5631844]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 3538893], [0, 0, 0, 4251273], [0, 0, 0, 4963652], [0, 0, 0, 5676031], [0, 0, 0, 6388410]⟩) (.active ⟨[0, 0, 0, 44214], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p36_54 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_41 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_54 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_55 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 157762132416563021⟩), (false, ⟨false, 151188710232539561⟩), (false, ⟨false, 147901999140527831⟩), (false, ⟨false, 147080321367524898⟩), (false, ⟨false, 146669482481023432⟩), (false, ⟨false, 146464063037772699⟩), (false, ⟨false, 146361353316147332⟩), (true, ⟨false, 182249671068184523⟩), (true, ⟨false, 151874725890153769⟩), (true, ⟨false, 148077857742899924⟩), (true, ⟨false, 147128640706086463⟩), (true, ⟨false, 146654032187679732⟩), (true, ⟨false, 146416727928476367⟩), (true, ⟨false, 146357401863675525⟩)], [(false, ⟨false, 146325620563872881⟩), (true, ⟨false, 146321670076111151⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 3305563], [0, 0, 0, 3808243], [0, 0, 0, 4310922], [0, 0, 0, 4813602], [0, 0, 0, 5316281]⟩) (.active ⟨[0, 0, 0, 280529], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 3455080], [0, 0, 0, 4167024], [0, 0, 0, 4878967], [0, 0, 0, 5590911], [0, 0, 0, 6302854]⟩) (.active ⟨[0, 0, 0, 113107], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p36_55 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_42 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_55 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_56 : SlimCountTreeJ := .split 0 t_bn_p36_54 t_bn_p36_55

private theorem ok_bn_p36_56 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_56 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_41_eq pc_bn_p36_42_eq ok_bn_p36_54 ok_bn_p36_55

private def t_bn_p36_57 : SlimCountTreeJ := .split 3 t_bn_p36_53 t_bn_p36_56

private theorem ok_bn_p36_57 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_57 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_53 ok_bn_p36_56

private def t_bn_p36_58 : SlimCountTreeJ := .split 1 t_bn_p36_50 t_bn_p36_57

private theorem ok_bn_p36_58 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_58 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨60443, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨60443, 3200000⟩, lamU := ⟨120886, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_50 ok_bn_p36_57

private def t_bn_p36_59 : SlimCountTreeJ := .split 0 t_bn_p36_39 t_bn_p36_58

private theorem ok_bn_p36_59 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_59 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_39 ok_bn_p36_58

private def t_bn_p36_60 : SlimCountTreeJ := .split 3 t_bn_p36_18 t_bn_p36_59

private theorem ok_bn_p36_60 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_60 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_18 ok_bn_p36_59

private def t_bn_p36_61 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22121394], [0, 0, 0, 20861363], [0, 0, 0, 19601331], [0, 0, 0, 18341300], [0, 0, 0, 17081269]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 150622921050759048⟩), (false, ⟨false, 125519100875632540⟩), (false, ⟨false, 112967190788069286⟩), (false, ⟨false, 106691235744287659⟩), (false, ⟨false, 103553258222396845⟩), (false, ⟨false, 103161011032160493⟩), (false, ⟨false, 103062949234601405⟩), (false, ⟨false, 103013918335821861⟩), (true, ⟨false, 171670245266364077⟩), (true, ⟨false, 145803958444901629⟩), (true, ⟨false, 132870815034170405⟩), (true, ⟨false, 126404243328804793⟩), (true, ⟨false, 126202162963012117⟩), (true, ⟨false, 126101122780115779⟩), (true, ⟨false, 126050602688667610⟩)], [(true, ⟨false, 126023850228132678⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 16690650], [0, 0, 0, 15800983], [0, 0, 0, 14911317], [0, 0, 0, 14021651], [0, 0, 0, 13131985]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 21967440], [0, 0, 0, 20720993], [0, 0, 0, 19474546], [0, 0, 0, 18228098], [0, 0, 0, 16981651]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 152545406898648454⟩), (false, ⟨false, 127121172415540378⟩), (false, ⟨false, 114409055173986340⟩), (false, ⟨false, 108052996553209321⟩), (false, ⟨false, 104874967242820812⟩), (false, ⟨false, 104477713579022248⟩), (false, ⟨false, 104428056871047427⟩), (true, ⟨false, 171610170293587823⟩), (true, ⟨false, 145713845985737248⟩), (true, ⟨false, 132765683831811961⟩), (true, ⟨false, 129528643293330639⟩), (true, ⟨false, 127910123024089978⟩), (true, ⟨false, 127505492956779812⟩), (true, ⟨false, 127303177923124729⟩)], [(true, ⟨false, 127276060991123596⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 16554230], [0, 0, 0, 15674155], [0, 0, 0, 14794080], [0, 0, 0, 13914006], [0, 0, 0, 13033931]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))))

private theorem ok_bn_p36_61 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_61 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_62 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 154472544493697140⟩), (false, ⟨false, 128727120411414283⟩), (false, ⟨false, 115854408370272855⟩), (false, ⟨false, 109418052349702141⟩), (false, ⟨false, 106199874339416784⟩), (false, ⟨false, 105797602088131114⟩), (true, ⟨false, 171551647152027398⟩), (true, ⟨false, 145626061273396610⟩), (true, ⟨false, 132663268334081216⟩), (true, ⟨false, 129422570099252367⟩), (true, ⟨false, 128612395540545155⟩), (true, ⟨false, 128511123720706753⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16414218], [0, 0, 0, 15543861], [0, 0, 0, 14673504], [0, 0, 0, 13803147], [0, 0, 0, 12932790]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 155724593381269430⟩), (false, ⟨false, 129770494484391191⟩), (false, ⟨false, 116793445035952072⟩), (false, ⟨false, 110304920311732512⟩), (false, ⟨false, 108682789130677622⟩), (false, ⟨false, 107871723540150177⟩), (false, ⟨false, 107466190744886454⟩), (false, ⟨false, 107263424347254593⟩), (false, ⟨false, 107162041148438662⟩), (false, ⟨false, 107111349549030697⟩), (true, ⟨false, 171494621115532496⟩), (true, ⟨false, 145540522218654257⟩), (true, ⟨false, 132563472770215138⟩), (true, ⟨false, 130941341589160248⟩), (true, ⟨false, 130130275998632803⟩), (true, ⟨false, 129724743203369080⟩), (true, ⟨false, 129674051603961114⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16271399], [0, 0, 0, 15410880], [0, 0, 0, 14550360], [0, 0, 0, 13689841], [0, 0, 0, 12829321]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))))

private theorem ok_bn_p36_62 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_62 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_63 : SlimCountTreeJ := .split 0 t_bn_p36_61 t_bn_p36_62

private theorem ok_bn_p36_63 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_63 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_61 ok_bn_p36_62

private def t_bn_p36_64 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p36_64 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_22 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨241772, 6400000⟩, lamU := ⟨302215, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_64 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_65 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 6, true⟩)))))

private theorem ok_bn_p36_65 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_22 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨302215, 6400000⟩, lamU := ⟨362658, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_65 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_66 : SlimCountTreeJ := .split 1 t_bn_p36_64 t_bn_p36_65

private theorem ok_bn_p36_66 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_22 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_66 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨241772, 6400000⟩, lamU := ⟨302215, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨302215, 6400000⟩, lamU := ⟨362658, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_64 ok_bn_p36_65

private def t_bn_p36_67 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20490370], [0, 0, 0, 19574499], [0, 0, 0, 18658627], [0, 0, 0, 17742755], [0, 0, 0, 16826884]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20439939], [0, 0, 0, 19529042], [0, 0, 0, 18618146], [0, 0, 0, 17707249], [0, 0, 0, 16796352]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p36_67 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_23 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨241772, 6400000⟩, lamU := ⟨302215, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_67 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_68 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20647007], [0, 0, 0, 19731135], [0, 0, 0, 18815264], [0, 0, 0, 17899392], [0, 0, 0, 16983521]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20595684], [0, 0, 0, 19684787], [0, 0, 0, 18773891], [0, 0, 0, 17862994], [0, 0, 0, 16952098]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p36_68 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_23 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨302215, 6400000⟩, lamU := ⟨362658, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_68 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_69 : SlimCountTreeJ := .split 1 t_bn_p36_67 t_bn_p36_68

private theorem ok_bn_p36_69 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_23 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_69 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨241772, 6400000⟩, lamU := ⟨302215, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨302215, 6400000⟩, lamU := ⟨362658, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_67 ok_bn_p36_68

private def t_bn_p36_70 : SlimCountTreeJ := .split 0 t_bn_p36_66 t_bn_p36_69

private theorem ok_bn_p36_70 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_70 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_22_eq pc_bn_p36_23_eq ok_bn_p36_66 ok_bn_p36_69

private def t_bn_p36_71 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 150358921792521364⟩), (false, ⟨false, 144093966717832973⟩), (true, ⟨false, 176370648313697406⟩), (true, ⟨false, 146975540261414505⟩), (true, ⟨false, 145138346008146823⟩), (true, ⟨false, 144219748881512982⟩), (true, ⟨false, 144104924240683752⟩)], [(true, ⟨false, 144069742374414053⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 13130130], [0, 0, 0, 12497851], [0, 0, 0, 11865573], [0, 0, 0, 11233294], [0, 0, 0, 10601015]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9012651], [0, 0, 0, 8382636], [0, 0, 0, 7752620], [0, 0, 0, 7122604], [0, 0, 0, 6590740]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6439631], [0, 0, 0, 5994798], [0, 0, 0, 5549964], [0, 0, 0, 5105131], [0, 0, 0, 4660299]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p36_71 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_22 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_71 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_72 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 3659722], [0, 0, 0, 4372327], [0, 0, 0, 5084933], [0, 0, 0, 5797538], [0, 0, 0, 6506057]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 2611245], [0, 0, 0, 3114392], [0, 0, 0, 3617539], [0, 0, 0, 4120686], [0, 0, 0, 4623833]⟩) (.active ⟨[0, 0, 0, 951307], [0, 0, 0, 448160], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p36_72 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_23 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_72 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_73 : SlimCountTreeJ := .split 0 t_bn_p36_71 t_bn_p36_72

private theorem ok_bn_p36_73 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_73 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_22_eq pc_bn_p36_23_eq ok_bn_p36_71 ok_bn_p36_72

private def t_bn_p36_74 : SlimCountTreeJ := .split 3 t_bn_p36_70 t_bn_p36_73

private theorem ok_bn_p36_74 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_70 ok_bn_p36_73

private def t_bn_p36_75 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 153165429069648525⟩), (false, ⟨false, 141158535279528341⟩), (false, ⟨false, 135155088384468249⟩), (false, ⟨false, 133654226660703226⟩), (false, ⟨false, 133279011229761970⟩), (false, ⟨false, 133091403514291342⟩), (true, ⟨false, 163679597868055548⟩), (true, ⟨false, 136399664890046290⟩), (true, ⟨false, 122759698401041661⟩), (true, ⟨false, 115939715156539346⟩), (true, ⟨false, 115833152918343997⟩)], [(false, ⟨false, 133061127952785950⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 18776985], [0, 0, 0, 17516954], [0, 0, 0, 16256923], [0, 0, 0, 14996891], [0, 0, 0, 13736860]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16788328], [0, 0, 0, 15528297], [0, 0, 0, 14268265], [0, 0, 0, 13008234], [0, 0, 0, 11748203]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11929686], [0, 0, 0, 11040020], [0, 0, 0, 10150353], [0, 0, 0, 9260687], [0, 0, 0, 8371021]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 155102826500390217⟩), (false, ⟨false, 142939586612438063⟩), (false, ⟨false, 136857966668461986⟩), (false, ⟨false, 135337561682467966⟩), (false, ⟨false, 134577359189470956⟩), (false, ⟨false, 134197257942972451⟩), (false, ⟨false, 134102232631347825⟩), (true, ⟨false, 163633664675487011⟩), (true, ⟨false, 136361387229572509⟩), (true, ⟨false, 122725248506615258⟩), (true, ⟨false, 119316213825875945⟩), (true, ⟨false, 117611696485506288⟩), (true, ⟨false, 116759437815321460⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 18641828], [0, 0, 0, 17395381], [0, 0, 0, 16148933], [0, 0, 0, 14902486], [0, 0, 0, 13656039]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16690689], [0, 0, 0, 15444241], [0, 0, 0, 14197794], [0, 0, 0, 12951347], [0, 0, 0, 11704900]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11859887], [0, 0, 0, 10979812], [0, 0, 0, 10099737], [0, 0, 0, 9219662], [0, 0, 0, 8339587]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12041143], [0, 0, 0, 10781112], [0, 0, 0, 9521081], [0, 0, 0, 8261050], [0, 0, 0, 7001018]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11787314], [0, 0, 0, 10527282], [0, 0, 0, 9267251], [0, 0, 0, 8007220], [0, 0, 0, 6747188]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [306322, 0, 0, 0], [1731563, 0, 0, 0], [3156804, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11995862], [0, 0, 0, 10749415], [0, 0, 0, 9502968], [0, 0, 0, 8256521], [0, 0, 0, 7010074]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11743533], [0, 0, 0, 10497086], [0, 0, 0, 9250639], [0, 0, 0, 8004192], [0, 0, 0, 6757744]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p36_75 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 3200000⟩, lamU := ⟨241772, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_75 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_76 : SlimCountTreeJ := .split 1 t_bn_p36_74 t_bn_p36_75

private theorem ok_bn_p36_76 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_76 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 3200000⟩, lamU := ⟨241772, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_74 ok_bn_p36_75

private def t_bn_p36_77 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20387861], [0, 0, 0, 19481972], [0, 0, 0, 18576083], [0, 0, 0, 17670195], [0, 0, 0, 16764306]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20334155], [0, 0, 0, 19433306], [0, 0, 0, 18532458], [0, 0, 0, 17631609], [0, 0, 0, 16730760]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p36_77 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_41 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨241772, 6400000⟩, lamU := ⟨302215, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_77 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_78 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20542709], [0, 0, 0, 19636821], [0, 0, 0, 18730932], [0, 0, 0, 17825044], [0, 0, 0, 16919155]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20488103], [0, 0, 0, 19587255], [0, 0, 0, 18686406], [0, 0, 0, 17785557], [0, 0, 0, 16884708]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p36_78 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_41 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨302215, 6400000⟩, lamU := ⟨362658, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_78 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_79 : SlimCountTreeJ := .split 1 t_bn_p36_77 t_bn_p36_78

private theorem ok_bn_p36_79 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_41 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨241772, 6400000⟩, lamU := ⟨302215, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨302215, 6400000⟩, lamU := ⟨362658, 6400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_77 ok_bn_p36_78

private def t_bn_p36_80 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20278842], [0, 0, 0, 19383064], [0, 0, 0, 18487286], [0, 0, 0, 17591509], [0, 0, 0, 16695731]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 5, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20431885], [0, 0, 0, 19536107], [0, 0, 0, 18640329], [0, 0, 0, 17744551], [0, 0, 0, 16848774]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩))))))

private theorem ok_bn_p36_80 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_42 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_80 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_81 : SlimCountTreeJ := .split 0 t_bn_p36_79 t_bn_p36_80

private theorem ok_bn_p36_81 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_81 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_41_eq pc_bn_p36_42_eq ok_bn_p36_79 ok_bn_p36_80

private def t_bn_p36_82 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 3577467], [0, 0, 0, 4289846], [0, 0, 0, 5002225], [0, 0, 0, 5714605], [0, 0, 0, 6426984]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 2553121], [0, 0, 0, 3056108], [0, 0, 0, 3559095], [0, 0, 0, 4062083], [0, 0, 0, 4565070]⟩) (.active ⟨[0, 0, 0, 994375], [0, 0, 0, 491387], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p36_82 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_41 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_82 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_83 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6, 8], 6, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 2493834], [0, 0, 0, 2996514], [0, 0, 0, 3499193], [0, 0, 0, 4001873], [0, 0, 0, 4504553]⟩) (.active ⟨[0, 0, 0, 1038988], [0, 0, 0, 536308], [0, 0, 0, 33628], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p36_83 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_42 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_83 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_84 : SlimCountTreeJ := .split 0 t_bn_p36_82 t_bn_p36_83

private theorem ok_bn_p36_84 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_84 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_41_eq pc_bn_p36_42_eq ok_bn_p36_82 ok_bn_p36_83

private def t_bn_p36_85 : SlimCountTreeJ := .split 3 t_bn_p36_81 t_bn_p36_84

private theorem ok_bn_p36_85 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_85 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_81 ok_bn_p36_84

private def t_bn_p36_86 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16588162], [0, 0, 0, 15355478], [0, 0, 0, 14122795], [0, 0, 0, 12890111], [0, 0, 0, 11657428]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11786629], [0, 0, 0, 10916272], [0, 0, 0, 10045915], [0, 0, 0, 9175558], [0, 0, 0, 8305201]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16480877], [0, 0, 0, 15262126], [0, 0, 0, 14043376], [0, 0, 0, 12824625], [0, 0, 0, 11605874]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11710002], [0, 0, 0, 10849483], [0, 0, 0, 9988964], [0, 0, 0, 9128444], [0, 0, 0, 8267925]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p36_86 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 3200000⟩, lamU := ⟨241772, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_86 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_87 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 843287], [0, 0, 0, 2268046], [0, 0, 0, 3692804], [0, 0, 0, 5117563], [0, 0, 0, 6542321]⟩) (.active ⟨[0, 0, 0, 2669183], [0, 0, 0, 1244424], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8257861], [0, 0, 0, 7387504], [0, 0, 0, 6517147], [0, 0, 0, 5646790], [0, 0, 0, 4776433]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 760910], [0, 0, 0, 2184797], [0, 0, 0, 3608684], [0, 0, 0, 5032571], [0, 0, 0, 6456458]⟩) (.active ⟨[0, 0, 0, 2737127], [0, 0, 0, 1313240], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8221120], [0, 0, 0, 7360600], [0, 0, 0, 6500081], [0, 0, 0, 5639561], [0, 0, 0, 4779042]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p36_87 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 3200000⟩, lamU := ⟨241772, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_87 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_88 : SlimCountTreeJ := .split 3 t_bn_p36_86 t_bn_p36_87

private theorem ok_bn_p36_88 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 3200000⟩, lamU := ⟨241772, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_88 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 3200000⟩, lamU := ⟨241772, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 3200000⟩, lamU := ⟨241772, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_86 ok_bn_p36_87

private def t_bn_p36_89 : SlimCountTreeJ := .split 1 t_bn_p36_85 t_bn_p36_88

private theorem ok_bn_p36_89 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_89 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 3200000⟩, lamU := ⟨241772, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_85 ok_bn_p36_88

private def t_bn_p36_90 : SlimCountTreeJ := .split 0 t_bn_p36_76 t_bn_p36_89

private theorem ok_bn_p36_90 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_90 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_76 ok_bn_p36_89

private def t_bn_p36_91 : SlimCountTreeJ := .split 3 t_bn_p36_63 t_bn_p36_90

private theorem ok_bn_p36_91 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_91 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_63 ok_bn_p36_90

private def t_bn_p36_92 : SlimCountTreeJ := .split 1 t_bn_p36_60 t_bn_p36_91

private theorem ok_bn_p36_92 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨60443, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_92 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_60 ok_bn_p36_91

private def t_bn_p36_93 : SlimCountTreeJ := .split 3 t_bn_p36_17 t_bn_p36_92

private theorem ok_bn_p36_93 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨60443, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_93 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨60443, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨60443, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_17 ok_bn_p36_92

private def t_bn_p36_94 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p36_94 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_94 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_95 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) .leafJointInward))

private theorem ok_bn_p36_95 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_95 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_96 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p36_96 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_96 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_97 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 113516470029628902⟩), (false, ⟨false, 103210106359788878⟩), (false, ⟨false, 100633515442328872⟩), (false, ⟨false, 99345219983598869⟩), (false, ⟨false, 98701072254233867⟩), (false, ⟨false, 98620553788063241⟩), (false, ⟨false, 98580294554977928⟩), (true, ⟨false, 82450909358720189⟩), (true, ⟨false, 61838182019040141⟩), (true, ⟨false, 51531818349200117⟩), (true, ⟨false, 51209744484517616⟩), (true, ⟨false, 51129226018346990⟩), (true, ⟨false, 51088966785261677⟩)], [(false, ⟨false, 98563811465650762⟩)], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 113516470029628902⟩), (false, ⟨false, 103210106359788878⟩), (false, ⟨false, 100633515442328872⟩), (false, ⟨false, 99345219983598869⟩), (false, ⟨false, 98701072254233867⟩), (false, ⟨false, 98620553788063241⟩), (false, ⟨false, 98580294554977928⟩), (true, ⟨false, 82450909358720189⟩), (true, ⟨false, 61838182019040141⟩), (true, ⟨false, 51531818349200117⟩), (true, ⟨false, 51209744484517616⟩), (true, ⟨false, 51129226018346990⟩), (true, ⟨false, 51088966785261677⟩)], [(false, ⟨false, 98563811465650762⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 18116111], [0, 0, 0, 17470191], [0, 0, 0, 16824271], [0, 0, 0, 16178351], [0, 0, 0, 15532431]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 113620710774421535⟩), (false, ⟨false, 103327377197680590⟩), (false, ⟨false, 100754043803495354⟩), (false, ⟨false, 99467377106402736⟩), (false, ⟨false, 99427168772118591⟩), (true, ⟨false, 82346668613927556⟩), (true, ⟨false, 61760001460445667⟩), (true, ⟨false, 56613334672075194⟩), (true, ⟨false, 54040001277889958⟩), (true, ⟨false, 52753334580797340⟩), (true, ⟨false, 52110001232251031⟩), (true, ⟨false, 51788334557977876⟩), (true, ⟨false, 51707917889409587⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17957794], [0, 0, 0, 17318837], [0, 0, 0, 16679881], [0, 0, 0, 16040924], [0, 0, 0, 15401968]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_97 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_97 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_98 : SlimCountTreeJ := .split 1 t_bn_p36_96 t_bn_p36_97

private theorem ok_bn_p36_98 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_98 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_96 ok_bn_p36_97

private def t_bn_p36_99 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_99 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_99 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_100 : SlimCountTreeJ := .split 2 t_bn_p36_98 t_bn_p36_99

private theorem ok_bn_p36_100 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_100 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_98 ok_bn_p36_99

private def t_bn_p36_101 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p36_101 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_101 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_102 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 113726777736500964⟩), (false, ⟨false, 103446702530019948⟩), (false, ⟨false, 100876683728399694⟩), (false, ⟨false, 100234179027994630⟩), (true, ⟨false, 82240601651848126⟩), (true, ⟨false, 61680451238886094⟩), (true, ⟨false, 56540413635645586⟩), (true, ⟨false, 53970394834025332⟩), (true, ⟨false, 52685385433215205⟩), (true, ⟨false, 52364133083012673⟩), (true, ⟨false, 52283819995462040⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17796126], [0, 0, 0, 17164225], [0, 0, 0, 16532324], [0, 0, 0, 15900424], [0, 0, 0, 15268523]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 113834704543433082⟩), (false, ⟨false, 103568120187818580⟩), (false, ⟨false, 101001474098914954⟩), (true, ⟨false, 82132674844916009⟩), (true, ⟨false, 61599506133687006⟩), (true, ⟨false, 56466213955879755⟩), (true, ⟨false, 53899567866976130⟩), (true, ⟨false, 53257906344750223⟩), (true, ⟨false, 52937075583637270⟩), (true, ⟨false, 52856867893359031⟩), (true, ⟨false, 52816764048219912⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17631241], [0, 0, 0, 17006482], [0, 0, 0, 16381724], [0, 0, 0, 15756965], [0, 0, 0, 15132206]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 100886087051372662⟩), (false, ⟨false, 80963299578728285⟩), (false, ⟨false, 78472951144647737⟩), (false, ⟨false, 77227776927607463⟩), (false, ⟨false, 76605189819087326⟩), (false, ⟨false, 76566278124804817⟩), (true, ⟨false, 95081292336976429⟩), (true, ⟨false, 75158504864332052⟩), (true, ⟨false, 65197111128009863⟩), (true, ⟨false, 64574524019489726⟩), (true, ⟨false, 64263230465229657⟩), (true, ⟨false, 64107583688099623⟩), (true, ⟨false, 64029760299534606⟩), (true, ⟨false, 63990848605252097⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17515297], [0, 0, 0, 16890539], [0, 0, 0, 16265780], [0, 0, 0, 15641022], [0, 0, 0, 15016263]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))))

private theorem ok_bn_p36_102 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_102 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_103 : SlimCountTreeJ := .split 1 t_bn_p36_101 t_bn_p36_102

private theorem ok_bn_p36_103 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_103 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_101 ok_bn_p36_102

private def t_bn_p36_104 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_104 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_104 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_105 : SlimCountTreeJ := .split 2 t_bn_p36_103 t_bn_p36_104

private theorem ok_bn_p36_105 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_105 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_103 ok_bn_p36_104

private def t_bn_p36_106 : SlimCountTreeJ := .split 0 t_bn_p36_100 t_bn_p36_105

private theorem ok_bn_p36_106 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_106 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_100 ok_bn_p36_105

private def t_bn_p36_107 : SlimCountTreeJ := .split 3 t_bn_p36_95 t_bn_p36_106

private theorem ok_bn_p36_107 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_107 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_95 ok_bn_p36_106

private def t_bn_p36_108 : SlimCountTreeJ := .split 1 t_bn_p36_94 t_bn_p36_107

private theorem ok_bn_p36_108 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_108 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_94 ok_bn_p36_107

private def t_bn_p36_109 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) .leafJointInward) (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p36_109 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_109 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_110 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 153370266310748953⟩), (false, ⟨false, 129821038144384150⟩), (false, ⟨false, 129085124764185249⟩), (false, ⟨false, 128901146419135524⟩), (true, ⟨false, 155556429820303070⟩), (true, ⟨false, 129630358183585891⟩), (true, ⟨false, 116667322365227302⟩), (true, ⟨false, 110185804456048007⟩), (true, ⟨false, 106945045501458360⟩), (true, ⟨false, 106539950632134654⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 24018662], [0, 0, 0, 22758630], [0, 0, 0, 21498599], [0, 0, 0, 20238568], [0, 0, 0, 18978536]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 153466803836571364⟩), (false, ⟨false, 130146463281257005⟩), (false, ⟨false, 127231420711842710⟩), (true, ⟨false, 151514521048965705⟩), (true, ⟨false, 126262100874138087⟩), (true, ⟨false, 113635890786724278⟩), (true, ⟨false, 107322785743017374⟩), (true, ⟨false, 104166233221163922⟩), (true, ⟨false, 102587956960237196⟩), (true, ⟨false, 102489314693929275⟩), (true, ⟨false, 102439993560775315⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 24129337], [0, 0, 0, 22869306], [0, 0, 0, 21609274], [0, 0, 0, 20349243], [0, 0, 0, 19089212]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 155313492546464296⟩), (false, ⟨false, 131453955272582841⟩), (false, ⟨false, 129962734192965250⟩), (false, ⟨false, 129916133534227200⟩), (true, ⟨false, 155495401127341494⟩), (true, ⟨false, 129579500939451245⟩), (true, ⟨false, 116621550845506120⟩), (true, ⟨false, 110142575798533558⟩), (true, ⟨false, 108522832036790417⟩), (true, ⟨false, 107712960155918847⟩), (true, ⟨false, 107510492185700954⟩), (true, ⟨false, 107459875193146481⟩)], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 155412888249722001⟩), (false, ⟨false, 131783403998613064⟩), (false, ⟨false, 128829718467224447⟩), (false, ⟨false, 128460507775800869⟩), (false, ⟨false, 128275902430089080⟩), (false, ⟨false, 128229751093661133⟩), (true, ⟨false, 151446104370178326⟩), (true, ⟨false, 126205086975148605⟩), (true, ⟨false, 113584578277633744⟩), (true, ⟨false, 107274323928876314⟩), (true, ⟨false, 104119196754497599⟩), (true, ⟨false, 103330414960902920⟩)], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 100499524730802391⟩), (false, ⟨false, 99714372193842997⟩), (false, ⟨false, 99321795925363300⟩), (true, ⟨false, 169233708040896365⟩), (true, ⟨false, 144108826858195767⟩), (true, ⟨false, 131546386266845468⟩), (true, ⟨false, 125265165971170318⟩), (true, ⟨false, 125068877836930469⟩)], [(true, ⟨false, 125042856241009512⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 16608738], [0, 0, 0, 15728664], [0, 0, 0, 14848589], [0, 0, 0, 13968514], [0, 0, 0, 13088439]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_110 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_110 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_111 : SlimCountTreeJ := .split 3 t_bn_p36_109 t_bn_p36_110

private theorem ok_bn_p36_111 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_111 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_109 ok_bn_p36_110

private def t_bn_p36_112 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p36_112 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_22 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_112 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_113 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))) .leafJointInward)

private theorem ok_bn_p36_113 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_23 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_113 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_114 : SlimCountTreeJ := .split 0 t_bn_p36_112 t_bn_p36_113

private theorem ok_bn_p36_114 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_114 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_22_eq pc_bn_p36_23_eq ok_bn_p36_112 ok_bn_p36_113

private def t_bn_p36_115 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 153561677049549313⟩), (false, ⟨false, 130469092910939977⟩), (false, ⟨false, 127582519893613810⟩), (false, ⟨false, 126139233384950726⟩), (false, ⟨false, 125778411757784955⟩), (false, ⟨false, 125598000944202069⟩), (false, ⟨false, 125552898240806347⟩), (true, ⟨false, 147478950886816081⟩), (true, ⟨false, 122899125739013401⟩), (true, ⟨false, 110609213165112061⟩), (true, ⟨false, 104464256878161391⟩), (true, ⟨false, 101391778734686056⟩), (true, ⟨false, 99855539662948388⟩), (true, ⟨false, 99087420127079554⟩), (true, ⟨false, 98703360359145137⟩), (true, ⟨false, 98511330475177929⟩), (true, ⟨false, 98415315533194325⟩)], [(false, ⟨false, 125525909294023409⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 17114092], [0, 0, 0, 16224425], [0, 0, 0, 15334759], [0, 0, 0, 14445093], [0, 0, 0, 13555427]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.split 0 (.slim (.leaf ⟨⟨[(false, ⟨false, 152579249612969312⟩), (false, ⟨false, 129896049949130355⟩), (false, ⟨false, 124225250033170615⟩), (false, ⟨false, 123516400043675647⟩), (false, ⟨false, 123161975048928163⟩), (false, ⟨false, 122984762551554421⟩), (false, ⟨false, 122896156302867550⟩), (true, ⟨false, 95622686633693877⟩), (true, ⟨false, 94128582155042410⟩), (true, ⟨false, 93755056035379543⟩), (true, ⟨false, 93568292975548109⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17233225], [0, 0, 0, 16786794], [0, 0, 0, 16340363], [0, 0, 0, 15893932], [0, 0, 0, 15447501]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[(false, ⟨false, 153654907140731969⟩), (false, ⟨false, 130788960300395061⟩), (false, ⟨false, 125072473590310834⟩), (false, ⟨false, 124357912751550305⟩), (false, ⟨false, 124000632332170041⟩), (false, ⟨false, 123821992122479909⟩), (false, ⟨false, 123777332070057376⟩), (true, ⟨false, 95633099399306401⟩), (true, ⟨false, 94885965810249319⟩), (true, ⟨false, 94512399015720778⟩), (true, ⟨false, 94419007317088643⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15411533], [0, 0, 0, 14966700], [0, 0, 0, 14521867], [0, 0, 0, 14077034], [0, 0, 0, 13632201]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_115 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_22 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_115 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_116 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 155510600557919818⟩), (false, ⟨false, 132110029899718775⟩), (false, ⟨false, 129184958567443644⟩), (false, ⟨false, 127722422901306079⟩), (false, ⟨false, 126991155068237296⟩), (false, ⟨false, 126625521151702905⟩), (false, ⟨false, 126534112672569307⟩), (false, ⟨false, 126488408433002508⟩), (true, ⟨false, 147403197593700883⟩), (true, ⟨false, 122835997994750736⟩), (true, ⟨false, 110552398195275662⟩), (true, ⟨false, 104410598295538125⟩), (true, ⟨false, 101339698345669357⟩), (true, ⟨false, 99804248370734973⟩), (true, ⟨false, 99420385877001377⟩), (true, ⟨false, 99324420253567978⟩), (true, ⟨false, 99276437441851278⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16977767], [0, 0, 0, 16097692], [0, 0, 0, 15217618], [0, 0, 0, 14337543], [0, 0, 0, 13457468]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22537430], [0, 0, 0, 21911878], [0, 0, 0, 21286325], [0, 0, 0, 20660772], [0, 0, 0, 20035220]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22457358], [0, 0, 0, 21835203], [0, 0, 0, 21213049], [0, 0, 0, 20590894], [0, 0, 0, 19968740]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 155606650878661057⟩), (false, ⟨false, 132433866556954316⟩), (false, ⟨false, 126640670476527630⟩), (false, ⟨false, 125192371456420958⟩), (false, ⟨false, 124830296701394290⟩), (false, ⟨false, 124739778012637623⟩), (true, ⟨false, 95577739974451357⟩), (true, ⟨false, 95391064701063756⟩), (true, ⟨false, 95297727064369956⟩), (true, ⟨false, 95251058246023056⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15293880], [0, 0, 0, 14853843], [0, 0, 0, 14413806], [0, 0, 0, 13973768], [0, 0, 0, 13533731]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_116 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_23 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_116 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_117 : SlimCountTreeJ := .split 0 t_bn_p36_115 t_bn_p36_116

private theorem ok_bn_p36_117 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_117 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_22_eq pc_bn_p36_23_eq ok_bn_p36_115 ok_bn_p36_116

private def t_bn_p36_118 : SlimCountTreeJ := .split 3 t_bn_p36_114 t_bn_p36_117

private theorem ok_bn_p36_118 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_118 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_114 ok_bn_p36_117

private def t_bn_p36_119 : SlimCountTreeJ := .split 1 t_bn_p36_111 t_bn_p36_118

private theorem ok_bn_p36_119 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_119 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_111 ok_bn_p36_118

private def t_bn_p36_120 : SlimCountTreeJ :=
  (.split 3 (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 157261723209895373⟩), (false, ⟨false, 133091283782110076⟩), (false, ⟨false, 131580631317873495⟩), (false, ⟨false, 131202968201814349⟩), (false, ⟨false, 131014136643784776⟩), (false, ⟨false, 130919720864769990⟩), (false, ⟨false, 130872512975262597⟩), (true, ⟨false, 155433287822335475⟩), (true, ⟨false, 129527739851946229⟩), (true, ⟨false, 116574965866751606⟩), (true, ⟨false, 110098578874154294⟩), (true, ⟨false, 108479482126004966⟩), (true, ⟨false, 108277095032486300⟩)], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 157364011206496268⟩), (false, ⟨false, 133424813142641248⟩), (false, ⟨false, 130432413384659370⟩), (false, ⟨false, 129684313445163900⟩), (false, ⟨false, 129310263475416165⟩), (false, ⟨false, 129216750982979231⟩), (false, ⟨false, 129169994736760764⟩), (true, ⟨false, 151376474309955001⟩), (true, ⟨false, 126147061924962501⟩), (true, ⟨false, 113532355732466251⟩), (true, ⟨false, 107225002636218126⟩), (true, ⟨false, 105648164362156094⟩), (true, ⟨false, 104859745225125078⟩), (true, ⟨false, 104465535656609570⟩), (true, ⟨false, 104268430872351816⟩), (true, ⟨false, 104169878480222939⟩)], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 150948771488316286⟩), (false, ⟨false, 125790642906930238⟩), (false, ⟨false, 113211578616237214⟩), (false, ⟨false, 106922046470890702⟩), (false, ⟨false, 103777280398217446⟩), (false, ⟨false, 102204897361880818⟩), (false, ⟨false, 101418705843712504⟩), (false, ⟨false, 101025610084628347⟩), (false, ⟨false, 100829062205086269⟩), (false, ⟨false, 100730788265315230⟩), (true, ⟨false, 169167213243525465⟩), (true, ⟨false, 144009084662139417⟩), (true, ⟨false, 131430020371446393⟩), (true, ⟨false, 128285254298773137⟩), (true, ⟨false, 126712871262436509⟩), (true, ⟨false, 126319775503352352⟩), (true, ⟨false, 126270638533466832⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16468174], [0, 0, 0, 15597818], [0, 0, 0, 14727461], [0, 0, 0, 13857104], [0, 0, 0, 12986747]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward)) (.slim (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 159214945090061833⟩), (false, ⟨false, 134733017133194376⟩), (false, ⟨false, 133202896635890159⟩), (false, ⟨false, 132437836387238051⟩), (false, ⟨false, 132055306262911997⟩), (false, ⟨false, 131864041200748970⟩), (false, ⟨false, 131816224935208213⟩), (true, ⟨false, 155370069793080352⟩), (true, ⟨false, 129475058160900293⟩), (true, ⟨false, 116527552344810264⟩), (true, ⟨false, 110053799436765249⟩), (true, ⟨false, 109244580323259622⟩), (true, ⟨false, 109143427934071418⟩), (true, ⟨false, 109092851739477316⟩)], [(false, ⟨false, 131787051876715451⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 159320160387488436⟩), (false, ⟨false, 135070685442114173⟩), (false, ⟨false, 132039501073942390⟩), (false, ⟨false, 130523908889856498⟩), (false, ⟨false, 130145010843835025⟩), (false, ⟨false, 130097648588082340⟩), (true, ⟨false, 151305608391047469⟩), (true, ⟨false, 126088006992539557⟩), (true, ⟨false, 113479206293285601⟩), (true, ⟨false, 107174805943658623⟩), (true, ⟨false, 105598705856251878⟩), (true, ⟨false, 105204680834400192⟩), (true, ⟨false, 105007668323474349⟩), (true, ⟨false, 104958415195742888⟩)], [(false, ⟨false, 130069261298562603⟩)], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 151143165142083102⟩), (false, ⟨false, 125952637618402585⟩), (false, ⟨false, 113357373856562326⟩), (false, ⟨false, 107059741975642197⟩), (false, ⟨false, 103910926035182132⟩), (false, ⟨false, 102336518064952100⟩), (false, ⟨false, 102139717068673346⟩), (true, ⟨false, 169102415358936527⟩), (true, ⟨false, 143911887835256010⟩), (true, ⟨false, 131316624073415751⟩), (true, ⟨false, 128167808132955686⟩), (true, ⟨false, 127774206140398178⟩), (true, ⟨false, 127577405144119424⟩), (true, ⟨false, 127479004645980047⟩)], [(true, ⟨false, 127452266424683873⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 16324486], [0, 0, 0, 15463966], [0, 0, 0, 14603447], [0, 0, 0, 13742928], [0, 0, 0, 12882408]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 97715469539868368⟩), (false, ⟨false, 97333768486978257⟩), (false, ⟨false, 97238343223755729⟩), (false, ⟨false, 97190630592144465⟩), (true, ⟨false, 166706387133371965⟩), (true, ⟨false, 142277519748404873⟩), (true, ⟨false, 130063086055921327⟩), (true, ⟨false, 127009477632800440⟩), (true, ⟨false, 125482673421239997⟩), (true, ⟨false, 125291822894794941⟩), (true, ⟨false, 125244110263183677⟩)], [(true, ⟨false, 125218448415664239⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 14656634], [0, 0, 0, 14226374], [0, 0, 0, 13796115], [0, 0, 0, 13365855], [0, 0, 0, 12935595]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))))))

private theorem ok_bn_p36_120 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_120 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_121 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))) .leafJointInward)

private theorem ok_bn_p36_121 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_41 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_121 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_122 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))) .leafJointInward)

private theorem ok_bn_p36_122 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_42 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_122 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_123 : SlimCountTreeJ := .split 0 t_bn_p36_121 t_bn_p36_122

private theorem ok_bn_p36_123 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_123 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_41_eq pc_bn_p36_42_eq ok_bn_p36_121 ok_bn_p36_122

private def t_bn_p36_124 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 157464596297058886⟩), (false, ⟨false, 133755491684625942⟩), (false, ⟨false, 127828215531517706⟩), (false, ⟨false, 127457760771948441⟩), (true, ⟨false, 147326103583390135⟩), (true, ⟨false, 122771752986158446⟩), (true, ⟨false, 110494577687542601⟩), (true, ⟨false, 104355990038234679⟩), (true, ⟨false, 101286696213580718⟩), (true, ⟨false, 100519372757417227⟩), (true, ⟨false, 100135711029335482⟩), (true, ⟨false, 100087753313325263⟩)], [(false, ⟨false, 127430356525818195⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 16838084], [0, 0, 0, 15967727], [0, 0, 0, 15097370], [0, 0, 0, 14227013], [0, 0, 0, 13356656]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22375857], [0, 0, 0, 21757122], [0, 0, 0, 21138388], [0, 0, 0, 20519654], [0, 0, 0, 19900920]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22292947], [0, 0, 0, 21677656], [0, 0, 0, 21062364], [0, 0, 0, 20447072], [0, 0, 0, 19831780]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 157563500112768768⟩), (false, ⟨false, 134083353314052305⟩), (false, ⟨false, 128213316614373189⟩), (false, ⟨false, 126745807439453410⟩), (false, ⟨false, 126012052851993520⟩), (false, ⟨false, 125828614205128547⟩), (false, ⟨false, 125736894881696061⟩), (false, ⟨false, 125691035219979818⟩), (true, ⟨false, 143282104182639999⟩), (true, ⟨false, 119401753485533332⟩), (true, ⟨false, 107461578136979999⟩), (true, ⟨false, 101491490462703332⟩), (true, ⟨false, 98506446625564999⟩), (true, ⟨false, 97013924706995832⟩), (true, ⟨false, 96267663747711249⟩), (true, ⟨false, 96081098507890103⟩), (true, ⟨false, 96034457197934816⟩)], [(false, ⟨false, 125664421837191851⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 15173091], [0, 0, 0, 14737912], [0, 0, 0, 14302734], [0, 0, 0, 13867556], [0, 0, 0, 13432377]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_124 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_41 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_124 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_125 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 159423652827834615⟩), (false, ⟨false, 135405474246618222⟩), (false, ⟨false, 129400929601314123⟩), (false, ⟨false, 128650361520651110⟩), (false, ⟨false, 128462719500485357⟩), (false, ⟨false, 128368898490402480⟩), (false, ⟨false, 128321987985361042⟩), (true, ⟨false, 147247644044833860⟩), (true, ⟨false, 122706370037361550⟩), (true, ⟨false, 110435733033625395⟩), (true, ⟨false, 104300414531757317⟩), (true, ⟨false, 101232755280823278⟩), (true, ⟨false, 100849297874456523⟩)], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22208653], [0, 0, 0, 21596825], [0, 0, 0, 20984996], [0, 0, 0, 20373168], [0, 0, 0, 19761340]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22122995], [0, 0, 0, 21514650], [0, 0, 0, 20906306], [0, 0, 0, 20297962], [0, 0, 0, 19689618]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 159525444273082808⟩), (false, ⟨false, 135737417788742730⟩), (false, ⟨false, 129790411167657710⟩), (false, ⟨false, 126816907857115200⟩), (false, ⟨false, 126631063900206293⟩), (false, ⟨false, 126584602910979066⟩), (true, ⟨false, 143196104647710737⟩), (true, ⟨false, 119330087206425614⟩), (true, ⟨false, 107397078485783052⟩), (true, ⟨false, 101430574125461771⟩), (true, ⟨false, 98447321945301131⟩), (true, ⟨false, 96955695855220811⟩), (true, ⟨false, 96769242593960771⟩)], [(false, ⟨false, 126557799366656815⟩)], (.coupledZero 12)⟩, [], [4], 4, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_125 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_42 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_125 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_126 : SlimCountTreeJ := .split 0 t_bn_p36_124 t_bn_p36_125

private theorem ok_bn_p36_126 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_126 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_41_eq pc_bn_p36_42_eq ok_bn_p36_124 ok_bn_p36_125

private def t_bn_p36_127 : SlimCountTreeJ := .split 3 t_bn_p36_123 t_bn_p36_126

private theorem ok_bn_p36_127 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_127 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_123 ok_bn_p36_126

private def t_bn_p36_128 : SlimCountTreeJ := .split 1 t_bn_p36_120 t_bn_p36_127

private theorem ok_bn_p36_128 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_128 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_120 ok_bn_p36_127

private def t_bn_p36_129 : SlimCountTreeJ := .split 0 t_bn_p36_119 t_bn_p36_128

private theorem ok_bn_p36_129 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_129 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_119 ok_bn_p36_128

private def t_bn_p36_130 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 153361488761427855⟩), (false, ⟨false, 129807871820402502⟩), (true, ⟨false, 155582762468266365⟩), (true, ⟨false, 129652302056888637⟩), (true, ⟨false, 116687071851199773⟩), (true, ⟨false, 110204456748355341⟩), (true, ⟨false, 108583802972644233⟩), (true, ⟨false, 107773476084788679⟩), (true, ⟨false, 107570894362824790⟩), (true, ⟨false, 107469603501842846⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 19001261], [0, 0, 0, 17741230], [0, 0, 0, 16481199], [0, 0, 0, 15221167], [0, 0, 0, 13961136]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12176588], [0, 0, 0, 11296513], [0, 0, 0, 10416438], [0, 0, 0, 9536363], [0, 0, 0, 8656288]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11934989], [0, 0, 0, 11054914], [0, 0, 0, 10174839], [0, 0, 0, 9294764], [0, 0, 0, 8414689]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8623154], [0, 0, 0, 7733488], [0, 0, 0, 6843821], [0, 0, 0, 5954155], [0, 0, 0, 5064489]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 702120], [0, 0, 0, 1708413], [0, 0, 0, 2714707], [0, 0, 0, 3721001], [0, 0, 0, 4727295]⟩) (.active ⟨[0, 0, 0, 2790466], [0, 0, 0, 1784172], [0, 0, 0, 777878], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6129014], [0, 0, 0, 5490058], [0, 0, 0, 4851101], [0, 0, 0, 4212145], [0, 0, 0, 3573189]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p36_130 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_130 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_131 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 153561677049549313⟩), (false, ⟨false, 130469092910939977⟩), (false, ⟨false, 127582519893613810⟩), (false, ⟨false, 126139233384950726⟩), (false, ⟨false, 125778411757784955⟩), (false, ⟨false, 125598000944202069⟩), (false, ⟨false, 125552898240806347⟩), (true, ⟨false, 147478950886816081⟩), (true, ⟨false, 122899125739013401⟩), (true, ⟨false, 110609213165112061⟩), (true, ⟨false, 104464256878161391⟩), (true, ⟨false, 101391778734686056⟩), (true, ⟨false, 99855539662948388⟩), (true, ⟨false, 99087420127079554⟩), (true, ⟨false, 98703360359145137⟩), (true, ⟨false, 98511330475177929⟩), (true, ⟨false, 98415315533194325⟩)], [(false, ⟨false, 125525909294023409⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 19198506], [0, 0, 0, 17938475], [0, 0, 0, 16678444], [0, 0, 0, 15418412], [0, 0, 0, 14158381]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 153654907140731969⟩), (false, ⟨false, 130788960300395061⟩), (false, ⟨false, 125072473590310834⟩), (false, ⟨false, 124357912751550305⟩), (false, ⟨false, 124000632332170041⟩), (false, ⟨false, 123821992122479909⟩), (false, ⟨false, 123777332070057376⟩), (true, ⟨false, 95633099399306401⟩), (true, ⟨false, 94885965810249319⟩), (true, ⟨false, 94512399015720778⟩), (true, ⟨false, 94419007317088643⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 19307241], [0, 0, 0, 18047210], [0, 0, 0, 16787178], [0, 0, 0, 15527147], [0, 0, 0, 14267116]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 155510600557919818⟩), (false, ⟨false, 132110029899718775⟩), (false, ⟨false, 129184958567443644⟩), (false, ⟨false, 127722422901306079⟩), (false, ⟨false, 126991155068237296⟩), (false, ⟨false, 126625521151702905⟩), (false, ⟨false, 126534112672569307⟩), (false, ⟨false, 126488408433002508⟩), (true, ⟨false, 147403197593700883⟩), (true, ⟨false, 122835997994750736⟩), (true, ⟨false, 110552398195275662⟩), (true, ⟨false, 104410598295538125⟩), (true, ⟨false, 101339698345669357⟩), (true, ⟨false, 99804248370734973⟩), (true, ⟨false, 99420385877001377⟩), (true, ⟨false, 99324420253567978⟩), (true, ⟨false, 99276437441851278⟩)], [], (.coupledZero 12)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 155606650878661057⟩), (false, ⟨false, 132433866556954316⟩), (false, ⟨false, 126640670476527630⟩), (false, ⟨false, 125192371456420958⟩), (false, ⟨false, 124830296701394290⟩), (false, ⟨false, 124739778012637623⟩), (true, ⟨false, 95577739974451357⟩), (true, ⟨false, 95391064701063756⟩), (true, ⟨false, 95297727064369956⟩), (true, ⟨false, 95251058246023056⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 19167778], [0, 0, 0, 17921331], [0, 0, 0, 16674884], [0, 0, 0, 15428436], [0, 0, 0, 14181989]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 153550867199328381⟩), (false, ⟨false, 130452878135608579⟩), (false, ⟨false, 127565629502643603⟩), (false, ⟨false, 126843817344402359⟩), (false, ⟨false, 126482911265281737⟩), (false, ⟨false, 126437798005391659⟩), (true, ⟨false, 147511380437478877⟩), (true, ⟨false, 122926150364565731⟩), (true, ⟨false, 110633535328109158⟩), (true, ⟨false, 104487227809880871⟩), (true, ⟨false, 101414074050766728⟩), (true, ⟨false, 99877497171209656⟩), (true, ⟨false, 99493352951320388⟩), (true, ⟨false, 99397316896348071⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 7269014], [0, 0, 0, 6623094], [0, 0, 0, 5977174], [0, 0, 0, 5331254], [0, 0, 0, 4685334]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 155499702984927931⟩), (false, ⟨false, 132093683540230944⟩), (false, ⟨false, 129167931109643820⟩), (false, ⟨false, 127705054894350258⟩), (false, ⟨false, 127522195367438562⟩), (false, ⟨false, 127430765603982714⟩), (true, ⟨false, 147435890312676543⟩), (true, ⟨false, 122863241927230452⟩), (true, ⟨false, 110576917734507407⟩), (true, ⟨false, 104433755638145884⟩), (true, ⟨false, 101362174589965123⟩), (true, ⟨false, 100594279327919932⟩), (true, ⟨false, 100210331696897337⟩)], [(false, ⟨false, 127403332210602040⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 7226026], [0, 0, 0, 6587069], [0, 0, 0, 5948113], [0, 0, 0, 5309156], [0, 0, 0, 4670200]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_131 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_131 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_132 : SlimCountTreeJ := .split 1 t_bn_p36_130 t_bn_p36_131

private theorem ok_bn_p36_132 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_132 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_130 ok_bn_p36_131

private def t_bn_p36_133 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11860864], [0, 0, 0, 10990507], [0, 0, 0, 10120150], [0, 0, 0, 9249793], [0, 0, 0, 8379436]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward)) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 159205947578457083⟩), (false, ⟨false, 134719520865787251⟩), (false, ⟨false, 133189119196245386⟩), (false, ⟨false, 132806518778859920⟩), (false, ⟨false, 132710868674513553⟩), (true, ⟨false, 155397062327894600⟩), (true, ⟨false, 129497551939912166⟩), (true, ⟨false, 116547796745920949⟩), (true, ⟨false, 110072919148925341⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 897614], [0, 0, 0, 2321501]⟩) (.active ⟨[0, 0, 0, 6837865], [0, 0, 0, 5413978], [0, 0, 0, 3990091], [0, 0, 0, 2566204], [0, 0, 0, 1142317]⟩))⟩, [], [4, 6], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8555015], [0, 0, 0, 7930257], [0, 0, 0, 7305498], [0, 0, 0, 6680740], [0, 0, 0, 6055981]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 97715469539868368⟩), (false, ⟨false, 97333768486978257⟩), (false, ⟨false, 97238343223755729⟩), (false, ⟨false, 97190630592144465⟩), (true, ⟨false, 166706387133371965⟩), (true, ⟨false, 142277519748404873⟩), (true, ⟨false, 130063086055921327⟩), (true, ⟨false, 127009477632800440⟩), (true, ⟨false, 125482673421239997⟩), (true, ⟨false, 125291822894794941⟩), (true, ⟨false, 125244110263183677⟩)], [(true, ⟨false, 125218448415664239⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 12935595], [0, 0, 0, 12075076], [0, 0, 0, 11214557], [0, 0, 0, 10354037], [0, 0, 0, 9493518]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))) (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 644455], [0, 0, 0, 1650430], [0, 0, 0, 2656404], [0, 0, 0, 3662379], [0, 0, 0, 4668353]⟩) (.active ⟨[0, 0, 0, 2833562], [0, 0, 0, 1827587], [0, 0, 0, 821612], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6103174], [0, 0, 0, 5471273], [0, 0, 0, 4839373], [0, 0, 0, 4207472], [0, 0, 0, 3575571]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 586194], [0, 0, 0, 1591553], [0, 0, 0, 2596913], [0, 0, 0, 3602272], [0, 0, 0, 4607631]⟩) (.active ⟨[0, 0, 0, 2877624], [0, 0, 0, 1872265], [0, 0, 0, 866906], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6075228], [0, 0, 0, 5450470], [0, 0, 0, 4825711], [0, 0, 0, 4200953], [0, 0, 0, 3576194]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)))))

private theorem ok_bn_p36_133 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_133 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_134 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 157464596297058886⟩), (false, ⟨false, 133755491684625942⟩), (false, ⟨false, 127828215531517706⟩), (false, ⟨false, 127457760771948441⟩), (true, ⟨false, 147326103583390135⟩), (true, ⟨false, 122771752986158446⟩), (true, ⟨false, 110494577687542601⟩), (true, ⟨false, 104355990038234679⟩), (true, ⟨false, 101286696213580718⟩), (true, ⟨false, 100519372757417227⟩), (true, ⟨false, 100135711029335482⟩), (true, ⟨false, 100087753313325263⟩)], [(false, ⟨false, 127430356525818195⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 157563500112768768⟩), (false, ⟨false, 134083353314052305⟩), (false, ⟨false, 128213316614373189⟩), (false, ⟨false, 126745807439453410⟩), (false, ⟨false, 126012052851993520⟩), (false, ⟨false, 125828614205128547⟩), (false, ⟨false, 125736894881696061⟩), (false, ⟨false, 125691035219979818⟩), (true, ⟨false, 143282104182639999⟩), (true, ⟨false, 119401753485533332⟩), (true, ⟨false, 107461578136979999⟩), (true, ⟨false, 101491490462703332⟩), (true, ⟨false, 98506446625564999⟩), (true, ⟨false, 97013924706995832⟩), (true, ⟨false, 96267663747711249⟩), (true, ⟨false, 96081098507890103⟩), (true, ⟨false, 96034457197934816⟩)], [(false, ⟨false, 125664421837191851⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 19024232], [0, 0, 0, 17791548], [0, 0, 0, 16558864], [0, 0, 0, 15326181], [0, 0, 0, 14093497]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 159423652827834615⟩), (false, ⟨false, 135405474246618222⟩), (false, ⟨false, 129400929601314123⟩), (false, ⟨false, 128650361520651110⟩), (false, ⟨false, 128462719500485357⟩), (false, ⟨false, 128368898490402480⟩), (false, ⟨false, 128321987985361042⟩), (true, ⟨false, 147247644044833860⟩), (true, ⟨false, 122706370037361550⟩), (true, ⟨false, 110435733033625395⟩), (true, ⟨false, 104300414531757317⟩), (true, ⟨false, 101232755280823278⟩), (true, ⟨false, 100849297874456523⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 159525444273082808⟩), (false, ⟨false, 135737417788742730⟩), (false, ⟨false, 129790411167657710⟩), (false, ⟨false, 126816907857115200⟩), (false, ⟨false, 126631063900206293⟩), (false, ⟨false, 126584602910979066⟩), (true, ⟨false, 143196104647710737⟩), (true, ⟨false, 119330087206425614⟩), (true, ⟨false, 107397078485783052⟩), (true, ⟨false, 101430574125461771⟩), (true, ⟨false, 98447321945301131⟩), (true, ⟨false, 96955695855220811⟩), (true, ⟨false, 96769242593960771⟩)], [(false, ⟨false, 126557799366656815⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 18876728], [0, 0, 0, 17657977], [0, 0, 0, 16439226], [0, 0, 0, 15220475], [0, 0, 0, 14001725]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 157453608532459488⟩), (false, ⟨false, 133739010037726845⟩), (false, ⟨false, 130774685225885264⟩), (false, ⟨false, 129292522819964474⟩), (false, ⟨false, 128551441617004079⟩), (false, ⟨false, 128366171316263980⟩), (true, ⟨false, 147359066877188329⟩), (true, ⟨false, 122799222397656941⟩), (true, ⟨false, 110519300157891247⟩), (true, ⟨false, 104379339038008400⟩), (true, ⟨false, 101309358478066976⟩), (true, ⟨false, 101117484693070637⟩), (true, ⟨false, 101021547800572467⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 7180904], [0, 0, 0, 6549003], [0, 0, 0, 5917102], [0, 0, 0, 5285202], [0, 0, 0, 4653301]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 159412572348846538⟩), (false, ⟨false, 135388853528136106⟩), (false, ⟨false, 129382923822958498⟩), (false, ⟨false, 129289081171315097⟩), (false, ⟨false, 129242159845493397⟩), (true, ⟨false, 147280885481798091⟩), (true, ⟨false, 122734071234831742⟩), (true, ⟨false, 110460664111348568⟩), (true, ⟨false, 104323960549606981⟩), (true, ⟨false, 102789784659171584⟩), (true, ⟨false, 102022696713953885⟩), (true, ⟨false, 101830924727649460⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 1256969], [0, 0, 0, 1986885], [0, 0, 0, 2716801], [0, 0, 0, 3446717], [0, 0, 0, 4176632]⟩) (.active ⟨[0, 0, 0, 2173186], [0, 0, 0, 1443270], [0, 0, 0, 713354], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_134 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_134 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_135 : SlimCountTreeJ := .split 1 t_bn_p36_133 t_bn_p36_134

private theorem ok_bn_p36_135 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_135 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_133 ok_bn_p36_134

private def t_bn_p36_136 : SlimCountTreeJ := .split 0 t_bn_p36_132 t_bn_p36_135

private theorem ok_bn_p36_136 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_136 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_132 ok_bn_p36_135

private def t_bn_p36_137 : SlimCountTreeJ := .split 3 t_bn_p36_129 t_bn_p36_136

private theorem ok_bn_p36_137 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_137 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_129 ok_bn_p36_136

private def t_bn_p36_138 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19860282], [0, 0, 0, 19415449], [0, 0, 0, 18970616], [0, 0, 0, 18525783], [0, 0, 0, 18080949]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18080949], [0, 0, 0, 17636116], [0, 0, 0, 17191283], [0, 0, 0, 16746450], [0, 0, 0, 16301617]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_138 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_22 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_138 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_139 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12876446], [0, 0, 0, 12556968], [0, 0, 0, 12237489], [0, 0, 0, 11918011], [0, 0, 0, 11598533]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19707135], [0, 0, 0, 19267098], [0, 0, 0, 18827060], [0, 0, 0, 18387023], [0, 0, 0, 17946985]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17946985], [0, 0, 0, 17506948], [0, 0, 0, 17066910], [0, 0, 0, 16626873], [0, 0, 0, 16186835]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_139 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_23 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_139 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_140 : SlimCountTreeJ := .split 0 t_bn_p36_138 t_bn_p36_139

private theorem ok_bn_p36_140 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_140 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_22_eq pc_bn_p36_23_eq ok_bn_p36_138 ok_bn_p36_139

private def t_bn_p36_141 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_141 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_22 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_141 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_142 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15975391], [0, 0, 0, 15535353], [0, 0, 0, 15095316], [0, 0, 0, 14655278], [0, 0, 0, 14215241]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20132998], [0, 0, 0, 19509775], [0, 0, 0, 18886551], [0, 0, 0, 18263327], [0, 0, 0, 17640104]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)))) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_142 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_23 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_142 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_143 : SlimCountTreeJ := .split 0 t_bn_p36_141 t_bn_p36_142

private theorem ok_bn_p36_143 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_143 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_22_eq pc_bn_p36_23_eq ok_bn_p36_141 ok_bn_p36_142

private def t_bn_p36_144 : SlimCountTreeJ := .split 3 t_bn_p36_140 t_bn_p36_143

private theorem ok_bn_p36_144 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_144 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_140 ok_bn_p36_143

private def t_bn_p36_145 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 113516470029628902⟩), (false, ⟨false, 103210106359788878⟩), (false, ⟨false, 100633515442328872⟩), (false, ⟨false, 99345219983598869⟩), (false, ⟨false, 98701072254233867⟩), (false, ⟨false, 98620553788063241⟩), (false, ⟨false, 98580294554977928⟩), (true, ⟨false, 82450909358720189⟩), (true, ⟨false, 61838182019040141⟩), (true, ⟨false, 51531818349200117⟩), (true, ⟨false, 51209744484517616⟩), (true, ⟨false, 51129226018346990⟩), (true, ⟨false, 51088966785261677⟩)], [(false, ⟨false, 98563811465650762⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 21393796], [0, 0, 0, 20504130], [0, 0, 0, 19614464], [0, 0, 0, 18724798], [0, 0, 0, 17835131]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 113620710774421535⟩), (false, ⟨false, 103327377197680590⟩), (false, ⟨false, 100754043803495354⟩), (false, ⟨false, 99467377106402736⟩), (false, ⟨false, 99427168772118591⟩), (true, ⟨false, 82346668613927556⟩), (true, ⟨false, 61760001460445667⟩), (true, ⟨false, 56613334672075194⟩), (true, ⟨false, 54040001277889958⟩), (true, ⟨false, 52753334580797340⟩), (true, ⟨false, 52110001232251031⟩), (true, ⟨false, 51788334557977876⟩), (true, ⟨false, 51707917889409587⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21214101], [0, 0, 0, 20334026], [0, 0, 0, 19453951], [0, 0, 0, 18573876], [0, 0, 0, 17693802]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 113516470029628902⟩), (false, ⟨false, 103210106359788878⟩), (false, ⟨false, 100633515442328872⟩), (false, ⟨false, 99345219983598869⟩), (false, ⟨false, 98701072254233867⟩), (false, ⟨false, 98620553788063241⟩), (false, ⟨false, 98580294554977928⟩), (true, ⟨false, 82450909358720189⟩), (true, ⟨false, 61838182019040141⟩), (true, ⟨false, 51531818349200117⟩), (true, ⟨false, 51209744484517616⟩), (true, ⟨false, 51129226018346990⟩), (true, ⟨false, 51088966785261677⟩)], [(false, ⟨false, 98563811465650762⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 113620710774421535⟩), (false, ⟨false, 103327377197680590⟩), (false, ⟨false, 100754043803495354⟩), (false, ⟨false, 99467377106402736⟩), (false, ⟨false, 99427168772118591⟩), (true, ⟨false, 82346668613927556⟩), (true, ⟨false, 61760001460445667⟩), (true, ⟨false, 56613334672075194⟩), (true, ⟨false, 54040001277889958⟩), (true, ⟨false, 52753334580797340⟩), (true, ⟨false, 52110001232251031⟩), (true, ⟨false, 51788334557977876⟩), (true, ⟨false, 51707917889409587⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_145 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_145 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_146 : SlimCountTreeJ := .split 1 t_bn_p36_144 t_bn_p36_145

private theorem ok_bn_p36_146 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_146 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_144 ok_bn_p36_145

private def t_bn_p36_147 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_147 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_147 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_148 : SlimCountTreeJ := .split 2 t_bn_p36_146 t_bn_p36_147

private theorem ok_bn_p36_148 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_148 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_146 ok_bn_p36_147

private def t_bn_p36_149 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12777092], [0, 0, 0, 12461142], [0, 0, 0, 12145191], [0, 0, 0, 11829241], [0, 0, 0, 11513291]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19549397], [0, 0, 0, 19114219], [0, 0, 0, 18679041], [0, 0, 0, 18243862], [0, 0, 0, 17808684]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12843598], [0, 0, 0, 12527647], [0, 0, 0, 12211697], [0, 0, 0, 11895746], [0, 0, 0, 11579796]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p36_149 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_41 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_149 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_150 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12674715], [0, 0, 0, 12362336], [0, 0, 0, 12049956], [0, 0, 0, 11737577], [0, 0, 0, 11425198]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12740529], [0, 0, 0, 12428149], [0, 0, 0, 12115770], [0, 0, 0, 11803391], [0, 0, 0, 11491011]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p36_150 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_42 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_150 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_151 : SlimCountTreeJ := .split 0 t_bn_p36_149 t_bn_p36_150

private theorem ok_bn_p36_151 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_151 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_41_eq pc_bn_p36_42_eq ok_bn_p36_149 ok_bn_p36_150

private def t_bn_p36_152 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15857981], [0, 0, 0, 15422802], [0, 0, 0, 14987624], [0, 0, 0, 14552445], [0, 0, 0, 14117267]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14117267], [0, 0, 0, 13682088], [0, 0, 0, 13246910], [0, 0, 0, 12811732], [0, 0, 0, 12376553]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15949583], [0, 0, 0, 15514404], [0, 0, 0, 15079226], [0, 0, 0, 14644047], [0, 0, 0, 14208869]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14208869], [0, 0, 0, 13773690], [0, 0, 0, 13338512], [0, 0, 0, 12903334], [0, 0, 0, 12468155]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p36_152 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_41 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_152 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_153 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15736645], [0, 0, 0, 15306385], [0, 0, 0, 14876125], [0, 0, 0, 14445866], [0, 0, 0, 14015606]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14015606], [0, 0, 0, 13585346], [0, 0, 0, 13155087], [0, 0, 0, 12724827], [0, 0, 0, 12294567]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15827294], [0, 0, 0, 15397035], [0, 0, 0, 14966775], [0, 0, 0, 14536515], [0, 0, 0, 14106256]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14106256], [0, 0, 0, 13675996], [0, 0, 0, 13245736], [0, 0, 0, 12815476], [0, 0, 0, 12385217]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p36_153 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_42 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_153 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_154 : SlimCountTreeJ := .split 0 t_bn_p36_152 t_bn_p36_153

private theorem ok_bn_p36_154 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_154 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_41_eq pc_bn_p36_42_eq ok_bn_p36_152 ok_bn_p36_153

private def t_bn_p36_155 : SlimCountTreeJ := .split 3 t_bn_p36_151 t_bn_p36_154

private theorem ok_bn_p36_155 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_155 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_151 ok_bn_p36_154

private def t_bn_p36_156 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 113726777736500964⟩), (false, ⟨false, 103446702530019948⟩), (false, ⟨false, 100876683728399694⟩), (false, ⟨false, 100234179027994630⟩), (true, ⟨false, 82240601651848126⟩), (true, ⟨false, 61680451238886094⟩), (true, ⟨false, 56540413635645586⟩), (true, ⟨false, 53970394834025332⟩), (true, ⟨false, 52685385433215205⟩), (true, ⟨false, 52364133083012673⟩), (true, ⟨false, 52283819995462040⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21030299], [0, 0, 0, 20159942], [0, 0, 0, 19289585], [0, 0, 0, 18419228], [0, 0, 0, 17548871]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 113834704543433082⟩), (false, ⟨false, 103568120187818580⟩), (false, ⟨false, 101001474098914954⟩), (true, ⟨false, 82132674844916009⟩), (true, ⟨false, 61599506133687006⟩), (true, ⟨false, 56466213955879755⟩), (true, ⟨false, 53899567866976130⟩), (true, ⟨false, 53257906344750223⟩), (true, ⟨false, 52937075583637270⟩), (true, ⟨false, 52856867893359031⟩), (true, ⟨false, 52816764048219912⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 20842542], [0, 0, 0, 19982022], [0, 0, 0, 19121503], [0, 0, 0, 18260984], [0, 0, 0, 17400464]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 100886087051372662⟩), (false, ⟨false, 80963299578728285⟩), (false, ⟨false, 78472951144647737⟩), (false, ⟨false, 77227776927607463⟩), (false, ⟨false, 76605189819087326⟩), (false, ⟨false, 76566278124804817⟩), (true, ⟨false, 95081292336976429⟩), (true, ⟨false, 75158504864332052⟩), (true, ⟨false, 65197111128009863⟩), (true, ⟨false, 64574524019489726⟩), (true, ⟨false, 64263230465229657⟩), (true, ⟨false, 64107583688099623⟩), (true, ⟨false, 64029760299534606⟩), (true, ⟨false, 63990848605252097⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) .leafJointInward))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 113726777736500964⟩), (false, ⟨false, 103446702530019948⟩), (false, ⟨false, 100876683728399694⟩), (false, ⟨false, 100234179027994630⟩), (true, ⟨false, 82240601651848126⟩), (true, ⟨false, 61680451238886094⟩), (true, ⟨false, 56540413635645586⟩), (true, ⟨false, 53970394834025332⟩), (true, ⟨false, 52685385433215205⟩), (true, ⟨false, 52364133083012673⟩), (true, ⟨false, 52283819995462040⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 113834704543433082⟩), (false, ⟨false, 103568120187818580⟩), (false, ⟨false, 101001474098914954⟩), (true, ⟨false, 82132674844916009⟩), (true, ⟨false, 61599506133687006⟩), (true, ⟨false, 56466213955879755⟩), (true, ⟨false, 53899567866976130⟩), (true, ⟨false, 53257906344750223⟩), (true, ⟨false, 52937075583637270⟩), (true, ⟨false, 52856867893359031⟩), (true, ⟨false, 52816764048219912⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100882182178780394⟩), (false, ⟨false, 80945308250504807⟩), (false, ⟨false, 78453199009470358⟩), (false, ⟨false, 77830171699211746⟩), (false, ⟨false, 77674414871647093⟩), (false, ⟨false, 77596536457864766⟩), (false, ⟨false, 77557597250973603⟩), (true, ⟨false, 95085197209568697⟩), (true, ⟨false, 75148323281293110⟩), (true, ⟨false, 65179886317155317⟩), (true, ⟨false, 65024129489590663⟩), (true, ⟨false, 64946251075808336⟩), (true, ⟨false, 64907311868917173⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17256078], [0, 0, 0, 16395558], [0, 0, 0, 15535039], [0, 0, 0, 14674519], [0, 0, 0, 13814000]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p36_156 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_156 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_157 : SlimCountTreeJ := .split 1 t_bn_p36_155 t_bn_p36_156

private theorem ok_bn_p36_157 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_157 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_155 ok_bn_p36_156

private def t_bn_p36_158 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_158 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_158 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_159 : SlimCountTreeJ := .split 2 t_bn_p36_157 t_bn_p36_158

private theorem ok_bn_p36_159 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_159 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_157 ok_bn_p36_158

private def t_bn_p36_160 : SlimCountTreeJ := .split 0 t_bn_p36_148 t_bn_p36_159

private theorem ok_bn_p36_160 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_160 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_148 ok_bn_p36_159

private def t_bn_p36_161 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 153746514957823697⟩), (false, ⟨false, 131106098189392769⟩), (false, ⟨false, 125445993997285037⟩), (false, ⟨false, 122615941901231171⟩), (false, ⟨false, 122262185389224437⟩), (false, ⟨false, 122085307133221070⟩), (false, ⟨false, 122041087569220228⟩), (true, ⟨false, 92951031023546892⟩), (true, ⟨false, 91498671163803971⟩), (true, ⟨false, 90772491233932511⟩), (true, ⟨false, 90590946251464646⟩), (true, ⟨false, 90500173760230713⟩)], [(false, ⟨false, 122015663479078142⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 13707973], [0, 0, 0, 12818307], [0, 0, 0, 11928641], [0, 0, 0, 11038975], [0, 0, 0, 10149309]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 153836521012051150⟩), (false, ⟨false, 131420538800952463⟩), (false, ⟨false, 120212547695403119⟩), (true, ⟨false, 90273050072940738⟩), (true, ⟨false, 87452017258161339⟩), (true, ⟨false, 86746759054466489⟩), (true, ⟨false, 86658601779004632⟩), (true, ⟨false, 86614523141273704⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12003959], [0, 0, 0, 11559126], [0, 0, 0, 11114293], [0, 0, 0, 10669460], [0, 0, 0, 10224627]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 155701060272870100⟩), (false, ⟨false, 132754947019304613⟩), (false, ⟨false, 127018418705913241⟩), (false, ⟨false, 124150154549217555⟩), (false, ⟨false, 123433088510043633⟩), (false, ⟨false, 123074555490456672⟩), (false, ⟨false, 122984922235559932⟩), (true, ⟨false, 92890847821427367⟩), (true, ⟨false, 91439428324217564⟩), (true, ⟨false, 91348714605641951⟩), (true, ⟨false, 91303357746354144⟩)], [(false, ⟨false, 122959297103361669⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 13609001], [0, 0, 0, 12728926], [0, 0, 0, 11848851], [0, 0, 0, 10968776], [0, 0, 0, 10088701]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 154782689812680868⟩), (false, ⟨false, 132230670773351050⟩), (false, ⟨false, 126592666013518595⟩), (false, ⟨false, 123773663633602368⟩), (false, ⟨false, 122364162443644254⟩), (false, ⟨false, 121659411848665197⟩), (false, ⟨false, 121307036551175669⟩), (false, ⟨false, 121218942726803287⟩), (false, ⟨false, 121174895814617096⟩), (true, ⟨false, 90208076157319270⟩), (true, ⟨false, 87389073777403042⟩)], [(false, ⟨false, 121150065658309011⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 11923669], [0, 0, 0, 11483631], [0, 0, 0, 11043594], [0, 0, 0, 10603556], [0, 0, 0, 10163519]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))))) (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8971420], [0, 0, 0, 8081753], [0, 0, 0, 7192087], [0, 0, 0, 6302421], [0, 0, 0, 5412755]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [407964, 0, 0, 0], [1414279, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 153836521012051150⟩), (false, ⟨false, 131420538800952463⟩), (false, ⟨false, 120212547695403119⟩), (true, ⟨false, 90273050072940738⟩), (true, ⟨false, 87452017258161339⟩), (true, ⟨false, 86746759054466489⟩), (true, ⟨false, 86658601779004632⟩), (true, ⟨false, 86614523141273704⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 7423335], [0, 0, 0, 6777415], [0, 0, 0, 6131495], [0, 0, 0, 5485575], [0, 0, 0, 4839655]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [181152, 0, 0, 0], [911762, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8934790], [0, 0, 0, 8054715], [0, 0, 0, 7174640], [0, 0, 0, 6294565], [0, 0, 0, 5414491]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 154782689812680868⟩), (false, ⟨false, 132230670773351050⟩), (false, ⟨false, 126592666013518595⟩), (false, ⟨false, 123773663633602368⟩), (false, ⟨false, 122364162443644254⟩), (false, ⟨false, 121659411848665197⟩), (false, ⟨false, 121307036551175669⟩), (false, ⟨false, 121218942726803287⟩), (false, ⟨false, 121174895814617096⟩), (true, ⟨false, 90208076157319270⟩), (true, ⟨false, 87389073777403042⟩)], [(false, ⟨false, 121150065658309011⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 7378969], [0, 0, 0, 6740012], [0, 0, 0, 6101056], [0, 0, 0, 5462100], [0, 0, 0, 4823143]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p36_161 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_161 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_162 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 113516470029628902⟩), (false, ⟨false, 103210106359788878⟩), (false, ⟨false, 100633515442328872⟩), (false, ⟨false, 99345219983598869⟩), (false, ⟨false, 98701072254233867⟩), (false, ⟨false, 98620553788063241⟩), (false, ⟨false, 98580294554977928⟩), (true, ⟨false, 82450909358720189⟩), (true, ⟨false, 61838182019040141⟩), (true, ⟨false, 51531818349200117⟩), (true, ⟨false, 51209744484517616⟩), (true, ⟨false, 51129226018346990⟩), (true, ⟨false, 51088966785261677⟩)], [(false, ⟨false, 98563811465650762⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 20219712], [0, 0, 0, 18959681], [0, 0, 0, 17699650], [0, 0, 0, 16439618], [0, 0, 0, 15179587]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 113620710774421535⟩), (false, ⟨false, 103327377197680590⟩), (false, ⟨false, 100754043803495354⟩), (false, ⟨false, 99467377106402736⟩), (false, ⟨false, 99427168772118591⟩), (true, ⟨false, 82346668613927556⟩), (true, ⟨false, 61760001460445667⟩), (true, ⟨false, 56613334672075194⟩), (true, ⟨false, 54040001277889958⟩), (true, ⟨false, 52753334580797340⟩), (true, ⟨false, 52110001232251031⟩), (true, ⟨false, 51788334557977876⟩), (true, ⟨false, 51707917889409587⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 20073884], [0, 0, 0, 18827436], [0, 0, 0, 17580989], [0, 0, 0, 16334542], [0, 0, 0, 15088095]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13152345], [0, 0, 0, 11892314], [0, 0, 0, 10632283], [0, 0, 0, 9372251], [0, 0, 0, 8112220]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [747426, 0, 0, 0], [2172666, 0, 0, 0], [3597907, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9388388], [0, 0, 0, 8498721], [0, 0, 0, 7609055], [0, 0, 0, 6719389], [0, 0, 0, 5829723]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [621159, 0, 0, 0], [1627474, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9247417], [0, 0, 0, 8367342], [0, 0, 0, 7487268], [0, 0, 0, 6607193], [0, 0, 0, 5727118]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [520937, 0, 0, 0], [1527231, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6787178], [0, 0, 0, 6148221], [0, 0, 0, 5509265], [0, 0, 0, 4870309], [0, 0, 0, 4231352]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [247043, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_162 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_162 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_163 : SlimCountTreeJ := .split 1 t_bn_p36_161 t_bn_p36_162

private theorem ok_bn_p36_163 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_163 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_161 ok_bn_p36_162

private def t_bn_p36_164 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_164 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_164 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_165 : SlimCountTreeJ := .split 2 t_bn_p36_163 t_bn_p36_164

private theorem ok_bn_p36_165 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_165 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_163 ok_bn_p36_164

private def t_bn_p36_166 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 157391274477045527⟩), (false, ⟨false, 134183873518402333⟩), (false, ⟨false, 128382023278741534⟩), (false, ⟨false, 125481098158911135⟩), (false, ⟨false, 124030635598995935⟩), (false, ⟨false, 123939981689001235⟩), (false, ⟨false, 123894654734003885⟩), (true, ⟨false, 92829603834572774⟩), (true, ⟨false, 92104372554615174⟩), (true, ⟨false, 92059045599617824⟩)], [(false, ⟨false, 123868837403435326⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 13507114], [0, 0, 0, 12636757], [0, 0, 0, 11766400], [0, 0, 0, 10896043], [0, 0, 0, 10025686]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 157422436658516598⟩), (false, ⟨false, 134230616790608939⟩), (false, ⟨false, 128432661823632024⟩), (false, ⟨false, 125533684340143567⟩), (false, ⟨false, 124808939969271452⟩), (false, ⟨false, 124763643446091944⟩), (true, ⟨false, 139150919207445951⟩), (true, ⟨false, 115959099339538292⟩), (true, ⟨false, 104363189405584463⟩), (true, ⟨false, 98565234438607548⟩), (true, ⟨false, 95666256955119091⟩), (true, ⟨false, 94216768213374862⟩), (true, ⟨false, 93492023842502748⟩), (true, ⟨false, 93129651657066691⟩), (true, ⟨false, 92948465564348662⟩), (true, ⟨false, 92857872517989648⟩), (true, ⟨false, 92812575994810141⟩)], [(false, ⟨false, 124737644391893940⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 13401862], [0, 0, 0, 12541343], [0, 0, 0, 11680823], [0, 0, 0, 10820304], [0, 0, 0, 9959784]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p36_166 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_166 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_167 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 533823], [0, 0, 0, 1264186], [0, 0, 0, 1994549], [0, 0, 0, 2724911], [0, 0, 0, 3455274]⟩) (.active ⟨[0, 0, 0, 2893559], [0, 0, 0, 2163196], [0, 0, 0, 1432834], [0, 0, 0, 702471], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 154815748218757927⟩), (false, ⟨false, 132280258382466639⟩), (false, ⟨false, 126646385923393817⟩), (false, ⟨false, 123829449693857406⟩), (false, ⟨false, 122420981579089200⟩), (false, ⟨false, 122068864550397148⟩), (true, ⟨false, 90141959345165151⟩), (true, ⟨false, 88733491230396945⟩), (true, ⟨false, 88381374201704893⟩), (true, ⟨false, 88205315687358867⟩), (true, ⟨false, 88161301058772360⟩)], [(false, ⟨false, 122043848423602864⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 10099442], [0, 0, 0, 9664263], [0, 0, 0, 9229085], [0, 0, 0, 8793906], [0, 0, 0, 8358728]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 2050131], [0, 0, 0, 2415312], [0, 0, 0, 2780493], [0, 0, 0, 3145675], [0, 0, 0, 3510856]⟩) (.active ⟨[0, 0, 0, 1360646], [0, 0, 0, 995465], [0, 0, 0, 630283], [0, 0, 0, 265102], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 517515], [0, 0, 0, 1247431], [0, 0, 0, 1977347], [0, 0, 0, 2707263], [0, 0, 0, 3437179]⟩) (.active ⟨[0, 0, 0, 2896011], [0, 0, 0, 2166095], [0, 0, 0, 1436179], [0, 0, 0, 706263], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 154849388616511114⟩), (false, ⟨false, 132330718979096419⟩), (false, ⟨false, 126701051569742745⟩), (false, ⟨false, 123886217865065908⟩), (false, ⟨false, 123182509438896699⟩), (false, ⟨false, 123006582332354396⟩), (false, ⟨false, 122918618779083245⟩), (true, ⟨false, 90074678549658777⟩), (true, ⟨false, 89370970123489567⟩), (true, ⟨false, 89019115910404962⟩), (true, ⟨false, 88843188803862660⟩)], [(false, ⟨false, 122893428044711404⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 10033526], [0, 0, 0, 9603266], [0, 0, 0, 9173007], [0, 0, 0, 8742747], [0, 0, 0, 8312487]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 2032874], [0, 0, 0, 2397832], [0, 0, 0, 2762790], [0, 0, 0, 3127748], [0, 0, 0, 3492706]⟩) (.active ⟨[0, 0, 0, 1364159], [0, 0, 0, 999201], [0, 0, 0, 634243], [0, 0, 0, 269285], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)))))

private theorem ok_bn_p36_167 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_167 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_168 : SlimCountTreeJ := .split 3 t_bn_p36_166 t_bn_p36_167

private theorem ok_bn_p36_168 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_168 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_166 ok_bn_p36_167

private def t_bn_p36_169 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 113726777736500964⟩), (false, ⟨false, 103446702530019948⟩), (false, ⟨false, 100876683728399694⟩), (false, ⟨false, 100234179027994630⟩), (true, ⟨false, 82240601651848126⟩), (true, ⟨false, 61680451238886094⟩), (true, ⟨false, 56540413635645586⟩), (true, ⟨false, 53970394834025332⟩), (true, ⟨false, 52685385433215205⟩), (true, ⟨false, 52364133083012673⟩), (true, ⟨false, 52283819995462040⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 19923674], [0, 0, 0, 18690990], [0, 0, 0, 17458306], [0, 0, 0, 16225623], [0, 0, 0, 14992939]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 113834704543433082⟩), (false, ⟨false, 103568120187818580⟩), (false, ⟨false, 101001474098914954⟩), (true, ⟨false, 82132674844916009⟩), (true, ⟨false, 61599506133687006⟩), (true, ⟨false, 56466213955879755⟩), (true, ⟨false, 53899567866976130⟩), (true, ⟨false, 53257906344750223⟩), (true, ⟨false, 52937075583637270⟩), (true, ⟨false, 52856867893359031⟩), (true, ⟨false, 52816764048219912⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 19769217], [0, 0, 0, 18550466], [0, 0, 0, 17331715], [0, 0, 0, 16112965], [0, 0, 0, 14894214]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100882182178780394⟩), (false, ⟨false, 80945308250504807⟩), (false, ⟨false, 78453199009470358⟩), (false, ⟨false, 77830171699211746⟩), (false, ⟨false, 77674414871647093⟩), (false, ⟨false, 77596536457864766⟩), (false, ⟨false, 77557597250973603⟩), (true, ⟨false, 95085197209568697⟩), (true, ⟨false, 75148323281293110⟩), (true, ⟨false, 65179886317155317⟩), (true, ⟨false, 65024129489590663⟩), (true, ⟨false, 64946251075808336⟩), (true, ⟨false, 64907311868917173⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13814000], [0, 0, 0, 12953481], [0, 0, 0, 12092961], [0, 0, 0, 11232442], [0, 0, 0, 10371923]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))) (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9205318], [0, 0, 0, 8334961], [0, 0, 0, 7464604], [0, 0, 0, 6594247], [0, 0, 0, 5723890]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [511965, 0, 0, 0], [1517939, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6755903], [0, 0, 0, 6124002], [0, 0, 0, 5492101], [0, 0, 0, 4860200], [0, 0, 0, 4228299]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [243978, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9160203], [0, 0, 0, 8299684], [0, 0, 0, 7439164], [0, 0, 0, 6578645], [0, 0, 0, 5718126]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [501138, 0, 0, 0], [1506497, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6722429], [0, 0, 0, 6097671], [0, 0, 0, 5472912], [0, 0, 0, 4848153], [0, 0, 0, 4223395]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [239242, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9059182], [0, 0, 0, 8198663], [0, 0, 0, 7338143], [0, 0, 0, 6477624], [0, 0, 0, 5617105]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [753090, 0, 0, 0], [1758450, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)))))

private theorem ok_bn_p36_169 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_169 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_170 : SlimCountTreeJ := .split 1 t_bn_p36_168 t_bn_p36_169

private theorem ok_bn_p36_170 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_170 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_168 ok_bn_p36_169

private def t_bn_p36_171 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_171 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_171 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_172 : SlimCountTreeJ := .split 2 t_bn_p36_170 t_bn_p36_171

private theorem ok_bn_p36_172 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_172 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_170 ok_bn_p36_171

private def t_bn_p36_173 : SlimCountTreeJ := .split 0 t_bn_p36_165 t_bn_p36_172

private theorem ok_bn_p36_173 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_173 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_165 ok_bn_p36_172

private def t_bn_p36_174 : SlimCountTreeJ := .split 3 t_bn_p36_160 t_bn_p36_173

private theorem ok_bn_p36_174 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_174 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_160 ok_bn_p36_173

private def t_bn_p36_175 : SlimCountTreeJ := .split 1 t_bn_p36_137 t_bn_p36_174

private theorem ok_bn_p36_175 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_175 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_137 ok_bn_p36_174

private def t_bn_p36_176 : SlimCountTreeJ := .split 3 t_bn_p36_108 t_bn_p36_175

private theorem ok_bn_p36_176 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_176 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_108 ok_bn_p36_175

private def t_bn_p36_177 : SlimCountTreeJ := .split 1 t_bn_p36_93 t_bn_p36_176

private theorem ok_bn_p36_177 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨60443, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_177 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨60443, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_93 ok_bn_p36_176

private def t_bn_p36_178 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [8], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3355022], [0, 0, 0, 4085632], [0, 0, 0, 4816242], [0, 0, 0, 5546852], [0, 0, 0, 6277462]⟩) (.active ⟨[0, 0, 0, 259105], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3245737], [0, 0, 0, 2606781], [0, 0, 0, 1967825], [0, 0, 0, 1328868], [0, 0, 0, 689912]⟩) (.active ⟨[0, 0, 0, 352680], [0, 0, 0, 991637], [0, 0, 0, 1630593], [0, 0, 0, 2269549], [0, 0, 0, 2908506]⟩))⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_bn_p36_178 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_178 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_179 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 3 (.split 3 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 4, true⟩))) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2196182], [0, 0, 0, 2137923], [0, 0, 0, 2079665], [0, 0, 0, 2021407], [0, 0, 0, 1963148]⟩) (.active ⟨[0, 0, 0, 1372006], [0, 0, 0, 1430264], [0, 0, 0, 1488522], [0, 0, 0, 1546781], [0, 0, 0, 1605039]⟩))⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_bn_p36_179 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_179 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_180 : SlimCountTreeJ := .split 0 t_bn_p36_178 t_bn_p36_179

private theorem ok_bn_p36_180 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_180 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_178 ok_bn_p36_179

private def t_bn_p36_181 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p36_181 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_181 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_182 : SlimCountTreeJ := .split 3 t_bn_p36_180 t_bn_p36_181

private theorem ok_bn_p36_182 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_182 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_180 ok_bn_p36_181

private def t_bn_p36_183 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3348361], [0, 0, 0, 2702441], [0, 0, 0, 2056521], [0, 0, 0, 1410601], [0, 0, 0, 764681]⟩) (.active ⟨[0, 0, 0, 229641], [0, 0, 0, 875561], [0, 0, 0, 1521481], [0, 0, 0, 2167401], [0, 0, 0, 2813320]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 153361067066557189⟩), (false, ⟨false, 146971022605450639⟩), (false, ⟨false, 146921100383098244⟩), (true, ⟨false, 176370648313697406⟩), (true, ⟨false, 146975540261414505⟩)], [(true, ⟨false, 146939657561155370⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 3936943], [0, 0, 0, 3498347], [0, 0, 0, 2859391], [0, 0, 0, 2220434], [0, 0, 0, 1581478]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 64206], [0, 0, 0, 703162], [0, 0, 0, 1342119], [0, 0, 0, 1981075]⟩))⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4876105], [0, 0, 0, 5736453], [0, 0, 0, 6742768], [0, 0, 0, 7749083], [0, 0, 0, 8755399]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[991367, 0, 0], [811996, 0, 0], [625535, 0, 0], [439074, 0, 0], [252613, 0, 0]⟩)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4673119], [0, 0, 0, 5679412], [0, 0, 0, 6685706], [0, 0, 0, 7692000], [0, 0, 0, 8698294]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 9894013], [0, 0, 0, 11776829], [0, 0, 0, 13863481], [0, 0, 0, 15950132], [0, 0, 0, 18036783]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p36_183 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_183 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_184 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 3 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 157448754870746684⟩), (false, ⟨false, 150888390084465572⟩), (false, ⟨false, 150068344486180433⟩), (false, ⟨false, 149658321687037863⟩), (false, ⟨false, 149555815987252220⟩), (true, ⟨false, 176370648313697406⟩), (true, ⟨false, 161673094287555955⟩), (true, ⟨false, 154324317274485230⟩), (true, ⟨false, 150649928767949867⟩), (true, ⟨false, 149731331641316026⟩), (true, ⟨false, 149616507000486796⟩), (true, ⟨false, 149559094680072181⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 2596450], [0, 0, 0, 2479933], [0, 0, 0, 2363416], [0, 0, 0, 2246900], [0, 0, 0, 2130383]⟩) (.active ⟨[0, 0, 0, 936372], [0, 0, 0, 1052889], [0, 0, 0, 1169406], [0, 0, 0, 1285922], [0, 0, 0, 1402439]⟩))⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p36_184 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_184 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_185 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4614270], [0, 0, 0, 5620244], [0, 0, 0, 6626219], [0, 0, 0, 7632193], [0, 0, 0, 8638168]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4553655], [0, 0, 0, 5559014], [0, 0, 0, 6564373], [0, 0, 0, 7569732], [0, 0, 0, 8575092]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p36_185 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 3200000⟩, lamU := ⟨241772, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_185 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_186 : SlimCountTreeJ := .split 1 t_bn_p36_184 t_bn_p36_185

private theorem ok_bn_p36_186 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_186 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120886, 3200000⟩, lamU := ⟨181329, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 3200000⟩, lamU := ⟨241772, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_184 ok_bn_p36_185

private def t_bn_p36_187 : SlimCountTreeJ := .split 0 t_bn_p36_183 t_bn_p36_186

private theorem ok_bn_p36_187 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_187 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_183 ok_bn_p36_186

private def t_bn_p36_188 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p36_188 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_188 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_189 : SlimCountTreeJ := .split 3 t_bn_p36_187 t_bn_p36_188

private theorem ok_bn_p36_189 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_189 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_187 ok_bn_p36_188

private def t_bn_p36_190 : SlimCountTreeJ := .split 1 t_bn_p36_182 t_bn_p36_189

private theorem ok_bn_p36_190 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨60443, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_190 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨60443, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 1600000⟩, lamU := ⟨120886, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_182 ok_bn_p36_189

private def t_bn_p36_191 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p36_191 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨60443, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_191 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_192 : SlimCountTreeJ := .split 3 t_bn_p36_190 t_bn_p36_191

private theorem ok_bn_p36_192 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨60443, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_192 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨60443, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨60443, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_190 ok_bn_p36_191

private def t_bn_p36_193 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3676946], [0, 0, 0, 4204199], [0, 0, 0, 4934809], [0, 0, 0, 5665419], [0, 0, 0, 6396029]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3432135], [0, 0, 0, 4162729], [0, 0, 0, 4893323], [0, 0, 0, 5623918], [0, 0, 0, 6354512]⟩) (.active ⟨[0, 0, 0, 60451], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 6970414], [0, 0, 0, 8159376], [0, 0, 0, 9584587], [0, 0, 0, 11009798], [0, 0, 0, 12435009]⟩) (.active ⟨[3241580, 0, 0, 0], [2231381, 0, 0, 0], [984933, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 4, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_193 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_193 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_194 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 153550867199328381⟩), (false, ⟨false, 130452878135608579⟩), (false, ⟨false, 127565629502643603⟩), (false, ⟨false, 126843817344402359⟩), (false, ⟨false, 126482911265281737⟩), (false, ⟨false, 126437798005391659⟩), (true, ⟨false, 147511380437478877⟩), (true, ⟨false, 122926150364565731⟩), (true, ⟨false, 110633535328109158⟩), (true, ⟨false, 104487227809880871⟩), (true, ⟨false, 101414074050766728⟩), (true, ⟨false, 99877497171209656⟩), (true, ⟨false, 99493352951320388⟩), (true, ⟨false, 99397316896348071⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 3483388], [0, 0, 0, 3707487], [0, 0, 0, 4250671], [0, 0, 0, 4793855], [0, 0, 0, 5337039]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5228969], [0, 0, 0, 5765639], [0, 0, 0, 6771933], [0, 0, 0, 7778227], [0, 0, 0, 8784521]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3863762], [0, 0, 0, 4205578], [0, 0, 0, 4936173], [0, 0, 0, 5666767], [0, 0, 0, 6397362]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 153550867199328381⟩), (false, ⟨false, 130452878135608579⟩), (false, ⟨false, 127565629502643603⟩), (false, ⟨false, 126843817344402359⟩), (false, ⟨false, 126482911265281737⟩), (false, ⟨false, 126437798005391659⟩), (true, ⟨false, 147511380437478877⟩), (true, ⟨false, 122926150364565731⟩), (true, ⟨false, 110633535328109158⟩), (true, ⟨false, 104487227809880871⟩), (true, ⟨false, 101414074050766728⟩), (true, ⟨false, 99877497171209656⟩), (true, ⟨false, 99493352951320388⟩), (true, ⟨false, 99397316896348071⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3128474], [0, 0, 0, 3446879], [0, 0, 0, 3765283], [0, 0, 0, 4083688], [0, 0, 0, 4402092]⟩) (.active ⟨[0, 0, 0, 344684], [0, 0, 0, 26280], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3609186], [0, 0, 0, 4021364], [0, 0, 0, 4433542], [0, 0, 0, 4845720], [0, 0, 0, 5257898]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_194 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_194 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_195 : SlimCountTreeJ := .split 1 t_bn_p36_193 t_bn_p36_194

private theorem ok_bn_p36_195 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_195 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_193 ok_bn_p36_194

private def t_bn_p36_196 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3389341], [0, 0, 0, 4119704], [0, 0, 0, 4850066], [0, 0, 0, 5580429], [0, 0, 0, 6310792]⟩) (.active ⟨[0, 0, 0, 88675], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 6975061], [0, 0, 0, 8121020], [0, 0, 0, 9545778], [0, 0, 0, 10970537], [0, 0, 0, 12395296]⟩) (.active ⟨[3218244, 0, 0, 0], [2264360, 0, 0, 0], [1031677, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3345255], [0, 0, 0, 4075171], [0, 0, 0, 4805087], [0, 0, 0, 5535003], [0, 0, 0, 6264919]⟩) (.active ⟨[0, 0, 0, 118563], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 6976277], [0, 0, 0, 8079910], [0, 0, 0, 9503797], [0, 0, 0, 10927684], [0, 0, 0, 12351571]⟩) (.active ⟨[3192204, 0, 0, 0], [2293707, 0, 0, 0], [1074956, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_196 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_196 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_197 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3412571], [0, 0, 0, 4142933], [0, 0, 0, 4873296], [0, 0, 0, 5603659], [0, 0, 0, 6334021]⟩) (.active ⟨[0, 0, 0, 48430], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2551664], [0, 0, 0, 3094663], [0, 0, 0, 3637663], [0, 0, 0, 4180663], [0, 0, 0, 4723663]⟩) (.active ⟨[0, 0, 0, 892459], [0, 0, 0, 349460], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2518824], [0, 0, 0, 3061492], [0, 0, 0, 3604160], [0, 0, 0, 4146828], [0, 0, 0, 4689495]⟩) (.active ⟨[0, 0, 0, 911330], [0, 0, 0, 368663], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3584479], [0, 0, 0, 3996526], [0, 0, 0, 4408573], [0, 0, 0, 4820621], [0, 0, 0, 5232668]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 2748896], [0, 0, 0, 3066998], [0, 0, 0, 3385100], [0, 0, 0, 3703202], [0, 0, 0, 4021304]⟩) (.active ⟨[0, 0, 0, 681259], [0, 0, 0, 363157], [0, 0, 0, 45055], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_197 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_197 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_198 : SlimCountTreeJ := .split 1 t_bn_p36_196 t_bn_p36_197

private theorem ok_bn_p36_198 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_198 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 3200000⟩, lamU := ⟨302215, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 3200000⟩, lamU := ⟨362658, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_196 ok_bn_p36_197

private def t_bn_p36_199 : SlimCountTreeJ := .split 0 t_bn_p36_195 t_bn_p36_198

private theorem ok_bn_p36_199 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_199 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_195 ok_bn_p36_198

private def t_bn_p36_200 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_bn_p36_200 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_200 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_201 : SlimCountTreeJ := .split 3 t_bn_p36_199 t_bn_p36_200

private theorem ok_bn_p36_201 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_201 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_199 ok_bn_p36_200

private def t_bn_p36_202 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 153746514957823697⟩), (false, ⟨false, 131106098189392769⟩), (false, ⟨false, 125445993997285037⟩), (false, ⟨false, 122615941901231171⟩), (false, ⟨false, 122262185389224437⟩), (false, ⟨false, 122085307133221070⟩), (false, ⟨false, 122041087569220228⟩), (true, ⟨false, 92951031023546892⟩), (true, ⟨false, 91498671163803971⟩), (true, ⟨false, 90772491233932511⟩), (true, ⟨false, 90590946251464646⟩), (true, ⟨false, 90500173760230713⟩)], [(false, ⟨false, 122015663479078142⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 3557465], [0, 0, 0, 3752667], [0, 0, 0, 4295851], [0, 0, 0, 4839035], [0, 0, 0, 5382219]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 3 (.slim (.leaf ⟨⟨[(false, ⟨false, 153836521012051150⟩), (false, ⟨false, 131420538800952463⟩), (false, ⟨false, 120212547695403119⟩), (true, ⟨false, 90273050072940738⟩), (true, ⟨false, 87452017258161339⟩), (true, ⟨false, 86746759054466489⟩), (true, ⟨false, 86658601779004632⟩), (true, ⟨false, 86614523141273704⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 3598120], [0, 0, 0, 3506493], [0, 0, 0, 3778085], [0, 0, 0, 4049676], [0, 0, 0, 4321268]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6910013], [0, 0, 0, 7413170], [0, 0, 0, 7916328], [0, 0, 0, 8419485], [0, 0, 0, 8922643]⟩) (.active ⟨[3470668, 0, 0, 0], [3973825, 0, 0, 0], [4476983, 0, 0, 0], [4980141, 0, 0, 0], [5483298, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 155701060272870100⟩), (false, ⟨false, 132754947019304613⟩), (false, ⟨false, 127018418705913241⟩), (false, ⟨false, 124150154549217555⟩), (false, ⟨false, 123433088510043633⟩), (false, ⟨false, 123074555490456672⟩), (false, ⟨false, 122984922235559932⟩), (true, ⟨false, 92890847821427367⟩), (true, ⟨false, 91439428324217564⟩), (true, ⟨false, 91348714605641951⟩), (true, ⟨false, 91303357746354144⟩)], [(false, ⟨false, 122959297103361669⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 2690417], [0, 0, 0, 2833477], [0, 0, 0, 3245655], [0, 0, 0, 3657833], [0, 0, 0, 4070011]⟩) (.active ⟨[0, 0, 0, 751182], [0, 0, 0, 608122], [0, 0, 0, 195944], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 3 (.slim (.leaf ⟨⟨[(false, ⟨false, 154782689812680868⟩), (false, ⟨false, 132230670773351050⟩), (false, ⟨false, 126592666013518595⟩), (false, ⟨false, 123773663633602368⟩), (false, ⟨false, 122364162443644254⟩), (false, ⟨false, 121659411848665197⟩), (false, ⟨false, 121307036551175669⟩), (false, ⟨false, 121218942726803287⟩), (false, ⟨false, 121174895814617096⟩), (true, ⟨false, 90208076157319270⟩), (true, ⟨false, 87389073777403042⟩)], [(false, ⟨false, 121150065658309011⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 3585844], [0, 0, 0, 3487845], [0, 0, 0, 3759431], [0, 0, 0, 4031017], [0, 0, 0, 4302603]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6871536], [0, 0, 0, 7374683], [0, 0, 0, 7877830], [0, 0, 0, 8380977], [0, 0, 0, 8884124]⟩) (.active ⟨[440908, 0, 0, 0], [870, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))))

private theorem ok_bn_p36_202 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_202 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_203 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 153746514957823697⟩), (false, ⟨false, 131106098189392769⟩), (false, ⟨false, 125445993997285037⟩), (false, ⟨false, 122615941901231171⟩), (false, ⟨false, 122262185389224437⟩), (false, ⟨false, 122085307133221070⟩), (false, ⟨false, 122041087569220228⟩), (true, ⟨false, 92951031023546892⟩), (true, ⟨false, 91498671163803971⟩), (true, ⟨false, 90772491233932511⟩), (true, ⟨false, 90590946251464646⟩), (true, ⟨false, 90500173760230713⟩)], [(false, ⟨false, 122015663479078142⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 4084214], [0, 0, 0, 4290307], [0, 0, 0, 4496400], [0, 0, 0, 4702494], [0, 0, 0, 4908587]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5888057], [0, 0, 0, 6159649], [0, 0, 0, 6431241], [0, 0, 0, 6702833], [0, 0, 0, 6974425]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 153836521012051150⟩), (false, ⟨false, 131420538800952463⟩), (false, ⟨false, 120212547695403119⟩), (true, ⟨false, 90273050072940738⟩), (true, ⟨false, 87452017258161339⟩), (true, ⟨false, 86746759054466489⟩), (true, ⟨false, 86658601779004632⟩), (true, ⟨false, 86614523141273704⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 5407636], [0, 0, 0, 5950820], [0, 0, 0, 6494004], [0, 0, 0, 7037188], [0, 0, 0, 7580372]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 155701060272870100⟩), (false, ⟨false, 132754947019304613⟩), (false, ⟨false, 127018418705913241⟩), (false, ⟨false, 124150154549217555⟩), (false, ⟨false, 123433088510043633⟩), (false, ⟨false, 123074555490456672⟩), (false, ⟨false, 122984922235559932⟩), (true, ⟨false, 92890847821427367⟩), (true, ⟨false, 91439428324217564⟩), (true, ⟨false, 91348714605641951⟩), (true, ⟨false, 91303357746354144⟩)], [(false, ⟨false, 122959297103361669⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 4070011], [0, 0, 0, 4276100], [0, 0, 0, 4482189], [0, 0, 0, 4688278], [0, 0, 0, 4894367]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5857101], [0, 0, 0, 6128687], [0, 0, 0, 6400273], [0, 0, 0, 6671860], [0, 0, 0, 6943446]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 154782689812680868⟩), (false, ⟨false, 132230670773351050⟩), (false, ⟨false, 126592666013518595⟩), (false, ⟨false, 123773663633602368⟩), (false, ⟨false, 122364162443644254⟩), (false, ⟨false, 121659411848665197⟩), (false, ⟨false, 121307036551175669⟩), (false, ⟨false, 121218942726803287⟩), (false, ⟨false, 121174895814617096⟩), (true, ⟨false, 90208076157319270⟩), (true, ⟨false, 87389073777403042⟩)], [(false, ⟨false, 121150065658309011⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 4089320], [0, 0, 0, 4501498], [0, 0, 0, 4913676], [0, 0, 0, 5325854], [0, 0, 0, 5738032]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p36_203 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_203 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_204 : SlimCountTreeJ := .split 3 t_bn_p36_202 t_bn_p36_203

private theorem ok_bn_p36_204 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_204 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_202 ok_bn_p36_203

private def t_bn_p36_205 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3105831], [0, 0, 0, 3230624], [0, 0, 0, 3773808], [0, 0, 0, 4316991], [0, 0, 0, 4860175]⟩) (.active ⟨[0, 0, 0, 300243], [0, 0, 0, 175450], [367732, 0, 0, 0], [910916, 0, 0, 0], [1454100, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3105302], [0, 0, 0, 3219016], [0, 0, 0, 3762188], [0, 0, 0, 4305361], [0, 0, 0, 4848533]⟩) (.active ⟨[0, 0, 0, 286539], [0, 0, 0, 172825], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4860175], [0, 0, 0, 5403359], [0, 0, 0, 5946543], [0, 0, 0, 6489727], [0, 0, 0, 7032911]⟩) (.active ⟨[1454100, 0, 0, 0], [1997284, 0, 0, 0], [2540468, 0, 0, 0], [3083652, 0, 0, 0], [3626836, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4848533], [0, 0, 0, 5391705], [0, 0, 0, 5934878], [0, 0, 0, 6478050], [0, 0, 0, 7021223]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_205 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_205 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_206 : SlimCountTreeJ := .split 1 t_bn_p36_204 t_bn_p36_205

private theorem ok_bn_p36_206 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_206 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_204 ok_bn_p36_205

private def t_bn_p36_207 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_207 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_207 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_208 : SlimCountTreeJ := .split 2 t_bn_p36_206 t_bn_p36_207

private theorem ok_bn_p36_208 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_208 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_206 ok_bn_p36_207

private def t_bn_p36_209 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3455274], [0, 0, 0, 3820455], [0, 0, 0, 4185636], [0, 0, 0, 4550818], [0, 0, 0, 4915999]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 157391274477045527⟩), (false, ⟨false, 134183873518402333⟩), (false, ⟨false, 128382023278741534⟩), (false, ⟨false, 125481098158911135⟩), (false, ⟨false, 124030635598995935⟩), (false, ⟨false, 123939981689001235⟩), (false, ⟨false, 123894654734003885⟩), (true, ⟨false, 92829603834572774⟩), (true, ⟨false, 92104372554615174⟩), (true, ⟨false, 92059045599617824⟩)], [(false, ⟨false, 123868837403435326⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 4257258], [0, 0, 0, 4528758], [0, 0, 0, 4800258], [0, 0, 0, 5071758], [0, 0, 0, 5343258]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5623687], [0, 0, 0, 5338711], [0, 0, 0, 5841698], [0, 0, 0, 6344685], [0, 0, 0, 6847673]⟩) (.active ⟨[1424946, 0, 0, 0], [1777732, 0, 0, 0], [1342554, 0, 0, 0], [907375, 0, 0, 0], [472197, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupled 12 ⟨[1454570, 0, 0], [1463618, 0, 0], [1337993, 0, 0], [1212368, 0, 0], [1086743, 0, 0]⟩)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6847673], [0, 0, 0, 7350660], [0, 0, 0, 7853647], [0, 0, 0, 8356634], [0, 0, 0, 8859622]⟩) (.active ⟨[472197, 0, 0, 0], [37018, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupled 14 ⟨[586597, 0, 0], [518788, 0, 0], [450978, 0, 0], [383169, 0, 0], [315360, 0, 0]⟩)⟩, [], [6], 4, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3437179], [0, 0, 0, 3802137], [0, 0, 0, 4167095], [0, 0, 0, 4532052], [0, 0, 0, 4897010]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 157422436658516598⟩), (false, ⟨false, 134230616790608939⟩), (false, ⟨false, 128432661823632024⟩), (false, ⟨false, 125533684340143567⟩), (false, ⟨false, 124808939969271452⟩), (false, ⟨false, 124763643446091944⟩), (true, ⟨false, 139150919207445951⟩), (true, ⟨false, 115959099339538292⟩), (true, ⟨false, 104363189405584463⟩), (true, ⟨false, 98565234438607548⟩), (true, ⟨false, 95666256955119091⟩), (true, ⟨false, 94216768213374862⟩), (true, ⟨false, 93492023842502748⟩), (true, ⟨false, 93129651657066691⟩), (true, ⟨false, 92948465564348662⟩), (true, ⟨false, 92857872517989648⟩), (true, ⟨false, 92812575994810141⟩)], [(false, ⟨false, 124737644391893940⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 4236229], [0, 0, 0, 4507563], [0, 0, 0, 4778897], [0, 0, 0, 5050231], [0, 0, 0, 5321565]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5618914], [0, 0, 0, 5313403], [0, 0, 0, 5816083], [0, 0, 0, 6318763], [0, 0, 0, 6821442]⟩) (.active ⟨[1413690, 0, 0, 0], [1791622, 0, 0, 0], [1361362, 0, 0, 0], [931102, 0, 0, 0], [500843, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupled 12 ⟨[1446493, 0, 0], [1463815, 0, 0], [1339609, 0, 0], [1215404, 0, 0], [1091199, 0, 0]⟩)⟩, [], [4, 6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6821442], [0, 0, 0, 7324122], [0, 0, 0, 7826801], [0, 0, 0, 8329481], [0, 0, 0, 8832161]⟩) (.active ⟨[500843, 0, 0, 0], [70583, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7021516], [0, 0, 0, 7524195], [0, 0, 0, 8026875], [0, 0, 0, 8529555], [0, 0, 0, 9032234]⟩) (.active ⟨[382990, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p36_209 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_209 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_210 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5826880], [0, 0, 0, 6098380], [0, 0, 0, 6369880], [0, 0, 0, 6641380], [0, 0, 0, 6912880]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 154815748218757927⟩), (false, ⟨false, 132280258382466639⟩), (false, ⟨false, 126646385923393817⟩), (false, ⟨false, 123829449693857406⟩), (false, ⟨false, 122420981579089200⟩), (false, ⟨false, 122068864550397148⟩), (true, ⟨false, 90141959345165151⟩), (true, ⟨false, 88733491230396945⟩), (true, ⟨false, 88381374201704893⟩), (true, ⟨false, 88205315687358867⟩), (true, ⟨false, 88161301058772360⟩)], [(false, ⟨false, 122043848423602864⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 4074030], [0, 0, 0, 4486077], [0, 0, 0, 4898125], [0, 0, 0, 5310172], [0, 0, 0, 5722219]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 7, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 157422436658516598⟩), (false, ⟨false, 134230616790608939⟩), (false, ⟨false, 128432661823632024⟩), (false, ⟨false, 125533684340143567⟩), (false, ⟨false, 124808939969271452⟩), (false, ⟨false, 124763643446091944⟩), (true, ⟨false, 139150919207445951⟩), (true, ⟨false, 115959099339538292⟩), (true, ⟨false, 104363189405584463⟩), (true, ⟨false, 98565234438607548⟩), (true, ⟨false, 95666256955119091⟩), (true, ⟨false, 94216768213374862⟩), (true, ⟨false, 93492023842502748⟩), (true, ⟨false, 93129651657066691⟩), (true, ⟨false, 92948465564348662⟩), (true, ⟨false, 92857872517989648⟩), (true, ⟨false, 92812575994810141⟩)], [(false, ⟨false, 124737644391893940⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 5321565], [0, 0, 0, 5864233], [0, 0, 0, 6406900], [0, 0, 0, 6949568], [0, 0, 0, 7492236]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6412370], [0, 0, 0, 6777328], [0, 0, 0, 7142286], [0, 0, 0, 7507243], [0, 0, 0, 7872201]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupled 14 ⟨[320830, 0, 0], [253788, 0, 0], [186745, 0, 0], [119702, 0, 0], [52659, 0, 0]⟩)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4441243], [0, 0, 0, 4647141], [0, 0, 0, 4853038], [0, 0, 0, 5058936], [0, 0, 0, 5264833]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))))

private theorem ok_bn_p36_210 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_210 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_211 : SlimCountTreeJ := .split 3 t_bn_p36_209 t_bn_p36_210

private theorem ok_bn_p36_211 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_211 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_209 ok_bn_p36_210

private def t_bn_p36_212 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3103381], [0, 0, 0, 3206258], [0, 0, 0, 3749258], [0, 0, 0, 4292258], [0, 0, 0, 4835258]⟩) (.active ⟨[0, 0, 0, 274583], [0, 0, 0, 171707], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3100090], [0, 0, 0, 3192368], [0, 0, 0, 3735035], [0, 0, 0, 4277703], [0, 0, 0, 4820371]⟩) (.active ⟨[0, 0, 0, 264350], [0, 0, 0, 172072], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4059620], [0, 0, 0, 4434019], [0, 0, 0, 5163935], [0, 0, 0, 5893851], [0, 0, 0, 6623767]⟩) (.active ⟨[323432, 0, 0, 0], [54190, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4835258], [0, 0, 0, 5378258], [0, 0, 0, 5921258], [0, 0, 0, 6464258], [0, 0, 0, 7007258]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4820371], [0, 0, 0, 5363039], [0, 0, 0, 5905707], [0, 0, 0, 6448375], [0, 0, 0, 6991043]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4935880], [0, 0, 0, 5478548], [0, 0, 0, 6021216], [0, 0, 0, 6563884], [0, 0, 0, 7106552]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_212 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_212 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_213 : SlimCountTreeJ := .split 1 t_bn_p36_211 t_bn_p36_212

private theorem ok_bn_p36_213 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_213 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨362658, 3200000⟩, lamU := ⟨423101, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨423101, 3200000⟩, lamU := ⟨483544, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_211 ok_bn_p36_212

private def t_bn_p36_214 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_214 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_214 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_215 : SlimCountTreeJ := .split 2 t_bn_p36_213 t_bn_p36_214

private theorem ok_bn_p36_215 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_215 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_213 ok_bn_p36_214

private def t_bn_p36_216 : SlimCountTreeJ := .split 0 t_bn_p36_208 t_bn_p36_215

private theorem ok_bn_p36_216 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_216 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_208 ok_bn_p36_215

private def t_bn_p36_217 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 3201718], [0, 0, 0, 3700410], [0, 0, 0, 4199101], [0, 0, 0, 4697792], [0, 0, 0, 5196483]⟩) (.active ⟨[0, 0, 0, 223160], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 7032911], [0, 0, 0, 7576095], [0, 0, 0, 8119279], [0, 0, 0, 8662462], [0, 0, 0, 9205646]⟩) (.active ⟨[3626836, 0, 0, 0], [4170020, 0, 0, 0], [4713204, 0, 0, 0], [5256387, 0, 0, 0], [5799571, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 7021223], [0, 0, 0, 7564395], [0, 0, 0, 8107567], [0, 0, 0, 8650740], [0, 0, 0, 9193912]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_217 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_217 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_218 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 157367521899199877⟩), (false, ⟨false, 134148244651633858⟩), (false, ⟨false, 128343425339742353⟩), (false, ⟨false, 126892220511769477⟩), (false, ⟨false, 126529419304776258⟩), (false, ⟨false, 126484069153902105⟩), (true, ⟨false, 139315663485396111⟩), (true, ⟨false, 116096386237830092⟩), (true, ⟨false, 104486747614047083⟩), (true, ⟨false, 98681928302155578⟩), (true, ⟨false, 95779518646209826⟩), (true, ⟨false, 95053916232223388⟩), (true, ⟨false, 94691115025230169⟩), (true, ⟨false, 94645764874356016⟩)], [], (.normalized 17 (.active ⟨[0, 0, 0, 3448617], [0, 0, 0, 3946838], [0, 0, 0, 4445058], [0, 0, 0, 4943278], [0, 0, 0, 5441499]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5317350], [0, 0, 0, 5729397], [0, 0, 0, 6141444], [0, 0, 0, 6553492], [0, 0, 0, 6965539]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5305045], [0, 0, 0, 5716840], [0, 0, 0, 6128635], [0, 0, 0, 6540431], [0, 0, 0, 6952226]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 7106552], [0, 0, 0, 7649220], [0, 0, 0, 8191888], [0, 0, 0, 8734555], [0, 0, 0, 9277223]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_218 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_218 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_219 : SlimCountTreeJ := .split 0 t_bn_p36_217 t_bn_p36_218

private theorem ok_bn_p36_219 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_219 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_217 ok_bn_p36_218

private def t_bn_p36_220 : SlimCountTreeJ := .split 3 t_bn_p36_216 t_bn_p36_219

private theorem ok_bn_p36_220 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_220 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_216 ok_bn_p36_219

private def t_bn_p36_221 : SlimCountTreeJ := .split 1 t_bn_p36_201 t_bn_p36_220

private theorem ok_bn_p36_221 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_221 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_201 ok_bn_p36_220

private def t_bn_p36_222 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_222 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_222 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_223 : SlimCountTreeJ := .split 3 t_bn_p36_221 t_bn_p36_222

private theorem ok_bn_p36_223 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_223 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_221 ok_bn_p36_222

private def t_bn_p36_224 : SlimCountTreeJ := .split 1 t_bn_p36_192 t_bn_p36_223

private theorem ok_bn_p36_224 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨60443, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_224 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨60443, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_192 ok_bn_p36_223

private def t_bn_p36_225 : SlimCountTreeJ := .split 3 t_bn_p36_177 t_bn_p36_224

private theorem ok_bn_p36_225 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨60443, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_225 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨60443, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨60443, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_177 ok_bn_p36_224

private def t_bn_p36_226 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.split 3 (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 109948107821980521⟩), (false, ⟨false, 92362638433379790⟩), (false, ⟨false, 83569903739079424⟩), (false, ⟨false, 81371720065504332⟩), (false, ⟨false, 80822174147110559⟩), (false, ⟨false, 80753480907311337⟩), (false, ⟨false, 80719134287411726⟩), (true, ⟨false, 70341877554402923⟩), (true, ⟨false, 35170938777201461⟩), (true, ⟨false, 30774571430051278⟩), (true, ⟨false, 28576387756476186⟩), (true, ⟨false, 27477295919688640⟩)], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110080774877943692⟩), (false, ⟨false, 92528472253333753⟩), (false, ⟨false, 83752320941028784⟩), (false, ⟨false, 81558283112952541⟩), (true, ⟨false, 70209210498439753⟩), (true, ⟨false, 35104605249219876⟩), (true, ⟨false, 30716529593067391⟩), (true, ⟨false, 28522491764991149⟩), (true, ⟨false, 27973982307972088⟩)], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p36_226 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_226 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_227 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110215752328070530⟩), (false, ⟨false, 92697194065992301⟩), (false, ⟨false, 83937914934953186⟩), (false, ⟨false, 82843005043573296⟩), (false, ⟨false, 82569277570728323⟩), (false, ⟨false, 82432413834305837⟩), (false, ⟨false, 82363981966094594⟩), (false, ⟨false, 82329766031988972⟩), (true, ⟨false, 70074233048312915⟩), (true, ⟨false, 35037116524156457⟩), (true, ⟨false, 30657476958636899⟩), (true, ⟨false, 28467657175877120⟩), (true, ⟨false, 28433441241771498⟩)], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110353082590260985⟩), (false, ⟨false, 92868856893730370⟩), (false, ⟨false, 84126744045465062⟩), (false, ⟨false, 83580361992448480⟩), (false, ⟨false, 83307170965940189⟩), (false, ⟨false, 83170575452686043⟩), (false, ⟨false, 83102277696058970⟩), (false, ⟨false, 83068128817745434⟩), (true, ⟨false, 69936902786122459⟩), (true, ⟨false, 34968451393061229⟩), (true, ⟨false, 30597394968928575⟩), (true, ⟨false, 29504630862895411⟩), (true, ⟨false, 28958248809878829⟩), (true, ⟨false, 28889951053251756⟩), (true, ⟨false, 28855802174938219⟩)], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p36_227 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_227 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_228 : SlimCountTreeJ := .split 0 t_bn_p36_226 t_bn_p36_227

private theorem ok_bn_p36_228 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_228 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_226 ok_bn_p36_227

private def t_bn_p36_229 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 111766070662856250⟩), (false, ⟨false, 92675417732978745⟩), (false, ⟨false, 90289086116744057⟩), (false, ⟨false, 89692503212685385⟩), (false, ⟨false, 89617930349678051⟩), (true, ⟨false, 76362611719510017⟩), (true, ⟨false, 57271958789632512⟩), (true, ⟨false, 47726632324693760⟩), (true, ⟨false, 42953969092224384⟩), (true, ⟨false, 40567637475989696⟩), (true, ⟨false, 39374471667872352⟩), (true, ⟨false, 38777888763813680⟩), (true, ⟨false, 38628743037799012⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 20831239], [0, 0, 0, 20185319], [0, 0, 0, 19539399], [0, 0, 0, 18893479], [0, 0, 0, 18247559]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110859992217598836⟩), (false, ⟨false, 92522656802154831⟩), (false, ⟨false, 87938322948293829⟩), (false, ⟨false, 85646156021363328⟩), (false, ⟨false, 85359635155497015⟩), (false, ⟨false, 85323820047263726⟩), (true, ⟨false, 73349341661776019⟩), (true, ⟨false, 36674670830888009⟩), (true, ⟨false, 34382503903957508⟩), (true, ⟨false, 33236420440492257⟩), (true, ⟨false, 33093160007559100⟩), (true, ⟨false, 33021529791092522⟩), (true, ⟨false, 32985714682859233⟩)], [(false, ⟨false, 85300473773097983⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 15539595], [0, 0, 0, 15059375], [0, 0, 0, 14579156], [0, 0, 0, 14098936], [0, 0, 0, 13618716]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 111884797864269052⟩), (false, ⟨false, 92823826734744748⟩), (false, ⟨false, 91632516039149479⟩), (false, ⟨false, 91036860691351844⟩), (false, ⟨false, 90739033017453027⟩), (false, ⟨false, 90590119180503618⟩), (false, ⟨false, 90515662262028914⟩), (false, ⟨false, 90478433802791562⟩), (true, ⟨false, 76243884518097216⟩), (true, ⟨false, 57182913388572912⟩), (true, ⟨false, 47652427823810760⟩), (true, ⟨false, 42887185041429684⟩), (true, ⟨false, 40504563650239146⟩), (true, ⟨false, 39313252954643877⟩), (true, ⟨false, 39164339117694468⟩)], [(false, ⟨false, 90451657669756103⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 20644363], [0, 0, 0, 20005406], [0, 0, 0, 19366450], [0, 0, 0, 18727493], [0, 0, 0, 18088537]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110985712753927784⟩), (false, ⟨false, 92679807472566016⟩), (false, ⟨false, 88103331152225574⟩), (false, ⟨false, 86959212072140463⟩), (false, ⟨false, 86387152532097908⟩), (false, ⟨false, 86244137647087269⟩), (false, ⟨false, 86172630204581949⟩), (false, ⟨false, 86136876483329289⟩), (true, ⟨false, 73223621125447071⟩), (true, ⟨false, 36611810562723535⟩), (true, ⟨false, 34323572402553314⟩), (true, ⟨false, 33751512862510758⟩), (true, ⟨false, 33608497977500119⟩), (true, ⟨false, 33536990534994799⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 15399972], [0, 0, 0, 14924929], [0, 0, 0, 14449887], [0, 0, 0, 13974844], [0, 0, 0, 13499802]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 111766070662856250⟩), (false, ⟨false, 92675417732978745⟩), (false, ⟨false, 90289086116744057⟩), (false, ⟨false, 89692503212685385⟩), (false, ⟨false, 89617930349678051⟩), (true, ⟨false, 76362611719510017⟩), (true, ⟨false, 57271958789632512⟩), (true, ⟨false, 47726632324693760⟩), (true, ⟨false, 42953969092224384⟩), (true, ⟨false, 40567637475989696⟩), (true, ⟨false, 39374471667872352⟩), (true, ⟨false, 38777888763813680⟩), (true, ⟨false, 38628743037799012⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110859992217598836⟩), (false, ⟨false, 92522656802154831⟩), (false, ⟨false, 87938322948293829⟩), (false, ⟨false, 85646156021363328⟩), (false, ⟨false, 85359635155497015⟩), (false, ⟨false, 85323820047263726⟩), (true, ⟨false, 73349341661776019⟩), (true, ⟨false, 36674670830888009⟩), (true, ⟨false, 34382503903957508⟩), (true, ⟨false, 33236420440492257⟩), (true, ⟨false, 33093160007559100⟩), (true, ⟨false, 33021529791092522⟩), (true, ⟨false, 32985714682859233⟩)], [(false, ⟨false, 85300473773097983⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 111884797864269052⟩), (false, ⟨false, 92823826734744748⟩), (false, ⟨false, 91632516039149479⟩), (false, ⟨false, 91036860691351844⟩), (false, ⟨false, 90739033017453027⟩), (false, ⟨false, 90590119180503618⟩), (false, ⟨false, 90515662262028914⟩), (false, ⟨false, 90478433802791562⟩), (true, ⟨false, 76243884518097216⟩), (true, ⟨false, 57182913388572912⟩), (true, ⟨false, 47652427823810760⟩), (true, ⟨false, 42887185041429684⟩), (true, ⟨false, 40504563650239146⟩), (true, ⟨false, 39313252954643877⟩), (true, ⟨false, 39164339117694468⟩)], [(false, ⟨false, 90451657669756103⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110985712753927784⟩), (false, ⟨false, 92679807472566016⟩), (false, ⟨false, 88103331152225574⟩), (false, ⟨false, 86959212072140463⟩), (false, ⟨false, 86387152532097908⟩), (false, ⟨false, 86244137647087269⟩), (false, ⟨false, 86172630204581949⟩), (false, ⟨false, 86136876483329289⟩), (true, ⟨false, 73223621125447071⟩), (true, ⟨false, 36611810562723535⟩), (true, ⟨false, 34323572402553314⟩), (true, ⟨false, 33751512862510758⟩), (true, ⟨false, 33608497977500119⟩), (true, ⟨false, 33536990534994799⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_229 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_229 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_230 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 109948107821980521⟩), (false, ⟨false, 92362638433379790⟩), (false, ⟨false, 83569903739079424⟩), (false, ⟨false, 81371720065504332⟩), (false, ⟨false, 80822174147110559⟩), (false, ⟨false, 80753480907311337⟩), (false, ⟨false, 80719134287411726⟩), (true, ⟨false, 70341877554402923⟩), (true, ⟨false, 35170938777201461⟩), (true, ⟨false, 30774571430051278⟩), (true, ⟨false, 28576387756476186⟩), (true, ⟨false, 27477295919688640⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 15590946], [0, 0, 0, 15110726], [0, 0, 0, 14630507], [0, 0, 0, 14150287], [0, 0, 0, 13670068]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110080774877943692⟩), (false, ⟨false, 92528472253333753⟩), (false, ⟨false, 83752320941028784⟩), (false, ⟨false, 81558283112952541⟩), (true, ⟨false, 70209210498439753⟩), (true, ⟨false, 35104605249219876⟩), (true, ⟨false, 30716529593067391⟩), (true, ⟨false, 28522491764991149⟩), (true, ⟨false, 27973982307972088⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 15451109], [0, 0, 0, 14976067], [0, 0, 0, 14501024], [0, 0, 0, 14025982], [0, 0, 0, 13550939]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 109170046890702464⟩), (false, ⟨false, 92369899395030071⟩), (false, ⟨false, 83969825647193875⟩), (false, ⟨false, 79769788773275777⟩), (false, ⟨false, 77669770336316728⟩), (false, ⟨false, 77144765727076965⟩), (false, ⟨false, 76882263422457084⟩), (false, ⟨false, 76751012270147143⟩), (false, ⟨false, 76685386693992173⟩), (false, ⟨false, 76652573905914688⟩), (true, ⟨false, 67200589982689569⟩), (true, ⟨false, 33600294991344784⟩), (true, ⟨false, 25200221243508588⟩), (true, ⟨false, 23100202806549539⟩), (true, ⟨false, 22575198197309776⟩), (true, ⟨false, 22509572621154805⟩), (true, ⟨false, 22476759833077320⟩)], [(false, ⟨false, 76644106348053872⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 15501790], [0, 0, 0, 15264268], [0, 0, 0, 15026747], [0, 0, 0, 14789226], [0, 0, 0, 14551705]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109170046890702464⟩), (false, ⟨false, 92369899395030071⟩), (false, ⟨false, 83969825647193875⟩), (false, ⟨false, 79769788773275777⟩), (false, ⟨false, 77669770336316728⟩), (false, ⟨false, 77144765727076965⟩), (false, ⟨false, 76882263422457084⟩), (false, ⟨false, 76751012270147143⟩), (false, ⟨false, 76685386693992173⟩), (false, ⟨false, 76652573905914688⟩), (true, ⟨false, 67200589982689569⟩), (true, ⟨false, 33600294991344784⟩), (true, ⟨false, 25200221243508588⟩), (true, ⟨false, 23100202806549539⟩), (true, ⟨false, 22575198197309776⟩), (true, ⟨false, 22509572621154805⟩), (true, ⟨false, 22476759833077320⟩)], [(false, ⟨false, 76644106348053872⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 14551705], [0, 0, 0, 14314183], [0, 0, 0, 14076662], [0, 0, 0, 13839141], [0, 0, 0, 13601620]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward))

private theorem ok_bn_p36_230 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_230 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_231 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 109948107821980521⟩), (false, ⟨false, 92362638433379790⟩), (false, ⟨false, 83569903739079424⟩), (false, ⟨false, 81371720065504332⟩), (false, ⟨false, 80822174147110559⟩), (false, ⟨false, 80753480907311337⟩), (false, ⟨false, 80719134287411726⟩), (true, ⟨false, 70341877554402923⟩), (true, ⟨false, 35170938777201461⟩), (true, ⟨false, 30774571430051278⟩), (true, ⟨false, 28576387756476186⟩), (true, ⟨false, 27477295919688640⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18386937], [0, 0, 0, 17741017], [0, 0, 0, 17095097], [0, 0, 0, 16449177], [0, 0, 0, 15803257]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110080774877943692⟩), (false, ⟨false, 92528472253333753⟩), (false, ⟨false, 83752320941028784⟩), (false, ⟨false, 81558283112952541⟩), (true, ⟨false, 70209210498439753⟩), (true, ⟨false, 35104605249219876⟩), (true, ⟨false, 30716529593067391⟩), (true, ⟨false, 28522491764991149⟩), (true, ⟨false, 27973982307972088⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18226703], [0, 0, 0, 17587747], [0, 0, 0, 16948790], [0, 0, 0, 16309834], [0, 0, 0, 15670878]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109170046890702464⟩), (false, ⟨false, 92369899395030071⟩), (false, ⟨false, 83969825647193875⟩), (false, ⟨false, 79769788773275777⟩), (false, ⟨false, 77669770336316728⟩), (false, ⟨false, 77144765727076965⟩), (false, ⟨false, 76882263422457084⟩), (false, ⟨false, 76751012270147143⟩), (false, ⟨false, 76685386693992173⟩), (false, ⟨false, 76652573905914688⟩), (true, ⟨false, 67200589982689569⟩), (true, ⟨false, 33600294991344784⟩), (true, ⟨false, 25200221243508588⟩), (true, ⟨false, 23100202806549539⟩), (true, ⟨false, 22575198197309776⟩), (true, ⟨false, 22509572621154805⟩), (true, ⟨false, 22476759833077320⟩)], [(false, ⟨false, 76644106348053872⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 18294871], [0, 0, 0, 17655915], [0, 0, 0, 17016958], [0, 0, 0, 16378002], [0, 0, 0, 15739045]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward))

private theorem ok_bn_p36_231 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_231 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_232 : SlimCountTreeJ := .split 3 t_bn_p36_230 t_bn_p36_231

private theorem ok_bn_p36_232 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_232 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_230 ok_bn_p36_231

private def t_bn_p36_233 : SlimCountTreeJ := .split 1 t_bn_p36_229 t_bn_p36_232

private theorem ok_bn_p36_233 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_233 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_229 ok_bn_p36_232

private def t_bn_p36_234 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_234 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_234 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_235 : SlimCountTreeJ := .split 2 t_bn_p36_233 t_bn_p36_234

private theorem ok_bn_p36_235 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_235 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_233 ok_bn_p36_234

private def t_bn_p36_236 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 112005600916997488⟩), (false, ⟨false, 92974830550655293⟩), (false, ⟨false, 91785407402758905⟩), (false, ⟨false, 91488051615784808⟩), (false, ⟨false, 91339373722297759⟩), (false, ⟨false, 91265034775554235⟩), (true, ⟨false, 76123081465368779⟩), (true, ⟨false, 57092311099026584⟩), (true, ⟨false, 47576925915855486⟩), (true, ⟨false, 42819233324269937⟩), (true, ⟨false, 40440387028477163⟩), (true, ⟨false, 39845675454528969⟩), (true, ⟨false, 39696997561041920⟩)], [(false, ⟨false, 91251513653648979⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 20453382], [0, 0, 0, 19821481], [0, 0, 0, 19189581], [0, 0, 0, 18557680], [0, 0, 0, 17925779]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 111113627045983572⟩), (false, ⟨false, 92839700337635751⟩), (false, ⟨false, 88271218660548795⟩), (false, ⟨false, 87129098241277056⟩), (false, ⟨false, 86986333188868088⟩), (false, ⟨false, 86914950662663604⟩), (true, ⟨false, 73095706833391283⟩), (true, ⟨false, 36547853416695641⟩), (true, ⟨false, 34263612578152163⟩), (true, ⟨false, 34120847525743195⟩), (true, ⟨false, 34049464999538711⟩), (true, ⟨false, 34013773736436469⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 20522464], [0, 0, 0, 19890563], [0, 0, 0, 19258662], [0, 0, 0, 18626761], [0, 0, 0, 17994860]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 112128518007643744⟩), (false, ⟨false, 93128476913963113⟩), (false, ⟨false, 92534725629785593⟩), (false, ⟨false, 92237849987696833⟩), (false, ⟨false, 92089412166652453⟩), (false, ⟨false, 92015193256130263⟩), (false, ⟨false, 91978083800869168⟩), (true, ⟨false, 76000164374722524⟩), (true, ⟨false, 57000123281041893⟩), (true, ⟨false, 47500102734201577⟩), (true, ⟨false, 42750092460781419⟩), (true, ⟨false, 40375087324071340⟩), (true, ⟨false, 40226649503026960⟩), (true, ⟨false, 40152430592504770⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 20259109], [0, 0, 0, 19634350], [0, 0, 0, 19009592], [0, 0, 0, 18384833], [0, 0, 0, 17760075]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 111243775409670943⟩), (false, ⟨false, 93002385792244965⟩), (false, ⟨false, 88442038387888470⟩), (false, ⟨false, 87871994962343908⟩), (false, ⟨false, 87729484105957767⟩), (false, ⟨false, 87658228677764697⟩), (true, ⟨false, 72965558469703912⟩), (true, ⟨false, 36482779234851956⟩), (true, ⟨false, 35342692383762832⟩), (true, ⟨false, 34772648958218270⟩), (true, ⟨false, 34487627245445989⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 20327225], [0, 0, 0, 19702466], [0, 0, 0, 19077707], [0, 0, 0, 18452949], [0, 0, 0, 17828190]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 112005600916997488⟩), (false, ⟨false, 92974830550655293⟩), (false, ⟨false, 91785407402758905⟩), (false, ⟨false, 91488051615784808⟩), (false, ⟨false, 91339373722297759⟩), (false, ⟨false, 91265034775554235⟩), (true, ⟨false, 76123081465368779⟩), (true, ⟨false, 57092311099026584⟩), (true, ⟨false, 47576925915855486⟩), (true, ⟨false, 42819233324269937⟩), (true, ⟨false, 40440387028477163⟩), (true, ⟨false, 39845675454528969⟩), (true, ⟨false, 39696997561041920⟩)], [(false, ⟨false, 91251513653648979⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 111113627045983572⟩), (false, ⟨false, 92839700337635751⟩), (false, ⟨false, 88271218660548795⟩), (false, ⟨false, 87129098241277056⟩), (false, ⟨false, 86986333188868088⟩), (false, ⟨false, 86914950662663604⟩), (true, ⟨false, 73095706833391283⟩), (true, ⟨false, 36547853416695641⟩), (true, ⟨false, 34263612578152163⟩), (true, ⟨false, 34120847525743195⟩), (true, ⟨false, 34049464999538711⟩), (true, ⟨false, 34013773736436469⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 112128518007643744⟩), (false, ⟨false, 93128476913963113⟩), (false, ⟨false, 92534725629785593⟩), (false, ⟨false, 92237849987696833⟩), (false, ⟨false, 92089412166652453⟩), (false, ⟨false, 92015193256130263⟩), (false, ⟨false, 91978083800869168⟩), (true, ⟨false, 76000164374722524⟩), (true, ⟨false, 57000123281041893⟩), (true, ⟨false, 47500102734201577⟩), (true, ⟨false, 42750092460781419⟩), (true, ⟨false, 40375087324071340⟩), (true, ⟨false, 40226649503026960⟩), (true, ⟨false, 40152430592504770⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 111243775409670943⟩), (false, ⟨false, 93002385792244965⟩), (false, ⟨false, 88442038387888470⟩), (false, ⟨false, 87871994962343908⟩), (false, ⟨false, 87729484105957767⟩), (false, ⟨false, 87658228677764697⟩), (true, ⟨false, 72965558469703912⟩), (true, ⟨false, 36482779234851956⟩), (true, ⟨false, 35342692383762832⟩), (true, ⟨false, 34772648958218270⟩), (true, ⟨false, 34487627245445989⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_236 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_236 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_237 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110215752328070530⟩), (false, ⟨false, 92697194065992301⟩), (false, ⟨false, 83937914934953186⟩), (false, ⟨false, 82843005043573296⟩), (false, ⟨false, 82569277570728323⟩), (false, ⟨false, 82432413834305837⟩), (false, ⟨false, 82363981966094594⟩), (false, ⟨false, 82329766031988972⟩), (true, ⟨false, 70074233048312915⟩), (true, ⟨false, 35037116524156457⟩), (true, ⟨false, 30657476958636899⟩), (true, ⟨false, 28467657175877120⟩), (true, ⟨false, 28433441241771498⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 15308426], [0, 0, 0, 14838629], [0, 0, 0, 14368832], [0, 0, 0, 13899035], [0, 0, 0, 13429238]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 109312039967517437⟩), (false, ⟨false, 92547390741048788⟩), (false, ⟨false, 84165066127814463⟩), (false, ⟨false, 79973903821197301⟩), (false, ⟨false, 77878322667888720⟩), (false, ⟨false, 77616375023725147⟩), (false, ⟨false, 77485401201643360⟩), (false, ⟨false, 77419914290602467⟩), (true, ⟨false, 67058596905874595⟩), (true, ⟨false, 33529298452937297⟩), (true, ⟨false, 25146973839702972⟩), (true, ⟨false, 23051392686394391⟩), (true, ⟨false, 22920418864312604⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 15358630], [0, 0, 0, 15123732], [0, 0, 0, 14888833], [0, 0, 0, 14653935], [0, 0, 0, 14419036]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109312039967517437⟩), (false, ⟨false, 92547390741048788⟩), (false, ⟨false, 84165066127814463⟩), (false, ⟨false, 79973903821197301⟩), (false, ⟨false, 77878322667888720⟩), (false, ⟨false, 77616375023725147⟩), (false, ⟨false, 77485401201643360⟩), (false, ⟨false, 77419914290602467⟩), (true, ⟨false, 67058596905874595⟩), (true, ⟨false, 33529298452937297⟩), (true, ⟨false, 25146973839702972⟩), (true, ⟨false, 23051392686394391⟩), (true, ⟨false, 22920418864312604⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 14419036], [0, 0, 0, 14184138], [0, 0, 0, 13949239], [0, 0, 0, 13714341], [0, 0, 0, 13479443]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110353082590260985⟩), (false, ⟨false, 92868856893730370⟩), (false, ⟨false, 84126744045465062⟩), (false, ⟨false, 83580361992448480⟩), (false, ⟨false, 83307170965940189⟩), (false, ⟨false, 83170575452686043⟩), (false, ⟨false, 83102277696058970⟩), (false, ⟨false, 83068128817745434⟩), (true, ⟨false, 69936902786122459⟩), (true, ⟨false, 34968451393061229⟩), (true, ⟨false, 30597394968928575⟩), (true, ⟨false, 29504630862895411⟩), (true, ⟨false, 28958248809878829⟩), (true, ⟨false, 28889951053251756⟩), (true, ⟨false, 28855802174938219⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 15163013], [0, 0, 0, 14698526], [0, 0, 0, 14234039], [0, 0, 0, 13769552], [0, 0, 0, 13305065]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 109456503323171902⟩), (false, ⟨false, 92727969935616869⟩), (false, ⟨false, 84363703241839352⟩), (false, ⟨false, 80181569894950594⟩), (false, ⟨false, 79136036558228404⟩), (false, ⟨false, 78613269889867309⟩), (false, ⟨false, 78351886555686762⟩), (false, ⟨false, 78221194888596488⟩), (false, ⟨false, 78155849055051351⟩), (true, ⟨false, 66914133550220131⟩), (true, ⟨false, 33457066775110065⟩), (true, ⟨false, 25092800081332548⟩), (true, ⟨false, 24047266744610358⟩), (true, ⟨false, 23524500076249263⟩), (true, ⟨false, 23393808409158989⟩), (true, ⟨false, 23328462575613852⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 15212723], [0, 0, 0, 14980480], [0, 0, 0, 14748236], [0, 0, 0, 14515993], [0, 0, 0, 14283750]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109456503323171902⟩), (false, ⟨false, 92727969935616869⟩), (false, ⟨false, 84363703241839352⟩), (false, ⟨false, 80181569894950594⟩), (false, ⟨false, 79136036558228404⟩), (false, ⟨false, 78613269889867309⟩), (false, ⟨false, 78351886555686762⟩), (false, ⟨false, 78221194888596488⟩), (false, ⟨false, 78155849055051351⟩), (true, ⟨false, 66914133550220131⟩), (true, ⟨false, 33457066775110065⟩), (true, ⟨false, 25092800081332548⟩), (true, ⟨false, 24047266744610358⟩), (true, ⟨false, 23524500076249263⟩), (true, ⟨false, 23393808409158989⟩), (true, ⟨false, 23328462575613852⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 14283750], [0, 0, 0, 14051506], [0, 0, 0, 13819263], [0, 0, 0, 13587019], [0, 0, 0, 13354776]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward))

private theorem ok_bn_p36_237 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_237 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_238 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110215752328070530⟩), (false, ⟨false, 92697194065992301⟩), (false, ⟨false, 83937914934953186⟩), (false, ⟨false, 82843005043573296⟩), (false, ⟨false, 82569277570728323⟩), (false, ⟨false, 82432413834305837⟩), (false, ⟨false, 82363981966094594⟩), (false, ⟨false, 82329766031988972⟩), (true, ⟨false, 70074233048312915⟩), (true, ⟨false, 35037116524156457⟩), (true, ⟨false, 30657476958636899⟩), (true, ⟨false, 28467657175877120⟩), (true, ⟨false, 28433441241771498⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18063009], [0, 0, 0, 17431108], [0, 0, 0, 16799207], [0, 0, 0, 16167306], [0, 0, 0, 15535405]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109312039967517437⟩), (false, ⟨false, 92547390741048788⟩), (false, ⟨false, 84165066127814463⟩), (false, ⟨false, 79973903821197301⟩), (false, ⟨false, 77878322667888720⟩), (false, ⟨false, 77616375023725147⟩), (false, ⟨false, 77485401201643360⟩), (false, ⟨false, 77419914290602467⟩), (true, ⟨false, 67058596905874595⟩), (true, ⟨false, 33529298452937297⟩), (true, ⟨false, 25146973839702972⟩), (true, ⟨false, 23051392686394391⟩), (true, ⟨false, 22920418864312604⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18130537], [0, 0, 0, 17498636], [0, 0, 0, 16866735], [0, 0, 0, 16234834], [0, 0, 0, 15602933]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110353082590260985⟩), (false, ⟨false, 92868856893730370⟩), (false, ⟨false, 84126744045465062⟩), (false, ⟨false, 83580361992448480⟩), (false, ⟨false, 83307170965940189⟩), (false, ⟨false, 83170575452686043⟩), (false, ⟨false, 83102277696058970⟩), (false, ⟨false, 83068128817745434⟩), (true, ⟨false, 69936902786122459⟩), (true, ⟨false, 34968451393061229⟩), (true, ⟨false, 30597394968928575⟩), (true, ⟨false, 29504630862895411⟩), (true, ⟨false, 28958248809878829⟩), (true, ⟨false, 28889951053251756⟩), (true, ⟨false, 28855802174938219⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17895990], [0, 0, 0, 17271231], [0, 0, 0, 16646473], [0, 0, 0, 16021714], [0, 0, 0, 15396956]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109456503323171902⟩), (false, ⟨false, 92727969935616869⟩), (false, ⟨false, 84363703241839352⟩), (false, ⟨false, 80181569894950594⟩), (false, ⟨false, 79136036558228404⟩), (false, ⟨false, 78613269889867309⟩), (false, ⟨false, 78351886555686762⟩), (false, ⟨false, 78221194888596488⟩), (false, ⟨false, 78155849055051351⟩), (true, ⟨false, 66914133550220131⟩), (true, ⟨false, 33457066775110065⟩), (true, ⟨false, 25092800081332548⟩), (true, ⟨false, 24047266744610358⟩), (true, ⟨false, 23524500076249263⟩), (true, ⟨false, 23393808409158989⟩), (true, ⟨false, 23328462575613852⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17962853], [0, 0, 0, 17338095], [0, 0, 0, 16713336], [0, 0, 0, 16088578], [0, 0, 0, 15463819]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward))

private theorem ok_bn_p36_238 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_238 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_239 : SlimCountTreeJ := .split 3 t_bn_p36_237 t_bn_p36_238

private theorem ok_bn_p36_239 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_239 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_237 ok_bn_p36_238

private def t_bn_p36_240 : SlimCountTreeJ := .split 1 t_bn_p36_236 t_bn_p36_239

private theorem ok_bn_p36_240 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_240 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_236 ok_bn_p36_239

private def t_bn_p36_241 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_241 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_241 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_242 : SlimCountTreeJ := .split 2 t_bn_p36_240 t_bn_p36_241

private theorem ok_bn_p36_242 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_242 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_240 ok_bn_p36_241

private def t_bn_p36_243 : SlimCountTreeJ := .split 0 t_bn_p36_235 t_bn_p36_242

private theorem ok_bn_p36_243 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_243 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_235 ok_bn_p36_242

private def t_bn_p36_244 : SlimCountTreeJ := .split 3 t_bn_p36_228 t_bn_p36_243

private theorem ok_bn_p36_244 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_244 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_228 ok_bn_p36_243

private def t_bn_p36_245 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p36_245 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_245 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_246 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 108402552223795830⟩), (false, ⟨false, 76378184150493434⟩), (false, ⟨false, 72375138141330634⟩), (false, ⟨false, 72124947765757959⟩), (false, ⟨false, 72093673968811374⟩), (true, ⟨false, 64048736146604792⟩), (true, ⟨false, 32024368073302396⟩), (true, ⟨false, 24018276054976797⟩), (true, ⟨false, 20015230045813997⟩), (true, ⟨false, 18013707041232597⟩), (true, ⟨false, 17513326290087247⟩), (true, ⟨false, 17482052493140662⟩)], [(false, ⟨false, 72080129116325231⟩), (false, ⟨false, 72073356690082159⟩)], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 108554100428550499⟩), (false, ⟨false, 76605506457625437⟩), (false, ⟨false, 74608719334442620⟩), (false, ⟨false, 73610325772851212⟩), (false, ⟨false, 73111128992055508⟩), (false, ⟨false, 72861530601657656⟩), (false, ⟨false, 72830330802857924⟩), (true, ⟨false, 63897187941850123⟩), (true, ⟨false, 31948593970925061⟩), (true, ⟨false, 23961445478193795⟩), (true, ⟨false, 19967871231828162⟩), (true, ⟨false, 17971084108645346⟩), (true, ⟨false, 17908684511045883⟩), (true, ⟨false, 17877484712246151⟩)], [(false, ⟨false, 72816574250945737⟩)], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward))

private theorem ok_bn_p36_246 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 16⟩, uShiftU := ⟨1, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_246 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_247 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 108402552223795830⟩), (false, ⟨false, 76378184150493434⟩), (false, ⟨false, 72375138141330634⟩), (false, ⟨false, 72124947765757959⟩), (false, ⟨false, 72093673968811374⟩), (true, ⟨false, 64048736146604792⟩), (true, ⟨false, 32024368073302396⟩), (true, ⟨false, 24018276054976797⟩), (true, ⟨false, 20015230045813997⟩), (true, ⟨false, 18013707041232597⟩), (true, ⟨false, 17513326290087247⟩), (true, ⟨false, 17482052493140662⟩)], [(false, ⟨false, 72080129116325231⟩), (false, ⟨false, 72073356690082159⟩)], .fast⟩, [], [4], 3, true⟩))) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 108554100428550499⟩), (false, ⟨false, 76605506457625437⟩), (false, ⟨false, 74608719334442620⟩), (false, ⟨false, 73610325772851212⟩), (false, ⟨false, 73111128992055508⟩), (false, ⟨false, 72861530601657656⟩), (false, ⟨false, 72830330802857924⟩), (true, ⟨false, 63897187941850123⟩), (true, ⟨false, 31948593970925061⟩), (true, ⟨false, 23961445478193795⟩), (true, ⟨false, 19967871231828162⟩), (true, ⟨false, 17971084108645346⟩), (true, ⟨false, 17908684511045883⟩), (true, ⟨false, 17877484712246151⟩)], [(false, ⟨false, 72816574250945737⟩)], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 107645935791005367⟩), (false, ⟨false, 77202933752803445⟩), (false, ⟨false, 69592183243252964⟩), (false, ⟨false, 67689495615865344⟩), (false, ⟨false, 67213823709018439⟩), (false, ⟨false, 66975987755594986⟩), (false, ⟨false, 66857069778883260⟩), (true, ⟨false, 60886004076403843⟩), (true, ⟨false, 30443002038201921⟩), (true, ⟨false, 15221501019100960⟩), (true, ⟨false, 13318813391713340⟩), (true, ⟨false, 12843141484866435⟩), (true, ⟨false, 12605305531442982⟩), (true, ⟨false, 12486387554731256⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) .leafJointInward))

private theorem ok_bn_p36_247 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_247 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_248 : SlimCountTreeJ := .split 3 t_bn_p36_246 t_bn_p36_247

private theorem ok_bn_p36_248 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_248 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 16⟩, uShiftU := ⟨1, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_246 ok_bn_p36_247

private def t_bn_p36_249 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_249 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨664873, 3200000⟩, lamU := ⟨725316, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_249 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_250 : SlimCountTreeJ := .split 1 t_bn_p36_248 t_bn_p36_249

private theorem ok_bn_p36_250 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_250 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨664873, 3200000⟩, lamU := ⟨725316, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_248 ok_bn_p36_249

private def t_bn_p36_251 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_251 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_251 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_252 : SlimCountTreeJ := .split 2 t_bn_p36_250 t_bn_p36_251

private theorem ok_bn_p36_252 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_252 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_250 ok_bn_p36_251

private def t_bn_p36_253 : SlimCountTreeJ := .split 0 t_bn_p36_245 t_bn_p36_252

private theorem ok_bn_p36_253 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_253 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_245 ok_bn_p36_252

private def t_bn_p36_254 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p36_254 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_254 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_255 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 108402552223795830⟩), (false, ⟨false, 76378184150493434⟩), (false, ⟨false, 72375138141330634⟩), (false, ⟨false, 72124947765757959⟩), (false, ⟨false, 72093673968811374⟩), (true, ⟨false, 64048736146604792⟩), (true, ⟨false, 32024368073302396⟩), (true, ⟨false, 24018276054976797⟩), (true, ⟨false, 20015230045813997⟩), (true, ⟨false, 18013707041232597⟩), (true, ⟨false, 17513326290087247⟩), (true, ⟨false, 17482052493140662⟩)], [(false, ⟨false, 72080129116325231⟩), (false, ⟨false, 72073356690082159⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 20724983], [0, 0, 0, 20093082], [0, 0, 0, 19461181], [0, 0, 0, 18829280], [0, 0, 0, 18197379]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 108554100428550499⟩), (false, ⟨false, 76605506457625437⟩), (false, ⟨false, 74608719334442620⟩), (false, ⟨false, 73610325772851212⟩), (false, ⟨false, 73111128992055508⟩), (false, ⟨false, 72861530601657656⟩), (false, ⟨false, 72830330802857924⟩), (true, ⟨false, 63897187941850123⟩), (true, ⟨false, 31948593970925061⟩), (true, ⟨false, 23961445478193795⟩), (true, ⟨false, 19967871231828162⟩), (true, ⟨false, 17971084108645346⟩), (true, ⟨false, 17908684511045883⟩), (true, ⟨false, 17877484712246151⟩)], [(false, ⟨false, 72816574250945737⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 20528059], [0, 0, 0, 19903301], [0, 0, 0, 19278542], [0, 0, 0, 18653784], [0, 0, 0, 18029025]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 107645935791005367⟩), (false, ⟨false, 77202933752803445⟩), (false, ⟨false, 69592183243252964⟩), (false, ⟨false, 67689495615865344⟩), (false, ⟨false, 67213823709018439⟩), (false, ⟨false, 66975987755594986⟩), (false, ⟨false, 66857069778883260⟩), (true, ⟨false, 60886004076403843⟩), (true, ⟨false, 30443002038201921⟩), (true, ⟨false, 15221501019100960⟩), (true, ⟨false, 13318813391713340⟩), (true, ⟨false, 12843141484866435⟩), (true, ⟨false, 12605305531442982⟩), (true, ⟨false, 12486387554731256⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 108402552223795830⟩), (false, ⟨false, 76378184150493434⟩), (false, ⟨false, 72375138141330634⟩), (false, ⟨false, 72124947765757959⟩), (false, ⟨false, 72093673968811374⟩), (true, ⟨false, 64048736146604792⟩), (true, ⟨false, 32024368073302396⟩), (true, ⟨false, 24018276054976797⟩), (true, ⟨false, 20015230045813997⟩), (true, ⟨false, 18013707041232597⟩), (true, ⟨false, 17513326290087247⟩), (true, ⟨false, 17482052493140662⟩)], [(false, ⟨false, 72080129116325231⟩), (false, ⟨false, 72073356690082159⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 18197379], [0, 0, 0, 17565479], [0, 0, 0, 16933578], [0, 0, 0, 16301677], [0, 0, 0, 15669776]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 108554100428550499⟩), (false, ⟨false, 76605506457625437⟩), (false, ⟨false, 74608719334442620⟩), (false, ⟨false, 73610325772851212⟩), (false, ⟨false, 73111128992055508⟩), (false, ⟨false, 72861530601657656⟩), (false, ⟨false, 72830330802857924⟩), (true, ⟨false, 63897187941850123⟩), (true, ⟨false, 31948593970925061⟩), (true, ⟨false, 23961445478193795⟩), (true, ⟨false, 19967871231828162⟩), (true, ⟨false, 17971084108645346⟩), (true, ⟨false, 17908684511045883⟩), (true, ⟨false, 17877484712246151⟩)], [(false, ⟨false, 72816574250945737⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 18029025], [0, 0, 0, 17404266], [0, 0, 0, 16779508], [0, 0, 0, 16154749], [0, 0, 0, 15529991]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 107645935791005367⟩), (false, ⟨false, 77202933752803445⟩), (false, ⟨false, 69592183243252964⟩), (false, ⟨false, 67689495615865344⟩), (false, ⟨false, 67213823709018439⟩), (false, ⟨false, 66975987755594986⟩), (false, ⟨false, 66857069778883260⟩), (true, ⟨false, 60886004076403843⟩), (true, ⟨false, 30443002038201921⟩), (true, ⟨false, 15221501019100960⟩), (true, ⟨false, 13318813391713340⟩), (true, ⟨false, 12843141484866435⟩), (true, ⟨false, 12605305531442982⟩), (true, ⟨false, 12486387554731256⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_255 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_255 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_256 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_256 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨664873, 3200000⟩, lamU := ⟨725316, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_256 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_257 : SlimCountTreeJ := .split 1 t_bn_p36_255 t_bn_p36_256

private theorem ok_bn_p36_257 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_257 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨664873, 3200000⟩, lamU := ⟨725316, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_255 ok_bn_p36_256

private def t_bn_p36_258 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_258 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_258 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_259 : SlimCountTreeJ := .split 2 t_bn_p36_257 t_bn_p36_258

private theorem ok_bn_p36_259 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_259 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_257 ok_bn_p36_258

private def t_bn_p36_260 : SlimCountTreeJ := .split 0 t_bn_p36_254 t_bn_p36_259

private theorem ok_bn_p36_260 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_260 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_254 ok_bn_p36_259

private def t_bn_p36_261 : SlimCountTreeJ := .split 3 t_bn_p36_253 t_bn_p36_260

private theorem ok_bn_p36_261 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_261 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_253 ok_bn_p36_260

private def t_bn_p36_262 : SlimCountTreeJ := .split 1 t_bn_p36_244 t_bn_p36_261

private theorem ok_bn_p36_262 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_262 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_244 ok_bn_p36_261

private def t_bn_p36_263 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 111766070662856250⟩), (false, ⟨false, 92675417732978745⟩), (false, ⟨false, 90289086116744057⟩), (false, ⟨false, 89692503212685385⟩), (false, ⟨false, 89617930349678051⟩), (true, ⟨false, 76362611719510017⟩), (true, ⟨false, 57271958789632512⟩), (true, ⟨false, 47726632324693760⟩), (true, ⟨false, 42953969092224384⟩), (true, ⟨false, 40567637475989696⟩), (true, ⟨false, 39374471667872352⟩), (true, ⟨false, 38777888763813680⟩), (true, ⟨false, 38628743037799012⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110859992217598836⟩), (false, ⟨false, 92522656802154831⟩), (false, ⟨false, 87938322948293829⟩), (false, ⟨false, 85646156021363328⟩), (false, ⟨false, 85359635155497015⟩), (false, ⟨false, 85323820047263726⟩), (true, ⟨false, 73349341661776019⟩), (true, ⟨false, 36674670830888009⟩), (true, ⟨false, 34382503903957508⟩), (true, ⟨false, 33236420440492257⟩), (true, ⟨false, 33093160007559100⟩), (true, ⟨false, 33021529791092522⟩), (true, ⟨false, 32985714682859233⟩)], [(false, ⟨false, 85300473773097983⟩)], (.coupledZero 12)⟩, [], [4], 4, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 111884797864269052⟩), (false, ⟨false, 92823826734744748⟩), (false, ⟨false, 91632516039149479⟩), (false, ⟨false, 91036860691351844⟩), (false, ⟨false, 90739033017453027⟩), (false, ⟨false, 90590119180503618⟩), (false, ⟨false, 90515662262028914⟩), (false, ⟨false, 90478433802791562⟩), (true, ⟨false, 76243884518097216⟩), (true, ⟨false, 57182913388572912⟩), (true, ⟨false, 47652427823810760⟩), (true, ⟨false, 42887185041429684⟩), (true, ⟨false, 40504563650239146⟩), (true, ⟨false, 39313252954643877⟩), (true, ⟨false, 39164339117694468⟩)], [(false, ⟨false, 90451657669756103⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110985712753927784⟩), (false, ⟨false, 92679807472566016⟩), (false, ⟨false, 88103331152225574⟩), (false, ⟨false, 86959212072140463⟩), (false, ⟨false, 86387152532097908⟩), (false, ⟨false, 86244137647087269⟩), (false, ⟨false, 86172630204581949⟩), (false, ⟨false, 86136876483329289⟩), (true, ⟨false, 73223621125447071⟩), (true, ⟨false, 36611810562723535⟩), (true, ⟨false, 34323572402553314⟩), (true, ⟨false, 33751512862510758⟩), (true, ⟨false, 33608497977500119⟩), (true, ⟨false, 33536990534994799⟩)], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 111766070662856250⟩), (false, ⟨false, 92675417732978745⟩), (false, ⟨false, 90289086116744057⟩), (false, ⟨false, 89692503212685385⟩), (false, ⟨false, 89617930349678051⟩), (true, ⟨false, 76362611719510017⟩), (true, ⟨false, 57271958789632512⟩), (true, ⟨false, 47726632324693760⟩), (true, ⟨false, 42953969092224384⟩), (true, ⟨false, 40567637475989696⟩), (true, ⟨false, 39374471667872352⟩), (true, ⟨false, 38777888763813680⟩), (true, ⟨false, 38628743037799012⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110859992217598836⟩), (false, ⟨false, 92522656802154831⟩), (false, ⟨false, 87938322948293829⟩), (false, ⟨false, 85646156021363328⟩), (false, ⟨false, 85359635155497015⟩), (false, ⟨false, 85323820047263726⟩), (true, ⟨false, 73349341661776019⟩), (true, ⟨false, 36674670830888009⟩), (true, ⟨false, 34382503903957508⟩), (true, ⟨false, 33236420440492257⟩), (true, ⟨false, 33093160007559100⟩), (true, ⟨false, 33021529791092522⟩), (true, ⟨false, 32985714682859233⟩)], [(false, ⟨false, 85300473773097983⟩)], (.coupledZero 12)⟩, [], [4], 4, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 111884797864269052⟩), (false, ⟨false, 92823826734744748⟩), (false, ⟨false, 91632516039149479⟩), (false, ⟨false, 91036860691351844⟩), (false, ⟨false, 90739033017453027⟩), (false, ⟨false, 90590119180503618⟩), (false, ⟨false, 90515662262028914⟩), (false, ⟨false, 90478433802791562⟩), (true, ⟨false, 76243884518097216⟩), (true, ⟨false, 57182913388572912⟩), (true, ⟨false, 47652427823810760⟩), (true, ⟨false, 42887185041429684⟩), (true, ⟨false, 40504563650239146⟩), (true, ⟨false, 39313252954643877⟩), (true, ⟨false, 39164339117694468⟩)], [(false, ⟨false, 90451657669756103⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110985712753927784⟩), (false, ⟨false, 92679807472566016⟩), (false, ⟨false, 88103331152225574⟩), (false, ⟨false, 86959212072140463⟩), (false, ⟨false, 86387152532097908⟩), (false, ⟨false, 86244137647087269⟩), (false, ⟨false, 86172630204581949⟩), (false, ⟨false, 86136876483329289⟩), (true, ⟨false, 73223621125447071⟩), (true, ⟨false, 36611810562723535⟩), (true, ⟨false, 34323572402553314⟩), (true, ⟨false, 33751512862510758⟩), (true, ⟨false, 33608497977500119⟩), (true, ⟨false, 33536990534994799⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17969450], [0, 0, 0, 17089375], [0, 0, 0, 16209300], [0, 0, 0, 15329225], [0, 0, 0, 14449150]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_263 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_263 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_264 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 109948107821980521⟩), (false, ⟨false, 92362638433379790⟩), (false, ⟨false, 83569903739079424⟩), (false, ⟨false, 81371720065504332⟩), (false, ⟨false, 80822174147110559⟩), (false, ⟨false, 80753480907311337⟩), (false, ⟨false, 80719134287411726⟩), (true, ⟨false, 70341877554402923⟩), (true, ⟨false, 35170938777201461⟩), (true, ⟨false, 30774571430051278⟩), (true, ⟨false, 28576387756476186⟩), (true, ⟨false, 27477295919688640⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21766823], [0, 0, 0, 20877156], [0, 0, 0, 19987490], [0, 0, 0, 19097824], [0, 0, 0, 18208158]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110080774877943692⟩), (false, ⟨false, 92528472253333753⟩), (false, ⟨false, 83752320941028784⟩), (false, ⟨false, 81558283112952541⟩), (true, ⟨false, 70209210498439753⟩), (true, ⟨false, 35104605249219876⟩), (true, ⟨false, 30716529593067391⟩), (true, ⟨false, 28522491764991149⟩), (true, ⟨false, 27973982307972088⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21584487], [0, 0, 0, 20704412], [0, 0, 0, 19824338], [0, 0, 0, 18944263], [0, 0, 0, 18064188]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 109170046890702464⟩), (false, ⟨false, 92369899395030071⟩), (false, ⟨false, 83969825647193875⟩), (false, ⟨false, 79769788773275777⟩), (false, ⟨false, 77669770336316728⟩), (false, ⟨false, 77144765727076965⟩), (false, ⟨false, 76882263422457084⟩), (false, ⟨false, 76751012270147143⟩), (false, ⟨false, 76685386693992173⟩), (false, ⟨false, 76652573905914688⟩), (true, ⟨false, 67200589982689569⟩), (true, ⟨false, 33600294991344784⟩), (true, ⟨false, 25200221243508588⟩), (true, ⟨false, 23100202806549539⟩), (true, ⟨false, 22575198197309776⟩), (true, ⟨false, 22509572621154805⟩), (true, ⟨false, 22476759833077320⟩)], [(false, ⟨false, 76644106348053872⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 15739045], [0, 0, 0, 15419567], [0, 0, 0, 15100089], [0, 0, 0, 14780611], [0, 0, 0, 14461133]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109170046890702464⟩), (false, ⟨false, 92369899395030071⟩), (false, ⟨false, 83969825647193875⟩), (false, ⟨false, 79769788773275777⟩), (false, ⟨false, 77669770336316728⟩), (false, ⟨false, 77144765727076965⟩), (false, ⟨false, 76882263422457084⟩), (false, ⟨false, 76751012270147143⟩), (false, ⟨false, 76685386693992173⟩), (false, ⟨false, 76652573905914688⟩), (true, ⟨false, 67200589982689569⟩), (true, ⟨false, 33600294991344784⟩), (true, ⟨false, 25200221243508588⟩), (true, ⟨false, 23100202806549539⟩), (true, ⟨false, 22575198197309776⟩), (true, ⟨false, 22509572621154805⟩), (true, ⟨false, 22476759833077320⟩)], [(false, ⟨false, 76644106348053872⟩)], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 5, true⟩)))) .leafJointInward))

private theorem ok_bn_p36_264 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_264 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_265 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 109948107821980521⟩), (false, ⟨false, 92362638433379790⟩), (false, ⟨false, 83569903739079424⟩), (false, ⟨false, 81371720065504332⟩), (false, ⟨false, 80822174147110559⟩), (false, ⟨false, 80753480907311337⟩), (false, ⟨false, 80719134287411726⟩), (true, ⟨false, 70341877554402923⟩), (true, ⟨false, 35170938777201461⟩), (true, ⟨false, 30774571430051278⟩), (true, ⟨false, 28576387756476186⟩), (true, ⟨false, 27477295919688640⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13219578], [0, 0, 0, 12573658], [0, 0, 0, 11927738], [0, 0, 0, 11281818], [0, 0, 0, 10635898]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110080774877943692⟩), (false, ⟨false, 92528472253333753⟩), (false, ⟨false, 83752320941028784⟩), (false, ⟨false, 81558283112952541⟩), (true, ⟨false, 70209210498439753⟩), (true, ⟨false, 35104605249219876⟩), (true, ⟨false, 30716529593067391⟩), (true, ⟨false, 28522491764991149⟩), (true, ⟨false, 27973982307972088⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13115052], [0, 0, 0, 12476096], [0, 0, 0, 11837139], [0, 0, 0, 11198183], [0, 0, 0, 10559226]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [3], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109170046890702464⟩), (false, ⟨false, 92369899395030071⟩), (false, ⟨false, 83969825647193875⟩), (false, ⟨false, 79769788773275777⟩), (false, ⟨false, 77669770336316728⟩), (false, ⟨false, 77144765727076965⟩), (false, ⟨false, 76882263422457084⟩), (false, ⟨false, 76751012270147143⟩), (false, ⟨false, 76685386693992173⟩), (false, ⟨false, 76652573905914688⟩), (true, ⟨false, 67200589982689569⟩), (true, ⟨false, 33600294991344784⟩), (true, ⟨false, 25200221243508588⟩), (true, ⟨false, 23100202806549539⟩), (true, ⟨false, 22575198197309776⟩), (true, ⟨false, 22509572621154805⟩), (true, ⟨false, 22476759833077320⟩)], [(false, ⟨false, 76644106348053872⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 13183220], [0, 0, 0, 12544263], [0, 0, 0, 11905307], [0, 0, 0, 11266351], [0, 0, 0, 10627394]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [3], 3, true⟩))) .leafJointInward))

private theorem ok_bn_p36_265 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_265 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_266 : SlimCountTreeJ := .split 3 t_bn_p36_264 t_bn_p36_265

private theorem ok_bn_p36_266 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_266 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_264 ok_bn_p36_265

private def t_bn_p36_267 : SlimCountTreeJ := .split 1 t_bn_p36_263 t_bn_p36_266

private theorem ok_bn_p36_267 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_267 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_263 ok_bn_p36_266

private def t_bn_p36_268 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_268 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_268 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_269 : SlimCountTreeJ := .split 2 t_bn_p36_267 t_bn_p36_268

private theorem ok_bn_p36_269 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_269 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_267 ok_bn_p36_268

private def t_bn_p36_270 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 112005600916997488⟩), (false, ⟨false, 92974830550655293⟩), (false, ⟨false, 91785407402758905⟩), (false, ⟨false, 91488051615784808⟩), (false, ⟨false, 91339373722297759⟩), (false, ⟨false, 91265034775554235⟩), (true, ⟨false, 76123081465368779⟩), (true, ⟨false, 57092311099026584⟩), (true, ⟨false, 47576925915855486⟩), (true, ⟨false, 42819233324269937⟩), (true, ⟨false, 40440387028477163⟩), (true, ⟨false, 39845675454528969⟩), (true, ⟨false, 39696997561041920⟩)], [(false, ⟨false, 91251513653648979⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 111113627045983572⟩), (false, ⟨false, 92839700337635751⟩), (false, ⟨false, 88271218660548795⟩), (false, ⟨false, 87129098241277056⟩), (false, ⟨false, 86986333188868088⟩), (false, ⟨false, 86914950662663604⟩), (true, ⟨false, 73095706833391283⟩), (true, ⟨false, 36547853416695641⟩), (true, ⟨false, 34263612578152163⟩), (true, ⟨false, 34120847525743195⟩), (true, ⟨false, 34049464999538711⟩), (true, ⟨false, 34013773736436469⟩)], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 112128518007643744⟩), (false, ⟨false, 93128476913963113⟩), (false, ⟨false, 92534725629785593⟩), (false, ⟨false, 92237849987696833⟩), (false, ⟨false, 92089412166652453⟩), (false, ⟨false, 92015193256130263⟩), (false, ⟨false, 91978083800869168⟩), (true, ⟨false, 76000164374722524⟩), (true, ⟨false, 57000123281041893⟩), (true, ⟨false, 47500102734201577⟩), (true, ⟨false, 42750092460781419⟩), (true, ⟨false, 40375087324071340⟩), (true, ⟨false, 40226649503026960⟩), (true, ⟨false, 40152430592504770⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 111243775409670943⟩), (false, ⟨false, 93002385792244965⟩), (false, ⟨false, 88442038387888470⟩), (false, ⟨false, 87871994962343908⟩), (false, ⟨false, 87729484105957767⟩), (false, ⟨false, 87658228677764697⟩), (true, ⟨false, 72965558469703912⟩), (true, ⟨false, 36482779234851956⟩), (true, ⟨false, 35342692383762832⟩), (true, ⟨false, 34772648958218270⟩), (true, ⟨false, 34487627245445989⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 112005600916997488⟩), (false, ⟨false, 92974830550655293⟩), (false, ⟨false, 91785407402758905⟩), (false, ⟨false, 91488051615784808⟩), (false, ⟨false, 91339373722297759⟩), (false, ⟨false, 91265034775554235⟩), (true, ⟨false, 76123081465368779⟩), (true, ⟨false, 57092311099026584⟩), (true, ⟨false, 47576925915855486⟩), (true, ⟨false, 42819233324269937⟩), (true, ⟨false, 40440387028477163⟩), (true, ⟨false, 39845675454528969⟩), (true, ⟨false, 39696997561041920⟩)], [(false, ⟨false, 91251513653648979⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 111113627045983572⟩), (false, ⟨false, 92839700337635751⟩), (false, ⟨false, 88271218660548795⟩), (false, ⟨false, 87129098241277056⟩), (false, ⟨false, 86986333188868088⟩), (false, ⟨false, 86914950662663604⟩), (true, ⟨false, 73095706833391283⟩), (true, ⟨false, 36547853416695641⟩), (true, ⟨false, 34263612578152163⟩), (true, ⟨false, 34120847525743195⟩), (true, ⟨false, 34049464999538711⟩), (true, ⟨false, 34013773736436469⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17822600], [0, 0, 0, 16952243], [0, 0, 0, 16081887], [0, 0, 0, 15211530], [0, 0, 0, 14341173]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 112128518007643744⟩), (false, ⟨false, 93128476913963113⟩), (false, ⟨false, 92534725629785593⟩), (false, ⟨false, 92237849987696833⟩), (false, ⟨false, 92089412166652453⟩), (false, ⟨false, 92015193256130263⟩), (false, ⟨false, 91978083800869168⟩), (true, ⟨false, 76000164374722524⟩), (true, ⟨false, 57000123281041893⟩), (true, ⟨false, 47500102734201577⟩), (true, ⟨false, 42750092460781419⟩), (true, ⟨false, 40375087324071340⟩), (true, ⟨false, 40226649503026960⟩), (true, ⟨false, 40152430592504770⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 111243775409670943⟩), (false, ⟨false, 93002385792244965⟩), (false, ⟨false, 88442038387888470⟩), (false, ⟨false, 87871994962343908⟩), (false, ⟨false, 87729484105957767⟩), (false, ⟨false, 87658228677764697⟩), (true, ⟨false, 72965558469703912⟩), (true, ⟨false, 36482779234851956⟩), (true, ⟨false, 35342692383762832⟩), (true, ⟨false, 34772648958218270⟩), (true, ⟨false, 34487627245445989⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17671735], [0, 0, 0, 16811216], [0, 0, 0, 15950696], [0, 0, 0, 15090177], [0, 0, 0, 14229658]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_270 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_270 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_271 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110215752328070530⟩), (false, ⟨false, 92697194065992301⟩), (false, ⟨false, 83937914934953186⟩), (false, ⟨false, 82843005043573296⟩), (false, ⟨false, 82569277570728323⟩), (false, ⟨false, 82432413834305837⟩), (false, ⟨false, 82363981966094594⟩), (false, ⟨false, 82329766031988972⟩), (true, ⟨false, 70074233048312915⟩), (true, ⟨false, 35037116524156457⟩), (true, ⟨false, 30657476958636899⟩), (true, ⟨false, 28467657175877120⟩), (true, ⟨false, 28433441241771498⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21397893], [0, 0, 0, 20527536], [0, 0, 0, 19657179], [0, 0, 0, 18786822], [0, 0, 0, 17916466]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 109312039967517437⟩), (false, ⟨false, 92547390741048788⟩), (false, ⟨false, 84165066127814463⟩), (false, ⟨false, 79973903821197301⟩), (false, ⟨false, 77878322667888720⟩), (false, ⟨false, 77616375023725147⟩), (false, ⟨false, 77485401201643360⟩), (false, ⟨false, 77419914290602467⟩), (true, ⟨false, 67058596905874595⟩), (true, ⟨false, 33529298452937297⟩), (true, ⟨false, 25146973839702972⟩), (true, ⟨false, 23051392686394391⟩), (true, ⟨false, 22920418864312604⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15602933], [0, 0, 0, 15286983], [0, 0, 0, 14971032], [0, 0, 0, 14655082], [0, 0, 0, 14339132]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109312039967517437⟩), (false, ⟨false, 92547390741048788⟩), (false, ⟨false, 84165066127814463⟩), (false, ⟨false, 79973903821197301⟩), (false, ⟨false, 77878322667888720⟩), (false, ⟨false, 77616375023725147⟩), (false, ⟨false, 77485401201643360⟩), (false, ⟨false, 77419914290602467⟩), (true, ⟨false, 67058596905874595⟩), (true, ⟨false, 33529298452937297⟩), (true, ⟨false, 25146973839702972⟩), (true, ⟨false, 23051392686394391⟩), (true, ⟨false, 22920418864312604⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19750190], [0, 0, 0, 19315011], [0, 0, 0, 18879833], [0, 0, 0, 18444654], [0, 0, 0, 18009476]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 5, true⟩)))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110353082590260985⟩), (false, ⟨false, 92868856893730370⟩), (false, ⟨false, 84126744045465062⟩), (false, ⟨false, 83580361992448480⟩), (false, ⟨false, 83307170965940189⟩), (false, ⟨false, 83170575452686043⟩), (false, ⟨false, 83102277696058970⟩), (false, ⟨false, 83068128817745434⟩), (true, ⟨false, 69936902786122459⟩), (true, ⟨false, 34968451393061229⟩), (true, ⟨false, 30597394968928575⟩), (true, ⟨false, 29504630862895411⟩), (true, ⟨false, 28958248809878829⟩), (true, ⟨false, 28889951053251756⟩), (true, ⟨false, 28855802174938219⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15396956], [0, 0, 0, 14772197], [0, 0, 0, 14147438], [0, 0, 0, 13522680], [0, 0, 0, 12897921]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 109456503323171902⟩), (false, ⟨false, 92727969935616869⟩), (false, ⟨false, 84363703241839352⟩), (false, ⟨false, 80181569894950594⟩), (false, ⟨false, 79136036558228404⟩), (false, ⟨false, 78613269889867309⟩), (false, ⟨false, 78351886555686762⟩), (false, ⟨false, 78221194888596488⟩), (false, ⟨false, 78155849055051351⟩), (true, ⟨false, 66914133550220131⟩), (true, ⟨false, 33457066775110065⟩), (true, ⟨false, 25092800081332548⟩), (true, ⟨false, 24047266744610358⟩), (true, ⟨false, 23524500076249263⟩), (true, ⟨false, 23393808409158989⟩), (true, ⟨false, 23328462575613852⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15463819], [0, 0, 0, 15151440], [0, 0, 0, 14839061], [0, 0, 0, 14526681], [0, 0, 0, 14214302]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109456503323171902⟩), (false, ⟨false, 92727969935616869⟩), (false, ⟨false, 84363703241839352⟩), (false, ⟨false, 80181569894950594⟩), (false, ⟨false, 79136036558228404⟩), (false, ⟨false, 78613269889867309⟩), (false, ⟨false, 78351886555686762⟩), (false, ⟨false, 78221194888596488⟩), (false, ⟨false, 78155849055051351⟩), (true, ⟨false, 66914133550220131⟩), (true, ⟨false, 33457066775110065⟩), (true, ⟨false, 25092800081332548⟩), (true, ⟨false, 24047266744610358⟩), (true, ⟨false, 23524500076249263⟩), (true, ⟨false, 23393808409158989⟩), (true, ⟨false, 23328462575613852⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14214302], [0, 0, 0, 13901923], [0, 0, 0, 13589543], [0, 0, 0, 13277164], [0, 0, 0, 12964785]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward))

private theorem ok_bn_p36_271 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_271 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_272 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 110215752328070530⟩), (false, ⟨false, 92697194065992301⟩), (false, ⟨false, 83937914934953186⟩), (false, ⟨false, 82843005043573296⟩), (false, ⟨false, 82569277570728323⟩), (false, ⟨false, 82432413834305837⟩), (false, ⟨false, 82363981966094594⟩), (false, ⟨false, 82329766031988972⟩), (true, ⟨false, 70074233048312915⟩), (true, ⟨false, 35037116524156457⟩), (true, ⟨false, 30657476958636899⟩), (true, ⟨false, 28467657175877120⟩), (true, ⟨false, 28433441241771498⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17916466], [0, 0, 0, 17481287], [0, 0, 0, 17046109], [0, 0, 0, 16610930], [0, 0, 0, 16175752]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110215752328070530⟩), (false, ⟨false, 92697194065992301⟩), (false, ⟨false, 83937914934953186⟩), (false, ⟨false, 82843005043573296⟩), (false, ⟨false, 82569277570728323⟩), (false, ⟨false, 82432413834305837⟩), (false, ⟨false, 82363981966094594⟩), (false, ⟨false, 82329766031988972⟩), (true, ⟨false, 70074233048312915⟩), (true, ⟨false, 35037116524156457⟩), (true, ⟨false, 30657476958636899⟩), (true, ⟨false, 28467657175877120⟩), (true, ⟨false, 28433441241771498⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 6, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 109312039967517437⟩), (false, ⟨false, 92547390741048788⟩), (false, ⟨false, 84165066127814463⟩), (false, ⟨false, 79973903821197301⟩), (false, ⟨false, 77878322667888720⟩), (false, ⟨false, 77616375023725147⟩), (false, ⟨false, 77485401201643360⟩), (false, ⟨false, 77419914290602467⟩), (true, ⟨false, 67058596905874595⟩), (true, ⟨false, 33529298452937297⟩), (true, ⟨false, 25146973839702972⟩), (true, ⟨false, 23051392686394391⟩), (true, ⟨false, 22920418864312604⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13075330], [0, 0, 0, 12443429], [0, 0, 0, 11811528], [0, 0, 0, 11179627], [0, 0, 0, 10547726]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [3], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 110353082590260985⟩), (false, ⟨false, 92868856893730370⟩), (false, ⟨false, 84126744045465062⟩), (false, ⟨false, 83580361992448480⟩), (false, ⟨false, 83307170965940189⟩), (false, ⟨false, 83170575452686043⟩), (false, ⟨false, 83102277696058970⟩), (false, ⟨false, 83068128817745434⟩), (true, ⟨false, 69936902786122459⟩), (true, ⟨false, 34968451393061229⟩), (true, ⟨false, 30597394968928575⟩), (true, ⟨false, 29504630862895411⟩), (true, ⟨false, 28958248809878829⟩), (true, ⟨false, 28889951053251756⟩), (true, ⟨false, 28855802174938219⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17765120], [0, 0, 0, 17334860], [0, 0, 0, 16904600], [0, 0, 0, 16474341], [0, 0, 0, 16044081]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110353082590260985⟩), (false, ⟨false, 92868856893730370⟩), (false, ⟨false, 84126744045465062⟩), (false, ⟨false, 83580361992448480⟩), (false, ⟨false, 83307170965940189⟩), (false, ⟨false, 83170575452686043⟩), (false, ⟨false, 83102277696058970⟩), (false, ⟨false, 83068128817745434⟩), (true, ⟨false, 69936902786122459⟩), (true, ⟨false, 34968451393061229⟩), (true, ⟨false, 30597394968928575⟩), (true, ⟨false, 29504630862895411⟩), (true, ⟨false, 28958248809878829⟩), (true, ⟨false, 28889951053251756⟩), (true, ⟨false, 28855802174938219⟩)], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 109456503323171902⟩), (false, ⟨false, 92727969935616869⟩), (false, ⟨false, 84363703241839352⟩), (false, ⟨false, 80181569894950594⟩), (false, ⟨false, 79136036558228404⟩), (false, ⟨false, 78613269889867309⟩), (false, ⟨false, 78351886555686762⟩), (false, ⟨false, 78221194888596488⟩), (false, ⟨false, 78155849055051351⟩), (true, ⟨false, 66914133550220131⟩), (true, ⟨false, 33457066775110065⟩), (true, ⟨false, 25092800081332548⟩), (true, ⟨false, 24047266744610358⟩), (true, ⟨false, 23524500076249263⟩), (true, ⟨false, 23393808409158989⟩), (true, ⟨false, 23328462575613852⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 12964785], [0, 0, 0, 12340026], [0, 0, 0, 11715268], [0, 0, 0, 11090509], [0, 0, 0, 10465751]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [3], 3, true⟩))) .leafJointInward))

private theorem ok_bn_p36_272 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_272 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_273 : SlimCountTreeJ := .split 3 t_bn_p36_271 t_bn_p36_272

private theorem ok_bn_p36_273 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_273 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_271 ok_bn_p36_272

private def t_bn_p36_274 : SlimCountTreeJ := .split 1 t_bn_p36_270 t_bn_p36_273

private theorem ok_bn_p36_274 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_274 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_270 ok_bn_p36_273

private def t_bn_p36_275 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_275 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_275 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_276 : SlimCountTreeJ := .split 2 t_bn_p36_274 t_bn_p36_275

private theorem ok_bn_p36_276 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_276 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_274 ok_bn_p36_275

private def t_bn_p36_277 : SlimCountTreeJ := .split 0 t_bn_p36_269 t_bn_p36_276

private theorem ok_bn_p36_277 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_277 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_269 ok_bn_p36_276

private def t_bn_p36_278 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 111716412040982106⟩), (false, ⟨false, 92613344455636065⟩), (false, ⟨false, 91419402731551937⟩), (false, ⟨false, 90822431869509873⟩), (false, ⟨false, 90673189153999357⟩), (false, ⟨false, 90598567796244099⟩), (true, ⟨false, 76412270341384161⟩), (true, ⟨false, 57309202756038120⟩), (true, ⟨false, 47757668963365100⟩), (true, ⟨false, 42981902067028590⟩), (true, ⟨false, 40594018618860335⟩), (true, ⟨false, 39997047756818271⟩), (true, ⟨false, 39698562325797239⟩), (true, ⟨false, 39661251646919610⟩)], [(false, ⟨false, 90585068180497847⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 14471939], [0, 0, 0, 13582272], [0, 0, 0, 12692606], [0, 0, 0, 11802940], [0, 0, 0, 10913274]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 111834737251644646⟩), (false, ⟨false, 92761250968964240⟩), (false, ⟨false, 91569158076296714⟩), (false, ⟨false, 91420146464713273⟩), (true, ⟨false, 76293945130721622⟩), (true, ⟨false, 57220458848041216⟩), (true, ⟨false, 47683715706701013⟩), (true, ⟨false, 42915344136030912⟩), (true, ⟨false, 40531158350695861⟩), (true, ⟨false, 40233135127528979⟩), (true, ⟨false, 40195882224633118⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14367822], [0, 0, 0, 13487747], [0, 0, 0, 12607672], [0, 0, 0, 11727597], [0, 0, 0, 10847522]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9490151], [0, 0, 0, 8600485], [0, 0, 0, 7710819], [0, 0, 0, 6821152], [0, 0, 0, 5931486]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [714131, 0, 0, 0], [1720446, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6963833], [0, 0, 0, 6317913], [0, 0, 0, 5671993], [0, 0, 0, 5026073], [0, 0, 0, 4380153]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [392255, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6860362], [0, 0, 0, 6221405], [0, 0, 0, 5582449], [0, 0, 0, 4943492], [0, 0, 0, 4304536]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [318908, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6933409], [0, 0, 0, 6294453], [0, 0, 0, 5655497], [0, 0, 0, 5016540], [0, 0, 0, 4377584]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [390617, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_278 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_278 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_279 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 109948107821980521⟩), (false, ⟨false, 92362638433379790⟩), (false, ⟨false, 83569903739079424⟩), (false, ⟨false, 81371720065504332⟩), (false, ⟨false, 80822174147110559⟩), (false, ⟨false, 80753480907311337⟩), (false, ⟨false, 80719134287411726⟩), (true, ⟨false, 70341877554402923⟩), (true, ⟨false, 35170938777201461⟩), (true, ⟨false, 30774571430051278⟩), (true, ⟨false, 28576387756476186⟩), (true, ⟨false, 27477295919688640⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14649493], [0, 0, 0, 13759827], [0, 0, 0, 12870161], [0, 0, 0, 11980494], [0, 0, 0, 11090828]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110080774877943692⟩), (false, ⟨false, 92528472253333753⟩), (false, ⟨false, 83752320941028784⟩), (false, ⟨false, 81558283112952541⟩), (true, ⟨false, 70209210498439753⟩), (true, ⟨false, 35104605249219876⟩), (true, ⟨false, 30716529593067391⟩), (true, ⟨false, 28522491764991149⟩), (true, ⟨false, 27973982307972088⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14543888], [0, 0, 0, 13663813], [0, 0, 0, 12783738], [0, 0, 0, 11903663], [0, 0, 0, 11023588]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109170046890702464⟩), (false, ⟨false, 92369899395030071⟩), (false, ⟨false, 83969825647193875⟩), (false, ⟨false, 79769788773275777⟩), (false, ⟨false, 77669770336316728⟩), (false, ⟨false, 77144765727076965⟩), (false, ⟨false, 76882263422457084⟩), (false, ⟨false, 76751012270147143⟩), (false, ⟨false, 76685386693992173⟩), (false, ⟨false, 76652573905914688⟩), (true, ⟨false, 67200589982689569⟩), (true, ⟨false, 33600294991344784⟩), (true, ⟨false, 25200221243508588⟩), (true, ⟨false, 23100202806549539⟩), (true, ⟨false, 22575198197309776⟩), (true, ⟨false, 22509572621154805⟩), (true, ⟨false, 22476759833077320⟩)], [(false, ⟨false, 76644106348053872⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 10627394], [0, 0, 0, 9988438], [0, 0, 0, 9349481], [0, 0, 0, 8710525], [0, 0, 0, 8071569]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 109893040105765837⟩), (false, ⟨false, 92293803788111435⟩), (false, ⟨false, 83494185629284234⟩), (false, ⟨false, 82394233359430833⟩), (false, ⟨false, 81844257224504133⟩), (false, ⟨false, 81775510207638295⟩), (false, ⟨false, 81741136699205376⟩), (true, ⟨false, 70396945270617608⟩), (true, ⟨false, 35198472635308804⟩), (true, ⟨false, 30798663555895203⟩), (true, ⟨false, 28598759016188403⟩), (true, ⟨false, 28530011999322565⟩), (true, ⟨false, 28495638490889646⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 8062751], [0, 0, 0, 7416831], [0, 0, 0, 6770912], [0, 0, 0, 6124992], [0, 0, 0, 5479072]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [33732, 0, 0, 0], [764342, 0, 0, 0], [1494952, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 110025261749882039⟩), (false, ⟨false, 92459080843256687⟩), (false, ⟨false, 83675990389944011⟩), (false, ⟨false, 82578104083279926⟩), (true, ⟨false, 70264723626501406⟩), (true, ⟨false, 35132361813250703⟩), (true, ⟨false, 30740816586594365⟩), (true, ⟨false, 29642930279930280⟩), (true, ⟨false, 29093987126598238⟩), (true, ⟨false, 29025369232431732⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 8013500], [0, 0, 0, 7374544], [0, 0, 0, 6735587], [0, 0, 0, 6096631], [0, 0, 0, 5457675]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [23350, 0, 0, 0], [753945, 0, 0, 0], [1484539, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_279 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_279 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_280 : SlimCountTreeJ := .split 1 t_bn_p36_278 t_bn_p36_279

private theorem ok_bn_p36_280 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_280 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_278 ok_bn_p36_279

private def t_bn_p36_281 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_281 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_281 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_282 : SlimCountTreeJ := .split 2 t_bn_p36_280 t_bn_p36_281

private theorem ok_bn_p36_282 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_282 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_280 ok_bn_p36_281

private def t_bn_p36_283 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 111955127173579506⟩), (false, ⟨false, 92911738371382815⟩), (false, ⟨false, 92316632471314168⟩), (false, ⟨false, 92242244233805587⟩), (true, ⟨false, 76173555208786762⟩), (true, ⟨false, 57130166406590071⟩), (true, ⟨false, 47608472005491726⟩), (true, ⟨false, 42847624804942553⟩), (true, ⟨false, 41657413004805260⟩), (true, ⟨false, 41062307104736613⟩), (true, ⟨false, 40764754154702290⟩), (true, ⟨false, 40727560035947999⟩)], [(false, ⟨false, 92214675546174233⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 14260079], [0, 0, 0, 13389723], [0, 0, 0, 12519366], [0, 0, 0, 11649009], [0, 0, 0, 10778652]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 112128518007643744⟩), (false, ⟨false, 93128476913963113⟩), (false, ⟨false, 92534725629785593⟩), (false, ⟨false, 92237849987696833⟩), (false, ⟨false, 92089412166652453⟩), (false, ⟨false, 92015193256130263⟩), (false, ⟨false, 91978083800869168⟩), (true, ⟨false, 76000164374722524⟩), (true, ⟨false, 57000123281041893⟩), (true, ⟨false, 47500102734201577⟩), (true, ⟨false, 42750092460781419⟩), (true, ⟨false, 40375087324071340⟩), (true, ⟨false, 40226649503026960⟩), (true, ⟨false, 40152430592504770⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14135838], [0, 0, 0, 13275318], [0, 0, 0, 12414799], [0, 0, 0, 11554280], [0, 0, 0, 10693760]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 111243775409670943⟩), (false, ⟨false, 93002385792244965⟩), (false, ⟨false, 88442038387888470⟩), (false, ⟨false, 87871994962343908⟩), (false, ⟨false, 87729484105957767⟩), (false, ⟨false, 87658228677764697⟩), (true, ⟨false, 72965558469703912⟩), (true, ⟨false, 36482779234851956⟩), (true, ⟨false, 35342692383762832⟩), (true, ⟨false, 34772648958218270⟩), (true, ⟨false, 34487627245445989⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14229658], [0, 0, 0, 13369138], [0, 0, 0, 12508619], [0, 0, 0, 11648100], [0, 0, 0, 10787580]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6828378], [0, 0, 0, 6196477], [0, 0, 0, 5564576], [0, 0, 0, 4932675], [0, 0, 0, 4300774]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [315693, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 111113627045983572⟩), (false, ⟨false, 92839700337635751⟩), (false, ⟨false, 88271218660548795⟩), (false, ⟨false, 87129098241277056⟩), (false, ⟨false, 86986333188868088⟩), (false, ⟨false, 86914950662663604⟩), (true, ⟨false, 73095706833391283⟩), (true, ⟨false, 36547853416695641⟩), (true, ⟨false, 34263612578152163⟩), (true, ⟨false, 34120847525743195⟩), (true, ⟨false, 34049464999538711⟩), (true, ⟨false, 34013773736436469⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 7884447], [0, 0, 0, 7252546], [0, 0, 0, 6620645], [0, 0, 0, 5988744], [0, 0, 0, 5356843]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [643049, 0, 0, 0], [1373411, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6794186], [0, 0, 0, 6169427], [0, 0, 0, 5544669], [0, 0, 0, 4919910], [0, 0, 0, 4295152]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [310794, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 111243775409670943⟩), (false, ⟨false, 93002385792244965⟩), (false, ⟨false, 88442038387888470⟩), (false, ⟨false, 87871994962343908⟩), (false, ⟨false, 87729484105957767⟩), (false, ⟨false, 87658228677764697⟩), (true, ⟨false, 72965558469703912⟩), (true, ⟨false, 36482779234851956⟩), (true, ⟨false, 35342692383762832⟩), (true, ⟨false, 34772648958218270⟩), (true, ⟨false, 34487627245445989⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 7832053], [0, 0, 0, 7207294], [0, 0, 0, 6582536], [0, 0, 0, 5957777], [0, 0, 0, 5333019]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [630303, 0, 0, 0], [1360219, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_283 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_283 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_284 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110215752328070530⟩), (false, ⟨false, 92697194065992301⟩), (false, ⟨false, 83937914934953186⟩), (false, ⟨false, 82843005043573296⟩), (false, ⟨false, 82569277570728323⟩), (false, ⟨false, 82432413834305837⟩), (false, ⟨false, 82363981966094594⟩), (false, ⟨false, 82329766031988972⟩), (true, ⟨false, 70074233048312915⟩), (true, ⟨false, 35037116524156457⟩), (true, ⟨false, 30657476958636899⟩), (true, ⟨false, 28467657175877120⟩), (true, ⟨false, 28433441241771498⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14435038], [0, 0, 0, 13564681], [0, 0, 0, 12694324], [0, 0, 0, 11823967], [0, 0, 0, 10953611]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109312039967517437⟩), (false, ⟨false, 92547390741048788⟩), (false, ⟨false, 84165066127814463⟩), (false, ⟨false, 79973903821197301⟩), (false, ⟨false, 77878322667888720⟩), (false, ⟨false, 77616375023725147⟩), (false, ⟨false, 77485401201643360⟩), (false, ⟨false, 77419914290602467⟩), (true, ⟨false, 67058596905874595⟩), (true, ⟨false, 33529298452937297⟩), (true, ⟨false, 25146973839702972⟩), (true, ⟨false, 23051392686394391⟩), (true, ⟨false, 22920418864312604⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 10547726], [0, 0, 0, 9915826], [0, 0, 0, 9283925], [0, 0, 0, 8652024], [0, 0, 0, 8020123]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110353082590260985⟩), (false, ⟨false, 92868856893730370⟩), (false, ⟨false, 84126744045465062⟩), (false, ⟨false, 83580361992448480⟩), (false, ⟨false, 83307170965940189⟩), (false, ⟨false, 83170575452686043⟩), (false, ⟨false, 83102277696058970⟩), (false, ⟨false, 83068128817745434⟩), (true, ⟨false, 69936902786122459⟩), (true, ⟨false, 34968451393061229⟩), (true, ⟨false, 30597394968928575⟩), (true, ⟨false, 29504630862895411⟩), (true, ⟨false, 28958248809878829⟩), (true, ⟨false, 28889951053251756⟩), (true, ⟨false, 28855802174938219⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14323042], [0, 0, 0, 13462523], [0, 0, 0, 12602004], [0, 0, 0, 11741484], [0, 0, 0, 10880965]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109456503323171902⟩), (false, ⟨false, 92727969935616869⟩), (false, ⟨false, 84363703241839352⟩), (false, ⟨false, 80181569894950594⟩), (false, ⟨false, 79136036558228404⟩), (false, ⟨false, 78613269889867309⟩), (false, ⟨false, 78351886555686762⟩), (false, ⟨false, 78221194888596488⟩), (false, ⟨false, 78155849055051351⟩), (true, ⟨false, 66914133550220131⟩), (true, ⟨false, 33457066775110065⟩), (true, ⟨false, 25092800081332548⟩), (true, ⟨false, 24047266744610358⟩), (true, ⟨false, 23524500076249263⟩), (true, ⟨false, 23393808409158989⟩), (true, ⟨false, 23328462575613852⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 10465751], [0, 0, 0, 9840992], [0, 0, 0, 9216233], [0, 0, 0, 8591475], [0, 0, 0, 7966716]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward))

private theorem ok_bn_p36_284 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_284 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_285 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 110215752328070530⟩), (false, ⟨false, 92697194065992301⟩), (false, ⟨false, 83937914934953186⟩), (false, ⟨false, 82843005043573296⟩), (false, ⟨false, 82569277570728323⟩), (false, ⟨false, 82432413834305837⟩), (false, ⟨false, 82363981966094594⟩), (false, ⟨false, 82329766031988972⟩), (true, ⟨false, 70074233048312915⟩), (true, ⟨false, 35037116524156457⟩), (true, ⟨false, 30657476958636899⟩), (true, ⟨false, 28467657175877120⟩), (true, ⟨false, 28433441241771498⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10953611], [0, 0, 0, 10518432], [0, 0, 0, 10083254], [0, 0, 0, 9648075], [0, 0, 0, 9212897]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [237926, 0, 0, 0], [740913, 0, 0, 0], [1243901, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5709121], [0, 0, 0, 5393171], [0, 0, 0, 5077220], [0, 0, 0, 4761270], [0, 0, 0, 4445320]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [93479, 0, 0, 0], [458660, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 109312039967517437⟩), (false, ⟨false, 92547390741048788⟩), (false, ⟨false, 84165066127814463⟩), (false, ⟨false, 79973903821197301⟩), (false, ⟨false, 77878322667888720⟩), (false, ⟨false, 77616375023725147⟩), (false, ⟨false, 77485401201643360⟩), (false, ⟨false, 77419914290602467⟩), (true, ⟨false, 67058596905874595⟩), (true, ⟨false, 33529298452937297⟩), (true, ⟨false, 25146973839702972⟩), (true, ⟨false, 23051392686394391⟩), (true, ⟨false, 22920418864312604⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 8020123], [0, 0, 0, 7388222], [0, 0, 0, 6756321], [0, 0, 0, 6124420], [0, 0, 0, 5492520]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [72138, 0, 0, 0], [802500, 0, 0, 0], [1532863, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 110353082590260985⟩), (false, ⟨false, 92868856893730370⟩), (false, ⟨false, 84126744045465062⟩), (false, ⟨false, 83580361992448480⟩), (false, ⟨false, 83307170965940189⟩), (false, ⟨false, 83170575452686043⟩), (false, ⟨false, 83102277696058970⟩), (false, ⟨false, 83068128817745434⟩), (true, ⟨false, 69936902786122459⟩), (true, ⟨false, 34968451393061229⟩), (true, ⟨false, 30597394968928575⟩), (true, ⟨false, 29504630862895411⟩), (true, ⟨false, 28958248809878829⟩), (true, ⟨false, 28889951053251756⟩), (true, ⟨false, 28855802174938219⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 7899853], [0, 0, 0, 7587473], [0, 0, 0, 7275094], [0, 0, 0, 6962715], [0, 0, 0, 6650335]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5687780], [0, 0, 0, 5375400], [0, 0, 0, 5063021], [0, 0, 0, 4750642], [0, 0, 0, 4438262]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [88482, 0, 0, 0], [453440, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 109456503323171902⟩), (false, ⟨false, 92727969935616869⟩), (false, ⟨false, 84363703241839352⟩), (false, ⟨false, 80181569894950594⟩), (false, ⟨false, 79136036558228404⟩), (false, ⟨false, 78613269889867309⟩), (false, ⟨false, 78351886555686762⟩), (false, ⟨false, 78221194888596488⟩), (false, ⟨false, 78155849055051351⟩), (true, ⟨false, 66914133550220131⟩), (true, ⟨false, 33457066775110065⟩), (true, ⟨false, 25092800081332548⟩), (true, ⟨false, 24047266744610358⟩), (true, ⟨false, 23524500076249263⟩), (true, ⟨false, 23393808409158989⟩), (true, ⟨false, 23328462575613852⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 7966716], [0, 0, 0, 7341958], [0, 0, 0, 6717199], [0, 0, 0, 6092440], [0, 0, 0, 5467682]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [59584, 0, 0, 0], [789499, 0, 0, 0], [1519415, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward))

private theorem ok_bn_p36_285 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_285 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_286 : SlimCountTreeJ := .split 3 t_bn_p36_284 t_bn_p36_285

private theorem ok_bn_p36_286 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_286 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_284 ok_bn_p36_285

private def t_bn_p36_287 : SlimCountTreeJ := .split 1 t_bn_p36_283 t_bn_p36_286

private theorem ok_bn_p36_287 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_287 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_283 ok_bn_p36_286

private def t_bn_p36_288 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_288 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_288 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_289 : SlimCountTreeJ := .split 2 t_bn_p36_287 t_bn_p36_288

private theorem ok_bn_p36_289 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_289 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_287 ok_bn_p36_288

private def t_bn_p36_290 : SlimCountTreeJ := .split 0 t_bn_p36_282 t_bn_p36_289

private theorem ok_bn_p36_290 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_290 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_282 ok_bn_p36_289

private def t_bn_p36_291 : SlimCountTreeJ := .split 3 t_bn_p36_277 t_bn_p36_290

private theorem ok_bn_p36_291 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_291 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_277 ok_bn_p36_290

private def t_bn_p36_292 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p36_292 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_292 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_293 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 108402552223795830⟩), (false, ⟨false, 76378184150493434⟩), (false, ⟨false, 72375138141330634⟩), (false, ⟨false, 72124947765757959⟩), (false, ⟨false, 72093673968811374⟩), (true, ⟨false, 64048736146604792⟩), (true, ⟨false, 32024368073302396⟩), (true, ⟨false, 24018276054976797⟩), (true, ⟨false, 20015230045813997⟩), (true, ⟨false, 18013707041232597⟩), (true, ⟨false, 17513326290087247⟩), (true, ⟨false, 17482052493140662⟩)], [(false, ⟨false, 72080129116325231⟩), (false, ⟨false, 72073356690082159⟩)], (.coupledZero 13)⟩, [], [3], 4, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 108554100428550499⟩), (false, ⟨false, 76605506457625437⟩), (false, ⟨false, 74608719334442620⟩), (false, ⟨false, 73610325772851212⟩), (false, ⟨false, 73111128992055508⟩), (false, ⟨false, 72861530601657656⟩), (false, ⟨false, 72830330802857924⟩), (true, ⟨false, 63897187941850123⟩), (true, ⟨false, 31948593970925061⟩), (true, ⟨false, 23961445478193795⟩), (true, ⟨false, 19967871231828162⟩), (true, ⟨false, 17971084108645346⟩), (true, ⟨false, 17908684511045883⟩), (true, ⟨false, 17877484712246151⟩)], [(false, ⟨false, 72816574250945737⟩)], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 107645935791005367⟩), (false, ⟨false, 77202933752803445⟩), (false, ⟨false, 69592183243252964⟩), (false, ⟨false, 67689495615865344⟩), (false, ⟨false, 67213823709018439⟩), (false, ⟨false, 66975987755594986⟩), (false, ⟨false, 66857069778883260⟩), (true, ⟨false, 60886004076403843⟩), (true, ⟨false, 30443002038201921⟩), (true, ⟨false, 15221501019100960⟩), (true, ⟨false, 13318813391713340⟩), (true, ⟨false, 12843141484866435⟩), (true, ⟨false, 12605305531442982⟩), (true, ⟨false, 12486387554731256⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 5, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 108402552223795830⟩), (false, ⟨false, 76378184150493434⟩), (false, ⟨false, 72375138141330634⟩), (false, ⟨false, 72124947765757959⟩), (false, ⟨false, 72093673968811374⟩), (true, ⟨false, 64048736146604792⟩), (true, ⟨false, 32024368073302396⟩), (true, ⟨false, 24018276054976797⟩), (true, ⟨false, 20015230045813997⟩), (true, ⟨false, 18013707041232597⟩), (true, ⟨false, 17513326290087247⟩), (true, ⟨false, 17482052493140662⟩)], [(false, ⟨false, 72080129116325231⟩), (false, ⟨false, 72073356690082159⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 13142173], [0, 0, 0, 12510272], [0, 0, 0, 11878371], [0, 0, 0, 11246470], [0, 0, 0, 10614569]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 108554100428550499⟩), (false, ⟨false, 76605506457625437⟩), (false, ⟨false, 74608719334442620⟩), (false, ⟨false, 73610325772851212⟩), (false, ⟨false, 73111128992055508⟩), (false, ⟨false, 72861530601657656⟩), (false, ⟨false, 72830330802857924⟩), (true, ⟨false, 63897187941850123⟩), (true, ⟨false, 31948593970925061⟩), (true, ⟨false, 23961445478193795⟩), (true, ⟨false, 19967871231828162⟩), (true, ⟨false, 17971084108645346⟩), (true, ⟨false, 17908684511045883⟩), (true, ⟨false, 17877484712246151⟩)], [(false, ⟨false, 72816574250945737⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 13030956], [0, 0, 0, 12406198], [0, 0, 0, 11781439], [0, 0, 0, 11156681], [0, 0, 0, 10531922]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [3], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 107645935791005367⟩), (false, ⟨false, 77202933752803445⟩), (false, ⟨false, 69592183243252964⟩), (false, ⟨false, 67689495615865344⟩), (false, ⟨false, 67213823709018439⟩), (false, ⟨false, 66975987755594986⟩), (false, ⟨false, 66857069778883260⟩), (true, ⟨false, 60886004076403843⟩), (true, ⟨false, 30443002038201921⟩), (true, ⟨false, 15221501019100960⟩), (true, ⟨false, 13318813391713340⟩), (true, ⟨false, 12843141484866435⟩), (true, ⟨false, 12605305531442982⟩), (true, ⟨false, 12486387554731256⟩)], [], (.coupledZero 13)⟩, [], [3], 4, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_293 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_293 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_294 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_294 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨664873, 3200000⟩, lamU := ⟨725316, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_294 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_295 : SlimCountTreeJ := .split 1 t_bn_p36_293 t_bn_p36_294

private theorem ok_bn_p36_295 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_295 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨664873, 3200000⟩, lamU := ⟨725316, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_293 ok_bn_p36_294

private def t_bn_p36_296 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_296 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_296 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_297 : SlimCountTreeJ := .split 2 t_bn_p36_295 t_bn_p36_296

private theorem ok_bn_p36_297 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_297 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_295 ok_bn_p36_296

private def t_bn_p36_298 : SlimCountTreeJ := .split 0 t_bn_p36_292 t_bn_p36_297

private theorem ok_bn_p36_298 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_298 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_292 ok_bn_p36_297

private def t_bn_p36_299 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p36_299 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_299 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_300 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 108402552223795830⟩), (false, ⟨false, 76378184150493434⟩), (false, ⟨false, 72375138141330634⟩), (false, ⟨false, 72124947765757959⟩), (false, ⟨false, 72093673968811374⟩), (true, ⟨false, 64048736146604792⟩), (true, ⟨false, 32024368073302396⟩), (true, ⟨false, 24018276054976797⟩), (true, ⟨false, 20015230045813997⟩), (true, ⟨false, 18013707041232597⟩), (true, ⟨false, 17513326290087247⟩), (true, ⟨false, 17482052493140662⟩)], [(false, ⟨false, 72080129116325231⟩), (false, ⟨false, 72073356690082159⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 10614569], [0, 0, 0, 10298619], [0, 0, 0, 9982668], [0, 0, 0, 9666718], [0, 0, 0, 9350767]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 108402552223795830⟩), (false, ⟨false, 76378184150493434⟩), (false, ⟨false, 72375138141330634⟩), (false, ⟨false, 72124947765757959⟩), (false, ⟨false, 72093673968811374⟩), (true, ⟨false, 64048736146604792⟩), (true, ⟨false, 32024368073302396⟩), (true, ⟨false, 24018276054976797⟩), (true, ⟨false, 20015230045813997⟩), (true, ⟨false, 18013707041232597⟩), (true, ⟨false, 17513326290087247⟩), (true, ⟨false, 17482052493140662⟩)], [(false, ⟨false, 72080129116325231⟩), (false, ⟨false, 72073356690082159⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 9350767], [0, 0, 0, 9034817], [0, 0, 0, 8718867], [0, 0, 0, 8402916], [0, 0, 0, 8086966]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 108554100428550499⟩), (false, ⟨false, 76605506457625437⟩), (false, ⟨false, 74608719334442620⟩), (false, ⟨false, 73610325772851212⟩), (false, ⟨false, 73111128992055508⟩), (false, ⟨false, 72861530601657656⟩), (false, ⟨false, 72830330802857924⟩), (true, ⟨false, 63897187941850123⟩), (true, ⟨false, 31948593970925061⟩), (true, ⟨false, 23961445478193795⟩), (true, ⟨false, 19967871231828162⟩), (true, ⟨false, 17971084108645346⟩), (true, ⟨false, 17908684511045883⟩), (true, ⟨false, 17877484712246151⟩)], [(false, ⟨false, 72816574250945737⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 10531922], [0, 0, 0, 10219543], [0, 0, 0, 9907164], [0, 0, 0, 9594784], [0, 0, 0, 9282405]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 108554100428550499⟩), (false, ⟨false, 76605506457625437⟩), (false, ⟨false, 74608719334442620⟩), (false, ⟨false, 73610325772851212⟩), (false, ⟨false, 73111128992055508⟩), (false, ⟨false, 72861530601657656⟩), (false, ⟨false, 72830330802857924⟩), (true, ⟨false, 63897187941850123⟩), (true, ⟨false, 31948593970925061⟩), (true, ⟨false, 23961445478193795⟩), (true, ⟨false, 19967871231828162⟩), (true, ⟨false, 17971084108645346⟩), (true, ⟨false, 17908684511045883⟩), (true, ⟨false, 17877484712246151⟩)], [(false, ⟨false, 72816574250945737⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 9282405], [0, 0, 0, 8970026], [0, 0, 0, 8657646], [0, 0, 0, 8345267], [0, 0, 0, 8032888]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 107645935791005367⟩), (false, ⟨false, 77202933752803445⟩), (false, ⟨false, 69592183243252964⟩), (false, ⟨false, 67689495615865344⟩), (false, ⟨false, 67213823709018439⟩), (false, ⟨false, 66975987755594986⟩), (false, ⟨false, 66857069778883260⟩), (true, ⟨false, 60886004076403843⟩), (true, ⟨false, 30443002038201921⟩), (true, ⟨false, 15221501019100960⟩), (true, ⟨false, 13318813391713340⟩), (true, ⟨false, 12843141484866435⟩), (true, ⟨false, 12605305531442982⟩), (true, ⟨false, 12486387554731256⟩)], [], (.coupled 13 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [63937, 0, 0], [169292, 0, 0]⟩)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 107645935791005367⟩), (false, ⟨false, 77202933752803445⟩), (false, ⟨false, 69592183243252964⟩), (false, ⟨false, 67689495615865344⟩), (false, ⟨false, 67213823709018439⟩), (false, ⟨false, 66975987755594986⟩), (false, ⟨false, 66857069778883260⟩), (true, ⟨false, 60886004076403843⟩), (true, ⟨false, 30443002038201921⟩), (true, ⟨false, 15221501019100960⟩), (true, ⟨false, 13318813391713340⟩), (true, ⟨false, 12843141484866435⟩), (true, ⟨false, 12605305531442982⟩), (true, ⟨false, 12486387554731256⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 9348028], [0, 0, 0, 9035648], [0, 0, 0, 8723269], [0, 0, 0, 8410890], [0, 0, 0, 8098510]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward))

private theorem ok_bn_p36_300 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_300 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_301 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 108402552223795830⟩), (false, ⟨false, 76378184150493434⟩), (false, ⟨false, 72375138141330634⟩), (false, ⟨false, 72124947765757959⟩), (false, ⟨false, 72093673968811374⟩), (true, ⟨false, 64048736146604792⟩), (true, ⟨false, 32024368073302396⟩), (true, ⟨false, 24018276054976797⟩), (true, ⟨false, 20015230045813997⟩), (true, ⟨false, 18013707041232597⟩), (true, ⟨false, 17513326290087247⟩), (true, ⟨false, 17482052493140662⟩)], [(false, ⟨false, 72080129116325231⟩), (false, ⟨false, 72073356690082159⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 8086966], [0, 0, 0, 7455065], [0, 0, 0, 6823164], [0, 0, 0, 6191263], [0, 0, 0, 5559362]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [157710, 0, 0, 0], [888072, 0, 0, 0], [1618435, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 108554100428550499⟩), (false, ⟨false, 76605506457625437⟩), (false, ⟨false, 74608719334442620⟩), (false, ⟨false, 73610325772851212⟩), (false, ⟨false, 73111128992055508⟩), (false, ⟨false, 72861530601657656⟩), (false, ⟨false, 72830330802857924⟩), (true, ⟨false, 63897187941850123⟩), (true, ⟨false, 31948593970925061⟩), (true, ⟨false, 23961445478193795⟩), (true, ⟨false, 19967871231828162⟩), (true, ⟨false, 17971084108645346⟩), (true, ⟨false, 17908684511045883⟩), (true, ⟨false, 17877484712246151⟩)], [(false, ⟨false, 72816574250945737⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 8032888], [0, 0, 0, 7408129], [0, 0, 0, 6783371], [0, 0, 0, 6158612], [0, 0, 0, 5533853]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [144915, 0, 0, 0], [874831, 0, 0, 0], [1604747, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 107645935791005367⟩), (false, ⟨false, 77202933752803445⟩), (false, ⟨false, 69592183243252964⟩), (false, ⟨false, 67689495615865344⟩), (false, ⟨false, 67213823709018439⟩), (false, ⟨false, 66975987755594986⟩), (false, ⟨false, 66857069778883260⟩), (true, ⟨false, 60886004076403843⟩), (true, ⟨false, 30443002038201921⟩), (true, ⟨false, 15221501019100960⟩), (true, ⟨false, 13318813391713340⟩), (true, ⟨false, 12843141484866435⟩), (true, ⟨false, 12605305531442982⟩), (true, ⟨false, 12486387554731256⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 6020969], [0, 0, 0, 5556482], [0, 0, 0, 5091996], [0, 0, 0, 4627509], [0, 0, 0, 4163022]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [422284, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward))

private theorem ok_bn_p36_301 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_301 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_302 : SlimCountTreeJ := .split 3 t_bn_p36_300 t_bn_p36_301

private theorem ok_bn_p36_302 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_302 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_300 ok_bn_p36_301

private def t_bn_p36_303 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_303 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨664873, 3200000⟩, lamU := ⟨725316, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_303 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_304 : SlimCountTreeJ := .split 1 t_bn_p36_302 t_bn_p36_303

private theorem ok_bn_p36_304 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_304 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨664873, 3200000⟩, lamU := ⟨725316, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_302 ok_bn_p36_303

private def t_bn_p36_305 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_305 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_305 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_306 : SlimCountTreeJ := .split 2 t_bn_p36_304 t_bn_p36_305

private theorem ok_bn_p36_306 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_306 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_304 ok_bn_p36_305

private def t_bn_p36_307 : SlimCountTreeJ := .split 0 t_bn_p36_299 t_bn_p36_306

private theorem ok_bn_p36_307 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_307 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_299 ok_bn_p36_306

private def t_bn_p36_308 : SlimCountTreeJ := .split 3 t_bn_p36_298 t_bn_p36_307

private theorem ok_bn_p36_308 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_308 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_298 ok_bn_p36_307

private def t_bn_p36_309 : SlimCountTreeJ := .split 1 t_bn_p36_291 t_bn_p36_308

private theorem ok_bn_p36_309 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_309 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_291 ok_bn_p36_308

private def t_bn_p36_310 : SlimCountTreeJ := .split 3 t_bn_p36_262 t_bn_p36_309

private theorem ok_bn_p36_310 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_310 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_262 ok_bn_p36_309

private def t_bn_p36_311 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_311 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 800000⟩, lamU := ⟨241772, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_311 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_312 : SlimCountTreeJ := .split 1 t_bn_p36_310 t_bn_p36_311

private theorem ok_bn_p36_312 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_312 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 800000⟩, lamU := ⟨241772, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_310 ok_bn_p36_311

private def t_bn_p36_313 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3215671], [0, 0, 0, 3313231], [0, 0, 0, 3856414], [0, 0, 0, 4399598], [0, 0, 0, 4942782]⟩) (.active ⟨[0, 0, 0, 157666], [0, 0, 0, 60107], [483076, 0, 0, 0], [1026260, 0, 0, 0], [1569444, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 111834737251644646⟩), (false, ⟨false, 92761250968964240⟩), (false, ⟨false, 91569158076296714⟩), (false, ⟨false, 91420146464713273⟩), (true, ⟨false, 76293945130721622⟩), (true, ⟨false, 57220458848041216⟩), (true, ⟨false, 47683715706701013⟩), (true, ⟨false, 42915344136030912⟩), (true, ⟨false, 40531158350695861⟩), (true, ⟨false, 40233135127528979⟩), (true, ⟨false, 40195882224633118⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 3955052], [0, 0, 0, 4030580], [0, 0, 0, 4573753], [0, 0, 0, 5116925], [0, 0, 0, 5660098]⟩) (.active ⟨[128076, 0, 0, 0], [671248, 0, 0, 0], [1214421, 0, 0, 0], [1757593, 0, 0, 0], [2300766, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3750754], [0, 0, 0, 4162941], [0, 0, 0, 4575127], [0, 0, 0, 4987314], [0, 0, 0, 5399501]⟩) (.active ⟨[377416, 0, 0, 0], [789602, 0, 0, 0], [1201789, 0, 0, 0], [1613976, 0, 0, 0], [2026163, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3741893], [0, 0, 0, 4154071], [0, 0, 0, 4566249], [0, 0, 0, 4978427], [0, 0, 0, 5390605]⟩) (.active ⟨[382561, 0, 0, 0], [794739, 0, 0, 0], [1206917, 0, 0, 0], [1619095, 0, 0, 0], [2031273, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_313 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_313 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_314 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 109893040105765837⟩), (false, ⟨false, 92293803788111435⟩), (false, ⟨false, 83494185629284234⟩), (false, ⟨false, 82394233359430833⟩), (false, ⟨false, 81844257224504133⟩), (false, ⟨false, 81775510207638295⟩), (false, ⟨false, 81741136699205376⟩), (true, ⟨false, 70396945270617608⟩), (true, ⟨false, 35198472635308804⟩), (true, ⟨false, 30798663555895203⟩), (true, ⟨false, 28598759016188403⟩), (true, ⟨false, 28530011999322565⟩), (true, ⟨false, 28495638490889646⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4073505], [0, 0, 0, 4138642], [0, 0, 0, 4681826], [0, 0, 0, 5225010], [0, 0, 0, 5768194]⟩) (.active ⟨[254336, 0, 0, 0], [797520, 0, 0, 0], [1340703, 0, 0, 0], [1883887, 0, 0, 0], [2427071, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 110025261749882039⟩), (false, ⟨false, 92459080843256687⟩), (false, ⟨false, 83675990389944011⟩), (false, ⟨false, 82578104083279926⟩), (true, ⟨false, 70264723626501406⟩), (true, ⟨false, 35132361813250703⟩), (true, ⟨false, 30740816586594365⟩), (true, ⟨false, 29642930279930280⟩), (true, ⟨false, 29093987126598238⟩), (true, ⟨false, 29025369232431732⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 3079045], [0, 0, 0, 3126885], [0, 0, 0, 3539063], [0, 0, 0, 3951241], [0, 0, 0, 4363419]⟩) (.active ⟨[0, 0, 0, 248292], [0, 0, 0, 200452], [211725, 0, 0, 0], [623903, 0, 0, 0], [1036081, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 109893040105765837⟩), (false, ⟨false, 92293803788111435⟩), (false, ⟨false, 83494185629284234⟩), (false, ⟨false, 82394233359430833⟩), (false, ⟨false, 81844257224504133⟩), (false, ⟨false, 81775510207638295⟩), (false, ⟨false, 81741136699205376⟩), (true, ⟨false, 70396945270617608⟩), (true, ⟨false, 35198472635308804⟩), (true, ⟨false, 30798663555895203⟩), (true, ⟨false, 28598759016188403⟩), (true, ⟨false, 28530011999322565⟩), (true, ⟨false, 28495638490889646⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 4377105], [0, 0, 0, 4789292], [0, 0, 0, 5201478], [0, 0, 0, 5613665], [0, 0, 0, 6025852]⟩) (.active ⟨[1035982, 0, 0, 0], [1448169, 0, 0, 0], [1860356, 0, 0, 0], [2272542, 0, 0, 0], [2684729, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 110025261749882039⟩), (false, ⟨false, 92459080843256687⟩), (false, ⟨false, 83675990389944011⟩), (false, ⟨false, 82578104083279926⟩), (true, ⟨false, 70264723626501406⟩), (true, ⟨false, 35132361813250703⟩), (true, ⟨false, 30740816586594365⟩), (true, ⟨false, 29642930279930280⟩), (true, ⟨false, 29093987126598238⟩), (true, ⟨false, 29025369232431732⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 4363419], [0, 0, 0, 4775597], [0, 0, 0, 5187775], [0, 0, 0, 5599953], [0, 0, 0, 6012131]⟩) (.active ⟨[1036081, 0, 0, 0], [1448259, 0, 0, 0], [1860437, 0, 0, 0], [2272615, 0, 0, 0], [2684793, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_314 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_314 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_315 : SlimCountTreeJ := .split 1 t_bn_p36_313 t_bn_p36_314

private theorem ok_bn_p36_315 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_315 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_313 ok_bn_p36_314

private def t_bn_p36_316 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_316 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_316 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_317 : SlimCountTreeJ := .split 2 t_bn_p36_315 t_bn_p36_316

private theorem ok_bn_p36_317 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_317 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_315 ok_bn_p36_316

private def t_bn_p36_318 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 111955127173579506⟩), (false, ⟨false, 92911738371382815⟩), (false, ⟨false, 92316632471314168⟩), (false, ⟨false, 92242244233805587⟩), (true, ⟨false, 76173555208786762⟩), (true, ⟨false, 57130166406590071⟩), (true, ⟨false, 47608472005491726⟩), (true, ⟨false, 42847624804942553⟩), (true, ⟨false, 41657413004805260⟩), (true, ⟨false, 41062307104736613⟩), (true, ⟨false, 40764754154702290⟩), (true, ⟨false, 40727560035947999⟩)], [(false, ⟨false, 92214675546174233⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 3938860], [0, 0, 0, 4011546], [0, 0, 0, 4554546], [0, 0, 0, 5097546], [0, 0, 0, 5640546]⟩) (.active ⟨[122869, 0, 0, 0], [123387, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 112077619751167619⟩), (false, ⟨false, 93064854093367957⟩), (false, ⟨false, 92990585477517177⟩), (false, ⟨false, 92953451169591787⟩), (true, ⟨false, 76051062631198648⟩), (true, ⟨false, 57038296973398986⟩), (true, ⟨false, 47531914144499155⟩), (true, ⟨false, 42778722730049239⟩), (true, ⟨false, 41590424876436760⟩), (true, ⟨false, 41293350413033640⟩), (true, ⟨false, 41219081797182860⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 3921528], [0, 0, 0, 3991568], [0, 0, 0, 4534236], [0, 0, 0, 5076904], [0, 0, 0, 5619572]⟩) (.active ⟨[116534, 0, 0, 0], [124676, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3731776], [0, 0, 0, 4143823], [0, 0, 0, 4555870], [0, 0, 0, 4967917], [0, 0, 0, 5379965]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3720417], [0, 0, 0, 4132212], [0, 0, 0, 4544007], [0, 0, 0, 4955803], [0, 0, 0, 5367598]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_318 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_318 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_319 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3304945], [0, 0, 0, 3359536], [0, 0, 0, 3902536], [0, 0, 0, 4445536], [0, 0, 0, 4988536]⟩) (.active ⟨[0, 0, 0, 24778], [29812, 0, 0, 0], [572812, 0, 0, 0], [1115812, 0, 0, 0], [1658812, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109312039967517437⟩), (false, ⟨false, 92547390741048788⟩), (false, ⟨false, 84165066127814463⟩), (false, ⟨false, 79973903821197301⟩), (false, ⟨false, 77878322667888720⟩), (false, ⟨false, 77616375023725147⟩), (false, ⟨false, 77485401201643360⟩), (false, ⟨false, 77419914290602467⟩), (true, ⟨false, 67058596905874595⟩), (true, ⟨false, 33529298452937297⟩), (true, ⟨false, 25146973839702972⟩), (true, ⟨false, 23051392686394391⟩), (true, ⟨false, 22920418864312604⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4083503], [0, 0, 0, 4146404], [0, 0, 0, 4689404], [0, 0, 0, 5232404], [0, 0, 0, 5775404]⟩) (.active ⟨[289505, 0, 0, 0], [832505, 0, 0, 0], [1375505, 0, 0, 0], [1918505, 0, 0, 0], [2461505, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3299698], [0, 0, 0, 3345505], [0, 0, 0, 3888173], [0, 0, 0, 4430841], [0, 0, 0, 4973509]⟩) (.active ⟨[0, 0, 0, 16820], [28986, 0, 0, 0], [571654, 0, 0, 0], [1114322, 0, 0, 0], [1656989, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109456503323171902⟩), (false, ⟨false, 92727969935616869⟩), (false, ⟨false, 84363703241839352⟩), (false, ⟨false, 80181569894950594⟩), (false, ⟨false, 79136036558228404⟩), (false, ⟨false, 78613269889867309⟩), (false, ⟨false, 78351886555686762⟩), (false, ⟨false, 78221194888596488⟩), (false, ⟨false, 78155849055051351⟩), (true, ⟨false, 66914133550220131⟩), (true, ⟨false, 33457066775110065⟩), (true, ⟨false, 25092800081332548⟩), (true, ⟨false, 24047266744610358⟩), (true, ⟨false, 23524500076249263⟩), (true, ⟨false, 23393808409158989⟩), (true, ⟨false, 23328462575613852⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4065037], [0, 0, 0, 4126334], [0, 0, 0, 4669002], [0, 0, 0, 5211670], [0, 0, 0, 5754337]⟩) (.active ⟨[282868, 0, 0, 0], [825536, 0, 0, 0], [1368204, 0, 0, 0], [1910872, 0, 0, 0], [2453539, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 110159781506864646⟩), (false, ⟨false, 92627230539484946⟩), (false, ⟨false, 83860955055795096⟩), (false, ⟨false, 83587008946929788⟩), (false, ⟨false, 83450035892497134⟩), (false, ⟨false, 83381549365280807⟩), (false, ⟨false, 83347306101672643⟩), (true, ⟨false, 70130203869518798⟩), (true, ⟨false, 35065101934759399⟩), (true, ⟨false, 30681964192914474⟩), (true, ⟨false, 29586179757453242⟩), (true, ⟨false, 29517693230236915⟩), (true, ⟨false, 29483449966628751⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3359253], [0, 0, 0, 3677550], [0, 0, 0, 3995846], [0, 0, 0, 4314143], [0, 0, 0, 4632440]⟩) (.active ⟨[45354, 0, 0, 0], [363651, 0, 0, 0], [681948, 0, 0, 0], [1000244, 0, 0, 0], [1318541, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 110296641528010981⟩), (false, ⟨false, 92798305565917865⟩), (false, ⟨false, 88423721575394586⟩), (false, ⟨false, 86236429580132946⟩), (false, ⟨false, 85142783582502126⟩), (false, ⟨false, 84595960583686716⟩), (false, ⟨false, 84322549084279011⟩), (false, ⟨false, 84185843334575159⟩), (false, ⟨false, 84117490459723233⟩), (false, ⟨false, 84083314022297270⟩), (true, ⟨false, 69993343848372464⟩), (true, ⟨false, 34996671924186232⟩), (true, ⟨false, 30622087933662953⟩), (true, ⟨false, 30075264934847543⟩), (true, ⟨false, 29938559185143690⟩), (true, ⟨false, 29904382747717727⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3346920], [0, 0, 0, 3665022], [0, 0, 0, 3983124], [0, 0, 0, 4301226], [0, 0, 0, 4619328]⟩) (.active ⟨[46122, 0, 0, 0], [364224, 0, 0, 0], [682326, 0, 0, 0], [1000428, 0, 0, 0], [1318530, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_319 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_319 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_320 : SlimCountTreeJ := .split 1 t_bn_p36_318 t_bn_p36_319

private theorem ok_bn_p36_320 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_320 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_318 ok_bn_p36_319

private def t_bn_p36_321 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_321 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_321 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_322 : SlimCountTreeJ := .split 2 t_bn_p36_320 t_bn_p36_321

private theorem ok_bn_p36_322 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_322 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_320 ok_bn_p36_321

private def t_bn_p36_323 : SlimCountTreeJ := .split 0 t_bn_p36_317 t_bn_p36_322

private theorem ok_bn_p36_323 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_323 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_317 ok_bn_p36_322

private def t_bn_p36_324 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5399501], [0, 0, 0, 5811688], [0, 0, 0, 6223874], [0, 0, 0, 6636061], [0, 0, 0, 7048248]⟩) (.active ⟨[2026163, 0, 0, 0], [2438349, 0, 0, 0], [2850536, 0, 0, 0], [3262723, 0, 0, 0], [3674909, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5390605], [0, 0, 0, 5802783], [0, 0, 0, 6214961], [0, 0, 0, 6627139], [0, 0, 0, 7039317]⟩) (.active ⟨[2031273, 0, 0, 0], [2443451, 0, 0, 0], [2855629, 0, 0, 0], [3267807, 0, 0, 0], [3679985, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[(false, ⟨false, 146966303163256064⟩), (false, ⟨false, 126385113553700962⟩), (false, ⟨false, 121239816151312186⟩), (false, ⟨false, 118667167450117798⟩), (false, ⟨false, 117380843099520604⟩), (false, ⟨false, 117340645463564441⟩), (true, ⟨false, 82324758438220408⟩), (true, ⟨false, 79752109737026020⟩), (true, ⟨false, 78465785386428826⟩), (true, ⟨false, 78144204298779527⟩), (true, ⟨false, 77983413754954878⟩), (true, ⟨false, 77943216118998715⟩)], [], (.normalized 18 (.active ⟨[0, 0, 0, 3590900], [0, 0, 0, 3789285], [0, 0, 0, 3987669], [0, 0, 0, 4186053], [0, 0, 0, 4384438]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))

private theorem ok_bn_p36_324 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_324 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_325 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4219364], [0, 0, 0, 4537769], [0, 0, 0, 4856173], [0, 0, 0, 5174578], [0, 0, 0, 5492982]⟩) (.active ⟨[878242, 0, 0, 0], [1196646, 0, 0, 0], [1515051, 0, 0, 0], [1833455, 0, 0, 0], [2151860, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4212473], [0, 0, 0, 4530871], [0, 0, 0, 4849268], [0, 0, 0, 5167666], [0, 0, 0, 5486064]⟩) (.active ⟨[885135, 0, 0, 0], [1203532, 0, 0, 0], [1521930, 0, 0, 0], [1840328, 0, 0, 0], [2158725, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 5492982], [0, 0, 0, 5811387], [0, 0, 0, 6129791], [0, 0, 0, 6448195], [0, 0, 0, 6766600]⟩) (.active ⟨[2151860, 0, 0, 0], [2470264, 0, 0, 0], [2788668, 0, 0, 0], [3107073, 0, 0, 0], [3425477, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 5486064], [0, 0, 0, 5804461], [0, 0, 0, 6122859], [0, 0, 0, 6441257], [0, 0, 0, 6759654]⟩) (.active ⟨[2158725, 0, 0, 0], [2477123, 0, 0, 0], [2795521, 0, 0, 0], [3113918, 0, 0, 0], [3432316, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_325 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_325 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_326 : SlimCountTreeJ := .split 1 t_bn_p36_324 t_bn_p36_325

private theorem ok_bn_p36_326 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_326 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_324 ok_bn_p36_325

private def t_bn_p36_327 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_327 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_327 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_328 : SlimCountTreeJ := .split 2 t_bn_p36_326 t_bn_p36_327

private theorem ok_bn_p36_328 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_328 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_326 ok_bn_p36_327

private def t_bn_p36_329 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5379965], [0, 0, 0, 5792012], [0, 0, 0, 6204059], [0, 0, 0, 6616106], [0, 0, 0, 7028153]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5367598], [0, 0, 0, 5779393], [0, 0, 0, 6191188], [0, 0, 0, 6602983], [0, 0, 0, 7014778]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward)) (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p36_329 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_329 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_330 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4204219], [0, 0, 0, 4522516], [0, 0, 0, 4840813], [0, 0, 0, 5159109], [0, 0, 0, 5477406]⟩) (.active ⟨[890321, 0, 0, 0], [1208617, 0, 0, 0], [1526914, 0, 0, 0], [1845211, 0, 0, 0], [2163507, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 3291370], [0, 0, 0, 3540974], [0, 0, 0, 3790577], [0, 0, 0, 4040180], [0, 0, 0, 4289784]⟩) (.active ⟨[0, 0, 0, 9427], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 5477406], [0, 0, 0, 5795702], [0, 0, 0, 6113999], [0, 0, 0, 6432296], [0, 0, 0, 6750592]⟩) (.active ⟨[2163507, 0, 0, 0], [2481804, 0, 0, 0], [2800101, 0, 0, 0], [3118397, 0, 0, 0], [3436694, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 4289784], [0, 0, 0, 4539387], [0, 0, 0, 4788991], [0, 0, 0, 5038594], [0, 0, 0, 5288198]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_330 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_330 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_331 : SlimCountTreeJ := .split 1 t_bn_p36_329 t_bn_p36_330

private theorem ok_bn_p36_331 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_331 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_329 ok_bn_p36_330

private def t_bn_p36_332 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_332 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_332 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_333 : SlimCountTreeJ := .split 2 t_bn_p36_331 t_bn_p36_332

private theorem ok_bn_p36_333 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_333 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_331 ok_bn_p36_332

private def t_bn_p36_334 : SlimCountTreeJ := .split 0 t_bn_p36_328 t_bn_p36_333

private theorem ok_bn_p36_334 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_334 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_328 ok_bn_p36_333

private def t_bn_p36_335 : SlimCountTreeJ := .split 3 t_bn_p36_323 t_bn_p36_334

private theorem ok_bn_p36_335 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_335 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_323 ok_bn_p36_334

private def t_bn_p36_336 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p36_336 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_336 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_337 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 108402552223795830⟩), (false, ⟨false, 76378184150493434⟩), (false, ⟨false, 72375138141330634⟩), (false, ⟨false, 72124947765757959⟩), (false, ⟨false, 72093673968811374⟩), (true, ⟨false, 64048736146604792⟩), (true, ⟨false, 32024368073302396⟩), (true, ⟨false, 24018276054976797⟩), (true, ⟨false, 20015230045813997⟩), (true, ⟨false, 18013707041232597⟩), (true, ⟨false, 17513326290087247⟩), (true, ⟨false, 17482052493140662⟩)], [(false, ⟨false, 72080129116325231⟩), (false, ⟨false, 72073356690082159⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 4133198], [0, 0, 0, 4198350], [0, 0, 0, 4741351], [0, 0, 0, 5284351], [0, 0, 0, 5827351]⟩) (.active ⟨[357153, 0, 0, 0], [900153, 0, 0, 0], [1443153, 0, 0, 0], [1986153, 0, 0, 0], [2529153, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 108554100428550499⟩), (false, ⟨false, 76605506457625437⟩), (false, ⟨false, 74608719334442620⟩), (false, ⟨false, 73610325772851212⟩), (false, ⟨false, 73111128992055508⟩), (false, ⟨false, 72861530601657656⟩), (false, ⟨false, 72830330802857924⟩), (true, ⟨false, 63897187941850123⟩), (true, ⟨false, 31948593970925061⟩), (true, ⟨false, 23961445478193795⟩), (true, ⟨false, 19967871231828162⟩), (true, ⟨false, 17971084108645346⟩), (true, ⟨false, 17908684511045883⟩), (true, ⟨false, 17877484712246151⟩)], [(false, ⟨false, 72816574250945737⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 3122023], [0, 0, 0, 3170547], [0, 0, 0, 3582342], [0, 0, 0, 3994137], [0, 0, 0, 4405932]⟩) (.active ⟨[0, 0, 0, 163177], [0, 0, 0, 114653], [297141, 0, 0, 0], [708937, 0, 0, 0], [1120732, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 107645935791005367⟩), (false, ⟨false, 77202933752803445⟩), (false, ⟨false, 69592183243252964⟩), (false, ⟨false, 67689495615865344⟩), (false, ⟨false, 67213823709018439⟩), (false, ⟨false, 66975987755594986⟩), (false, ⟨false, 66857069778883260⟩), (true, ⟨false, 60886004076403843⟩), (true, ⟨false, 30443002038201921⟩), (true, ⟨false, 15221501019100960⟩), (true, ⟨false, 13318813391713340⟩), (true, ⟨false, 12843141484866435⟩), (true, ⟨false, 12605305531442982⟩), (true, ⟨false, 12486387554731256⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 3159045], [0, 0, 0, 3213419], [0, 0, 0, 3625214], [0, 0, 0, 4037009], [0, 0, 0, 4448804]⟩) (.active ⟨[0, 0, 0, 110679], [0, 0, 0, 56305], [355489, 0, 0, 0], [767284, 0, 0, 0], [1179079, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 2972491], [0, 0, 0, 3290788], [0, 0, 0, 3609085], [0, 0, 0, 3927381], [0, 0, 0, 4245678]⟩) (.active ⟨[0, 0, 0, 325706], [0, 0, 0, 7409], [310887, 0, 0, 0], [629184, 0, 0, 0], [947480, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 2963635], [0, 0, 0, 3281737], [0, 0, 0, 3599839], [0, 0, 0, 3917941], [0, 0, 0, 4236043]⟩) (.active ⟨[0, 0, 0, 321564], [0, 0, 0, 3462], [314639, 0, 0, 0], [632741, 0, 0, 0], [950843, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 107645935791005367⟩), (false, ⟨false, 77202933752803445⟩), (false, ⟨false, 69592183243252964⟩), (false, ⟨false, 67689495615865344⟩), (false, ⟨false, 67213823709018439⟩), (false, ⟨false, 66975987755594986⟩), (false, ⟨false, 66857069778883260⟩), (true, ⟨false, 60886004076403843⟩), (true, ⟨false, 30443002038201921⟩), (true, ⟨false, 15221501019100960⟩), (true, ⟨false, 13318813391713340⟩), (true, ⟨false, 12843141484866435⟩), (true, ⟨false, 12605305531442982⟩), (true, ⟨false, 12486387554731256⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3436596], [0, 0, 0, 3754697], [0, 0, 0, 4072799], [0, 0, 0, 4390901], [0, 0, 0, 4709003]⟩) (.active ⟨[166871, 0, 0, 0], [484973, 0, 0, 0], [803075, 0, 0, 0], [1121176, 0, 0, 0], [1439278, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_337 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_337 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_338 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_338 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨664873, 3200000⟩, lamU := ⟨725316, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_338 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_339 : SlimCountTreeJ := .split 1 t_bn_p36_337 t_bn_p36_338

private theorem ok_bn_p36_339 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_339 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨604430, 3200000⟩, lamU := ⟨664873, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨664873, 3200000⟩, lamU := ⟨725316, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_337 ok_bn_p36_338

private def t_bn_p36_340 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_340 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_340 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_341 : SlimCountTreeJ := .split 2 t_bn_p36_339 t_bn_p36_340

private theorem ok_bn_p36_341 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_341 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_339 ok_bn_p36_340

private def t_bn_p36_342 : SlimCountTreeJ := .split 0 t_bn_p36_336 t_bn_p36_341

private theorem ok_bn_p36_342 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_342 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_336 ok_bn_p36_341

private def t_bn_p36_343 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p36_343 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_343 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_344 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 108341244657379155⟩), (false, ⟨false, 76286222800868421⟩), (false, ⟨false, 74282783934836500⟩), (false, ⟨false, 73281064501820539⟩), (false, ⟨false, 73218457037257041⟩), (false, ⟨false, 73187153304975292⟩), (true, ⟨false, 64110043713021467⟩), (true, ⟨false, 32055021856510733⟩), (true, ⟨false, 24041266392383049⟩), (true, ⟨false, 20034388660319207⟩), (true, ⟨false, 19032669227303246⟩), (true, ⟨false, 18782239369049256⟩), (true, ⟨false, 18657024439922261⟩), (true, ⟨false, 18594416975358763⟩), (true, ⟨false, 18563113243077014⟩)], [(false, ⟨false, 73180083980668500⟩)], (.normalized 17 (.active ⟨[0, 0, 0, 3680868], [0, 0, 0, 3930625], [0, 0, 0, 4180381], [0, 0, 0, 4430137], [0, 0, 0, 4679893]⟩) (.active ⟨[398248, 0, 0, 0], [648004, 0, 0, 0], [897760, 0, 0, 0], [1147517, 0, 0, 0], [1397273, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 108492278335010560⟩), (false, ⟨false, 76512773317315529⟩), (false, ⟨false, 74514054253709589⟩), (false, ⟨false, 74014374487808104⟩), (false, ⟨false, 73951914517070418⟩), (false, ⟨false, 73920684531701575⟩), (true, ⟨false, 63959010035390062⟩), (true, ⟨false, 31979505017695031⟩), (true, ⟨false, 23984628763271273⟩), (true, ⟨false, 19987190636059394⟩), (true, ⟨false, 18987831104256424⟩), (true, ⟨false, 18925371133518738⟩)], [], (.normalized 17 (.active ⟨[0, 0, 0, 3670522], [0, 0, 0, 3920125], [0, 0, 0, 4169729], [0, 0, 0, 4419332], [0, 0, 0, 4668936]⟩) (.active ⟨[400797, 0, 0, 0], [650400, 0, 0, 0], [900004, 0, 0, 0], [1149607, 0, 0, 0], [1399211, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 4335813], [0, 0, 0, 4585569], [0, 0, 0, 4835325], [0, 0, 0, 5085082], [0, 0, 0, 5334838]⟩) (.active ⟨[1053192, 0, 0, 0], [1302949, 0, 0, 0], [1552705, 0, 0, 0], [1802461, 0, 0, 0], [2052217, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 4327631], [0, 0, 0, 4577235], [0, 0, 0, 4826838], [0, 0, 0, 5076442], [0, 0, 0, 5326045]⟩) (.active ⟨[1057906, 0, 0, 0], [1307510, 0, 0, 0], [1557113, 0, 0, 0], [1806716, 0, 0, 0], [2056320, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) .leafJointInward))) .leafJointInward) .leafJointInward)

private theorem ok_bn_p36_344 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_344 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_345 : SlimCountTreeJ := .split 0 t_bn_p36_343 t_bn_p36_344

private theorem ok_bn_p36_345 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_345 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_343 ok_bn_p36_344

private def t_bn_p36_346 : SlimCountTreeJ := .split 3 t_bn_p36_342 t_bn_p36_345

private theorem ok_bn_p36_346 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_346 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_342 ok_bn_p36_345

private def t_bn_p36_347 : SlimCountTreeJ := .split 1 t_bn_p36_335 t_bn_p36_346

private theorem ok_bn_p36_347 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_347 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_335 ok_bn_p36_346

private def t_bn_p36_348 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 164612597084570484⟩), (false, ⟨false, 163142841753458247⟩), (false, ⟨false, 162775402920680188⟩), (false, ⟨false, 162683543212485673⟩), (false, ⟨false, 162637613358388415⟩), (true, ⟨false, 164612597084570484⟩), (true, ⟨false, 163142841753458247⟩), (true, ⟨false, 162775402920680188⟩), (true, ⟨false, 162683543212485673⟩), (true, ⟨false, 162637613358388415⟩)], [], .fast⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p36_348 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_348 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_349 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) .leafJointInward))

private theorem ok_bn_p36_349 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_349 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_350 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 136594911913026471⟩), (false, ⟨false, 118666723684339396⟩), (false, ⟨false, 109702629569995858⟩), (false, ⟨false, 109422501628922622⟩), (false, ⟨false, 109352469643654313⟩), (true, ⟨false, 71712752914748301⟩), (true, ⟨false, 67230705857576532⟩), (true, ⟨false, 64989682328990647⟩), (true, ⟨false, 63869170564697705⟩), (true, ⟨false, 63589042623624469⟩), (true, ⟨false, 63519010638356160⟩), (true, ⟨false, 63483994645722005⟩)], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4], 3, true⟩))) .leafJointInward) .leafJointInward))

private theorem ok_bn_p36_350 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_350 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_351 : SlimCountTreeJ := .split 3 t_bn_p36_349 t_bn_p36_350

private theorem ok_bn_p36_351 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_351 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_349 ok_bn_p36_350

private def t_bn_p36_352 : SlimCountTreeJ := .split 1 t_bn_p36_348 t_bn_p36_351

private theorem ok_bn_p36_352 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_352 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_348 ok_bn_p36_351

private def t_bn_p36_353 : SlimCountTreeJ := .split 3 t_bn_p36_347 t_bn_p36_352

private theorem ok_bn_p36_353 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_353 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_347 ok_bn_p36_352

private def t_bn_p36_354 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_354 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 800000⟩, lamU := ⟨241772, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_354 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_355 : SlimCountTreeJ := .split 1 t_bn_p36_353 t_bn_p36_354

private theorem ok_bn_p36_355 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_355 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 800000⟩, lamU := ⟨241772, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_353 ok_bn_p36_354

private def t_bn_p36_356 : SlimCountTreeJ := .split 3 t_bn_p36_312 t_bn_p36_355

private theorem ok_bn_p36_356 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_356 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_312 ok_bn_p36_355

private def t_bn_p36_357 : SlimCountTreeJ := .split 1 t_bn_p36_225 t_bn_p36_356

private theorem ok_bn_p36_357 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨60443, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_357 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨60443, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_225 ok_bn_p36_356

private def t_bn_p36_358 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_358 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 200000⟩, lamU := ⟨120886, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_358 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_359 : SlimCountTreeJ := .split 1 t_bn_p36_357 t_bn_p36_358

private theorem ok_bn_p36_359 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      spec_bn_p36.rootBoxShift t_bn_p36_359 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨60443, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 200000⟩, lamU := ⟨120886, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_357 ok_bn_p36_358

private def t_bn_p36_360 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 156905314380819804⟩), (false, ⟨false, 153636453664552724⟩), (false, ⟨false, 152002023306419184⟩), (false, ⟨false, 151593415716885799⟩), (false, ⟨false, 151389111922119106⟩), (true, ⟨false, 170491625559210288⟩), (true, ⟨false, 156283990095942764⟩), (true, ⟨false, 152732081230125883⟩), (true, ⟨false, 151844104013671662⟩), (true, ⟨false, 151400115405444552⟩)], [(true, ⟨false, 151363152486644394⟩)], (.coupledZero 13)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p36_360 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨60443, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_360 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_361 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 177932148104371218⟩), (false, ⟨false, 165222708954058988⟩), (false, ⟨false, 158867989378902873⟩), (false, ⟨false, 155690629591324815⟩), (false, ⟨false, 154101949697535786⟩), (false, ⟨false, 153307609750641272⟩), (false, ⟨false, 153109024763917643⟩), (false, ⟨false, 153009732270555829⟩), (false, ⟨false, 152960086023874922⟩), (true, ⟨false, 164612602804723170⟩), (true, ⟨false, 157753744354526371⟩), (true, ⟨false, 154324315129427971⟩), (true, ⟨false, 153466957823153371⟩), (true, ⟨false, 153038279170016071⟩), (true, ⟨false, 152984694338373908⟩)], [], .fast⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))))

private theorem ok_bn_p36_361 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_361 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_362 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward))

private theorem ok_bn_p36_362 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_362 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_363 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) .leafJointInward) (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward))

private theorem ok_bn_p36_363 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_363 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_364 : SlimCountTreeJ := .split 3 t_bn_p36_362 t_bn_p36_363

private theorem ok_bn_p36_364 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_364 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_362 ok_bn_p36_363

private def t_bn_p36_365 : SlimCountTreeJ := .split 1 t_bn_p36_361 t_bn_p36_364

private theorem ok_bn_p36_365 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_365 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_361 ok_bn_p36_364

private def t_bn_p36_366 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 155823831962581419⟩), (false, ⟨false, 155418040733512196⟩), (false, ⟨false, 155215145118977585⟩), (false, ⟨false, 155113697311710279⟩), (false, ⟨false, 155062973408076626⟩), (true, ⟨false, 158733580050236053⟩), (true, ⟨false, 155426630465856135⟩), (true, ⟨false, 155219946116832390⟩), (true, ⟨false, 155116603942320517⟩), (true, ⟨false, 155064932855064581⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p36_366 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_366 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_367 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 155859346833144324⟩), (false, ⟨false, 132834194121615150⟩), (false, ⟨false, 127077905943732856⟩), (false, ⟨false, 126718137932615212⟩), (false, ⟨false, 126628195929835801⟩), (false, ⟨false, 126583224928446095⟩), (true, ⟨false, 139573234372771974⟩), (true, ⟨false, 116311028643976645⟩), (true, ⟨false, 104679925779578980⟩), (true, ⟨false, 98864374347380148⟩), (true, ⟨false, 95956598631280732⟩), (true, ⟨false, 95229654702255878⟩), (true, ⟨false, 95138786711127771⟩), (true, ⟨false, 95093352715563717⟩)], [(false, ⟨false, 126556644168103205⟩)], (.coupledZero 14)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 152210858378062398⟩), (false, ⟨false, 130332597872919051⟩), (false, ⟨false, 124863032746633214⟩), (false, ⟨false, 123495641465061755⟩), (false, ⟨false, 122811945824276025⟩), (true, ⟨false, 87513042020573385⟩), (true, ⟨false, 87171194200180520⟩), (true, ⟨false, 87000270289984087⟩), (true, ⟨false, 86914808334885871⟩), (true, ⟨false, 86872077357336763⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) .leafJointInward)) (.slim (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 178330316845040425⟩), (false, ⟨false, 165592437070394680⟩), (false, ⟨false, 159223497183071808⟩), (false, ⟨false, 158825438440114128⟩), (true, ⟨false, 178330316845040425⟩), (true, ⟨false, 165592437070394680⟩), (true, ⟨false, 159223497183071808⟩), (true, ⟨false, 158825438440114128⟩)], [], (.coupledZero 16)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p36_367 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_367 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_368 : SlimCountTreeJ := .split 1 t_bn_p36_366 t_bn_p36_367

private theorem ok_bn_p36_368 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_368 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 1600000⟩, lamU := ⟨181329, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 1600000⟩, lamU := ⟨241772, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_366 ok_bn_p36_367

private def t_bn_p36_369 : SlimCountTreeJ := .split 3 t_bn_p36_365 t_bn_p36_368

private theorem ok_bn_p36_369 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_369 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_365 ok_bn_p36_368

private def t_bn_p36_370 : SlimCountTreeJ := .split 1 t_bn_p36_360 t_bn_p36_369

private theorem ok_bn_p36_370 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨60443, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_370 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨60443, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 800000⟩, lamU := ⟨120886, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_360 ok_bn_p36_369

private def t_bn_p36_371 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_bn_p36_371 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨60443, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_371 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_372 : SlimCountTreeJ := .split 3 t_bn_p36_370 t_bn_p36_371

private theorem ok_bn_p36_372 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨60443, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_372 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨60443, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨60443, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_370 ok_bn_p36_371

private def t_bn_p36_373 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward) (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward))

private theorem ok_bn_p36_373 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_373 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_374 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_374 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_374 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_375 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_375 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_375 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_376 : SlimCountTreeJ := .split 1 t_bn_p36_374 t_bn_p36_375

private theorem ok_bn_p36_376 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_376 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_374 ok_bn_p36_375

private def t_bn_p36_377 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_377 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_377 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_378 : SlimCountTreeJ := .split 2 t_bn_p36_376 t_bn_p36_377

private theorem ok_bn_p36_378 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_378 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_376 ok_bn_p36_377

private def t_bn_p36_379 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_379 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_379 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_380 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 14712140], [0, 0, 0, 14169911], [0, 0, 0, 13627682], [0, 0, 0, 13085453], [0, 0, 0, 12543224]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_380 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_380 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_381 : SlimCountTreeJ := .split 1 t_bn_p36_379 t_bn_p36_380

private theorem ok_bn_p36_381 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_381 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨483544, 3200000⟩, lamU := ⟨543987, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨543987, 3200000⟩, lamU := ⟨604430, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_379 ok_bn_p36_380

private def t_bn_p36_382 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_382 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_382 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_383 : SlimCountTreeJ := .split 2 t_bn_p36_381 t_bn_p36_382

private theorem ok_bn_p36_383 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_383 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_381 ok_bn_p36_382

private def t_bn_p36_384 : SlimCountTreeJ := .split 0 t_bn_p36_378 t_bn_p36_383

private theorem ok_bn_p36_384 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_384 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_378 ok_bn_p36_383

private def t_bn_p36_385 : SlimCountTreeJ := .split 3 t_bn_p36_373 t_bn_p36_384

private theorem ok_bn_p36_385 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_385 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_373 ok_bn_p36_384

private def t_bn_p36_386 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p36_386 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_386 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_387 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 136760677661070549⟩), (false, ⟨false, 118915372306405513⟩), (false, ⟨false, 109992719629072995⟩), (false, ⟨false, 109853303180989674⟩), (true, ⟨false, 71381221418660145⟩), (true, ⟨false, 66919895079993885⟩), (true, ⟨false, 64689231910660755⟩), (true, ⟨false, 63573900325994190⟩)], [], .fast⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 108492278335010560⟩), (false, ⟨false, 76512773317315529⟩), (false, ⟨false, 74514054253709589⟩), (false, ⟨false, 74014374487808104⟩), (false, ⟨false, 73951914517070418⟩), (false, ⟨false, 73920684531701575⟩), (true, ⟨false, 63959010035390062⟩), (true, ⟨false, 31979505017695031⟩), (true, ⟨false, 23984628763271273⟩), (true, ⟨false, 19987190636059394⟩), (true, ⟨false, 18987831104256424⟩), (true, ⟨false, 18925371133518738⟩)], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward))) .leafJointInward) .leafJointInward)

private theorem ok_bn_p36_387 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_387 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_388 : SlimCountTreeJ := .split 0 t_bn_p36_386 t_bn_p36_387

private theorem ok_bn_p36_388 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_388 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_386 ok_bn_p36_387

private def t_bn_p36_389 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p36_389 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_389 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_390 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 108341244657379155⟩), (false, ⟨false, 76286222800868421⟩), (false, ⟨false, 74282783934836500⟩), (false, ⟨false, 73281064501820539⟩), (false, ⟨false, 73218457037257041⟩), (false, ⟨false, 73187153304975292⟩), (true, ⟨false, 64110043713021467⟩), (true, ⟨false, 32055021856510733⟩), (true, ⟨false, 24041266392383049⟩), (true, ⟨false, 20034388660319207⟩), (true, ⟨false, 19032669227303246⟩), (true, ⟨false, 18782239369049256⟩), (true, ⟨false, 18657024439922261⟩), (true, ⟨false, 18594416975358763⟩), (true, ⟨false, 18563113243077014⟩)], [(false, ⟨false, 73180083980668500⟩)], (.coupledZero 13)⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 108492278335010560⟩), (false, ⟨false, 76512773317315529⟩), (false, ⟨false, 74514054253709589⟩), (false, ⟨false, 74014374487808104⟩), (false, ⟨false, 73951914517070418⟩), (false, ⟨false, 73920684531701575⟩), (true, ⟨false, 63959010035390062⟩), (true, ⟨false, 31979505017695031⟩), (true, ⟨false, 23984628763271273⟩), (true, ⟨false, 19987190636059394⟩), (true, ⟨false, 18987831104256424⟩), (true, ⟨false, 18925371133518738⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 11232549], [0, 0, 0, 10820969], [0, 0, 0, 10409389], [0, 0, 0, 9997810], [0, 0, 0, 9586230]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 108492278335010560⟩), (false, ⟨false, 76512773317315529⟩), (false, ⟨false, 74514054253709589⟩), (false, ⟨false, 74014374487808104⟩), (false, ⟨false, 73951914517070418⟩), (false, ⟨false, 73920684531701575⟩), (true, ⟨false, 63959010035390062⟩), (true, ⟨false, 31979505017695031⟩), (true, ⟨false, 23984628763271273⟩), (true, ⟨false, 19987190636059394⟩), (true, ⟨false, 18987831104256424⟩), (true, ⟨false, 18925371133518738⟩)], [], (.coupledZero 12)⟩, [], [4], 1, true⟩)) .leafJointInward))) .leafJointInward) .leafJointInward)

private theorem ok_bn_p36_390 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_390 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_391 : SlimCountTreeJ := .split 0 t_bn_p36_389 t_bn_p36_390

private theorem ok_bn_p36_391 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_391 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_389 ok_bn_p36_390

private def t_bn_p36_392 : SlimCountTreeJ := .split 3 t_bn_p36_388 t_bn_p36_391

private theorem ok_bn_p36_392 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_392 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_388 ok_bn_p36_391

private def t_bn_p36_393 : SlimCountTreeJ := .split 1 t_bn_p36_385 t_bn_p36_392

private theorem ok_bn_p36_393 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_393 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_385 ok_bn_p36_392

private def t_bn_p36_394 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 146966303163256064⟩), (false, ⟨false, 126385113553700962⟩), (false, ⟨false, 121239816151312186⟩), (false, ⟨false, 118667167450117798⟩), (false, ⟨false, 117380843099520604⟩), (false, ⟨false, 117340645463564441⟩), (true, ⟨false, 82324758438220408⟩), (true, ⟨false, 79752109737026020⟩), (true, ⟨false, 78465785386428826⟩), (true, ⟨false, 78144204298779527⟩), (true, ⟨false, 77983413754954878⟩), (true, ⟨false, 77943216118998715⟩)], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 141800171504812288⟩), (false, ⟨false, 122555264569026710⟩), (false, ⟨false, 112932811101133921⟩), (false, ⟨false, 111730004417647322⟩), (false, ⟨false, 111579653582211497⟩), (false, ⟨false, 111542065873352540⟩), (true, ⟨false, 76979627743142313⟩), (true, ⟨false, 72168401009195918⟩), (true, ⟨false, 69762787642222720⟩), (true, ⟨false, 69161384300479420⟩), (true, ⟨false, 69011033465043595⟩), (true, ⟨false, 68935858047325682⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 141844245386184355⟩), (false, ⟨false, 122621375391084810⟩), (false, ⟨false, 113009940393535038⟩), (false, ⟨false, 112709583049861607⟩), (false, ⟨false, 112559404378024892⟩), (false, ⟨false, 112484315042106534⟩), (false, ⟨false, 112446770374147355⟩), (true, ⟨false, 76891479980398178⟩), (true, ⟨false, 72085762481623291⟩), (true, ⟨false, 69682903732235848⟩), (true, ⟨false, 69607814396317490⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 9868905], [0, 0, 0, 9457330], [0, 0, 0, 9045754], [0, 0, 0, 8634178], [0, 0, 0, 8222602]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_394 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_394 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_395 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 147060107114240158⟩), (false, ⟨false, 126525819480177103⟩), (false, ⟨false, 121392247571661339⟩), (false, ⟨false, 118825461617403457⟩), (false, ⟨false, 117542068640274516⟩), (false, ⟨false, 117381644518133398⟩), (false, ⟨false, 117301432457062839⟩), (true, ⟨false, 82137150536252219⟩), (true, ⟨false, 79570364581994337⟩), (true, ⟨false, 78286971604865396⟩), (true, ⟨false, 77966123360583160⟩), (true, ⟨false, 77805699238442042⟩), (true, ⟨false, 77725487177371483⟩), (true, ⟨false, 77685381146836204⟩)], [(false, ⟨false, 117278618235591354⟩)], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 147100937973436196⟩), (false, ⟨false, 126587065768971160⟩), (false, ⟨false, 121458597717854901⟩), (false, ⟨false, 118894363692296771⟩), (false, ⟨false, 118253305185907238⟩), (false, ⟨false, 118093040559309855⟩), (true, ⟨false, 82055488817860143⟩), (true, ⟨false, 79491254792302013⟩), (true, ⟨false, 78850196285912480⟩), (true, ⟨false, 78529667032717714⟩), (true, ⟨false, 78369402406120331⟩), (true, ⟨false, 78289270092821639⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩))) (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 1, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[(false, ⟨false, 141873630148967658⟩), (false, ⟨false, 122665452535259765⟩), (false, ⟨false, 117863408131832791⟩), (false, ⟨false, 115462385930119304⟩), (false, ⟨false, 115162258154905118⟩), (false, ⟨false, 115087226211101571⟩), (true, ⟨false, 76832710454831573⟩), (true, ⟨false, 72030666051404599⟩), (true, ⟨false, 71880602163797506⟩)], [(false, ⟨false, 115065628881574134⟩)], (.coupledZero 14)⟩, [], [4], 2, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_395 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_395 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_396 : SlimCountTreeJ := .split 0 t_bn_p36_394 t_bn_p36_395

private theorem ok_bn_p36_396 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_396 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_394 ok_bn_p36_395

private def t_bn_p36_397 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 491409], [0, 0, 0, 1370800], [0, 0, 0, 2250192]⟩) (.active ⟨[0, 0, 0, 4568171], [0, 0, 0, 3688779], [0, 0, 0, 2809388], [0, 0, 0, 1929997], [0, 0, 0, 1050606]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))

private theorem ok_bn_p36_397 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_397 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_398 : SlimCountTreeJ := .split 3 t_bn_p36_396 t_bn_p36_397

private theorem ok_bn_p36_398 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_398 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_396 ok_bn_p36_397

private def t_bn_p36_399 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 136594911913026471⟩), (false, ⟨false, 118666723684339396⟩), (false, ⟨false, 109702629569995858⟩), (false, ⟨false, 109422501628922622⟩), (false, ⟨false, 109352469643654313⟩), (true, ⟨false, 71712752914748301⟩), (true, ⟨false, 67230705857576532⟩), (true, ⟨false, 64989682328990647⟩), (true, ⟨false, 63869170564697705⟩), (true, ⟨false, 63589042623624469⟩), (true, ⟨false, 63519010638356160⟩), (true, ⟨false, 63483994645722005⟩)], [], (.coupledZero 15)⟩, [], [4], 2, true⟩))) .leafJointInward) .leafJointInward)

private theorem ok_bn_p36_399 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_19 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_399 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_400 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 136710333101860080⟩), (false, ⟨false, 118839855467589809⟩), (false, ⟨false, 109904616650454674⟩), (false, ⟨false, 109346164224383728⟩), (false, ⟨false, 109206551117865991⟩), (false, ⟨false, 109136744564607123⟩), (false, ⟨false, 109101841287977689⟩), (true, ⟨false, 71481910537081082⟩), (true, ⟨false, 67014291128513514⟩), (true, ⟨false, 64780481424229730⟩), (true, ⟨false, 63663576572087838⟩), (true, ⟨false, 63105124146016892⟩), (true, ⟨false, 63035317592758023⟩), (true, ⟨false, 63000414316128589⟩)], [], (.coupledZero 15)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 136760677661070549⟩), (false, ⟨false, 118915372306405513⟩), (false, ⟨false, 109992719629072995⟩), (false, ⟨false, 109853303180989674⟩), (true, ⟨false, 71381221418660145⟩), (true, ⟨false, 66919895079993885⟩), (true, ⟨false, 64689231910660755⟩), (true, ⟨false, 63573900325994190⟩)], [], (.coupledZero 15)⟩, [], [4], 5, true⟩)))) .leafJointInward) .leafJointInward)

private theorem ok_bn_p36_400 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_20 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_400 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_401 : SlimCountTreeJ := .split 0 t_bn_p36_399 t_bn_p36_400

private theorem ok_bn_p36_401 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_401 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_19_eq pc_bn_p36_20_eq ok_bn_p36_399 ok_bn_p36_400

private def t_bn_p36_402 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 136555365994715240⟩), (false, ⟨false, 118607404806872549⟩), (false, ⟨false, 114120414509911876⟩), (false, ⟨false, 111876919361431540⟩), (false, ⟨false, 111316045574311456⟩), (false, ⟨false, 111280990962616450⟩), (true, ⟨false, 71791844751370763⟩), (true, ⟨false, 67304854454410090⟩), (true, ⟨false, 66183106880169921⟩), (true, ⟨false, 65622233093049837⟩), (true, ⟨false, 65552123869659826⟩), (true, ⟨false, 65517069257964821⟩)], [], (.coupledZero 15)⟩, [], [3], 3, true⟩)) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [3], 3, true⟩)) .leafJointInward) .leafJointInward))

private theorem ok_bn_p36_402 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_402 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_403 : SlimCountTreeJ := .split 3 t_bn_p36_401 t_bn_p36_402

private theorem ok_bn_p36_403 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_403 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_401 ok_bn_p36_402

private def t_bn_p36_404 : SlimCountTreeJ := .split 1 t_bn_p36_398 t_bn_p36_403

private theorem ok_bn_p36_404 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_404 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨241772, 1600000⟩, lamU := ⟨302215, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨302215, 1600000⟩, lamU := ⟨362658, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_398 ok_bn_p36_403

private def t_bn_p36_405 : SlimCountTreeJ := .split 3 t_bn_p36_393 t_bn_p36_404

private theorem ok_bn_p36_405 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_405 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_393 ok_bn_p36_404

private def t_bn_p36_406 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_406 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 800000⟩, lamU := ⟨241772, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_406 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_407 : SlimCountTreeJ := .split 1 t_bn_p36_405 t_bn_p36_406

private theorem ok_bn_p36_407 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_407 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120886, 800000⟩, lamU := ⟨181329, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨181329, 800000⟩, lamU := ⟨241772, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_405 ok_bn_p36_406

private def t_bn_p36_408 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 4, true⟩)))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward)

private theorem ok_bn_p36_408 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_408 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_409 : SlimCountTreeJ := .split 3 t_bn_p36_407 t_bn_p36_408

private theorem ok_bn_p36_409 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_409 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_407 ok_bn_p36_408

private def t_bn_p36_410 : SlimCountTreeJ := .split 1 t_bn_p36_372 t_bn_p36_409

private theorem ok_bn_p36_410 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨60443, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_410 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨60443, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 400000⟩, lamU := ⟨120886, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_372 ok_bn_p36_409

private def t_bn_p36_411 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_411 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 200000⟩, lamU := ⟨120886, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ } t_bn_p36_411 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_412 : SlimCountTreeJ := .split 1 t_bn_p36_410 t_bn_p36_411

private theorem ok_bn_p36_412 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      spec_bn_p36.rootBoxShift t_bn_p36_412 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨60443, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨60443, 200000⟩, lamU := ⟨120886, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨6799, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_410 ok_bn_p36_411

private def t_bn_p36_413 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_413 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      spec_bn_p36.rootBoxShift t_bn_p36_413 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_414 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_414 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 7
      spec_bn_p36.rootBoxShift t_bn_p36_414 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_415 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_415 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 8
      spec_bn_p36.rootBoxShift t_bn_p36_415 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_416 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_416 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 9
      spec_bn_p36.rootBoxShift t_bn_p36_416 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_417 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_417 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 10
      spec_bn_p36.rootBoxShift t_bn_p36_417 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_418 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_418 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 11
      spec_bn_p36.rootBoxShift t_bn_p36_418 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_419 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_419 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 12
      spec_bn_p36.rootBoxShift t_bn_p36_419 = true := by
  prawitz_kernel_rfl

private def roots_bn_p36 : List SlimCountTreeJ :=
  [t_bn_p36_1, t_bn_p36_2, t_bn_p36_3, t_bn_p36_16, t_bn_p36_359, t_bn_p36_412, t_bn_p36_413, t_bn_p36_414, t_bn_p36_415, t_bn_p36_416, t_bn_p36_417, t_bn_p36_418, t_bn_p36_419]

private theorem roots_bn_p36_ok :
    checkJointCountForestFast spec_bn_p36 roots_bn_p36 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p36_eq rc0_bn_p36_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p36_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p36_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p36_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p36_16
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p36_359
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p36_412
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p36_413
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p36_414
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p36_415
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p36_416
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p36_417
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p36_418
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p36_419
    (by decide))))))))))))))

theorem bn_p36_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p36 P H) :
    Real.sqrt (spec_bn_p36.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p36.n H - gaussianCDF (H / Real.sqrt (spec_bn_p36.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p36_ok

end BerryEsseen.Data.Finite12To14.N12

end
