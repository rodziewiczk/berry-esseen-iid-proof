module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p35 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨35, 100⟩, pU := ⟨36, 100⟩,
    lamMax := ⟨93039, 200000⟩, d0 := ⟨137079, 1000000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨3, 2⟩, rPos := ⟨12, 5⟩,
    outer0 := ⟨100233, 250000⟩, outer1 := ⟨561491, 1000000⟩,
    hMinus := ⟨471811, 250000⟩, hPlus := ⟨1735909, 1000000⟩,
    dCap := ⟨1174951, 1000000⟩,
    bCharge := ⟨19603, 250000⟩, gCharge := ⟨3999659, 500000⟩, hCharge := ⟨2357161, 1000000⟩,
    gapA := ⟨27961, 62500⟩, gapB := ⟨501427, 500000⟩,
    quads := [
    { a := ⟨false, 1005443, 1000000⟩, fPlus := ⟨false, 49877, 125000⟩, fMinus := ⟨false, 52047, 62500⟩, qBudget := ⟨229241, 500000⟩ },
    { a := ⟨false, 8473, 8000⟩, fPlus := ⟨false, 49877, 125000⟩, fMinus := ⟨false, 52047, 62500⟩, qBudget := ⟨51869, 100000⟩ },
    { a := ⟨false, 1005851, 1000000⟩, fPlus := ⟨false, 398901, 1000000⟩, fMinus := ⟨false, 208273, 250000⟩, qBudget := ⟨229373, 500000⟩ },
    { a := ⟨false, 211913, 200000⟩, fPlus := ⟨false, 398901, 1000000⟩, fMinus := ⟨false, 208273, 250000⟩, qBudget := ⟨259483, 500000⟩ },
    { a := ⟨false, 465523, 500000⟩, fPlus := ⟨false, 396297, 1000000⟩, fMinus := ⟨false, 840843, 1000000⟩, qBudget := ⟨29047, 62500⟩ },
    { a := ⟨false, 490827, 500000⟩, fPlus := ⟨false, 396297, 1000000⟩, fMinus := ⟨false, 840843, 1000000⟩, qBudget := ⟨105049, 200000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 176723, 1000000⟩, ⟨false, 307221, 1000000⟩)),
    useAlloc := false }

private def sqN_bn_p35 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_bn_p35_eq :
    sqN_bn_p35 = sqrtCheckedF (DInterval.ofNat spec_bn_p35.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p35 : ProbSlabCache :=
  { n := 14, pL := ⟨35, 100⟩, pU := ⟨36, 100⟩,
    massTbl := [(⟨false, 2230074519853062⟩, ⟨false, 2770682316164486⟩), (⟨false, 17561836843842858⟩, ⟨false, 20886682075701512⟩), (⟨false, 64210465960300387⟩, ⟨false, 73103387264955320⟩), (⟨false, 144473548410675848⟩, ⟨false, 157453449493749864⟩), (⟨false, 223482520197763827⟩, ⟨false, 233152223288822838⟩), (⟨false, 251087009695654132⟩, ⟨false, 251480271253817606⟩), (⟨false, 202801046292642798⟩, ⟨false, 212133798468974382⟩), (⟨false, 124800643872394776⟩, ⟨false, 136371727587199104⟩), (⟨false, 58800303362953152⟩, ⟨false, 67120459671824559⟩), (⟨false, 21107801207214722⟩, ⟨false, 25170172376935586⟩), (⟨false, 5682869555788425⟩, ⟨false, 7079110981013071⟩), (⟨false, 1112729703230964⟩, ⟨false, 1447999973389060⟩), (⟨false, 149790536973350⟩, ⟨false, 203624996257865⟩), (⟨false, 12408683536256⟩, ⟨false, 17621393906942⟩), (⟨false, 477257059086⟩, ⟨false, 708002433761⟩)],
    cumHiTbl := [⟨false, 2770682316164486⟩, ⟨false, 23657364391865998⟩, ⟨false, 96760751656821318⟩, ⟨false, 254214201150571182⟩, ⟨false, 487366424439394020⟩, ⟨false, 738453434135050154⟩, ⟨false, 941254480427695955⟩, ⟨false, 1066055124300094163⟩, ⟨false, 1124855427663050318⟩, ⟨false, 1145963228870267042⟩, ⟨false, 1151646098426056468⟩, ⟨false, 1152758828129288160⟩, ⟨false, 1152908618666261692⟩, ⟨false, 1152921027349797962⟩, ⟨false, 1152921504606857050⟩],
    cdfMidTbl := [⟨⟨false, 2486770717266554⟩, ⟨false, 2486770717266555⟩⟩, ⟨⟨false, 21648399344886354⟩, ⟨false, 21648399344886369⟩⟩, ⟨⟨false, 90199497109588179⟩, ⟨false, 90199497109588285⟩⟩, ⟨⟨false, 241118192963660143⟩, ⟨false, 241118192963660613⟩⟩, ⟨⟨false, 469543583393951197⟩, ⟨false, 469543583393952668⟩⟩, ⟨⟨false, 720988586813340977⟩, ⟨false, 720988586813344450⟩⟩, ⟨⟨false, 928576903589813609⟩, ⟨false, 928576903589820085⟩⟩, ⟨⟨false, 1059152943378334793⟩, ⟨false, 1059152943378344701⟩⟩, ⟨⟨false, 1122036947036178161⟩, ⟨false, 1122036947036191072⟩⟩, ⟨⟨false, 1145110664140606151⟩, ⟨false, 1145110664140621064⟩⟩, ⟨⟨false, 1151460407994925016⟩, ⟨false, 1151460407994940930⟩⟩, ⟨⟨false, 1152731251726162824⟩, ⟨false, 1152731251726179102⟩⟩, ⟨⟨false, 1152906115882980447⟩, ⟨false, 1152906115882996816⟩⟩, ⟨⟨false, 1152920922508065769⟩, ⟨false, 1152920922508082166⟩⟩, ⟨⟨false, 1152921504606837119⟩, ⟨false, 1152921504606853517⟩⟩] }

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
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_5 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_6 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_7 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_8 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_8 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ } t_bn_p35_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_9 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩)))))

private theorem ok_bn_p35_9 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨93039, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ } t_bn_p35_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_10 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p35_10 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 64⟩, uShiftU := ⟨31, 64⟩, a0L := ⟨0, 4000000⟩, a0U := ⟨137079, 4000000⟩ } t_bn_p35_10 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_11 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9497142], [0, 0, 0, 9209310], [0, 0, 0, 8921478], [0, 0, 0, 8633645], [0, 0, 0, 8835868]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p35_11 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 64⟩, uShiftU := ⟨32, 64⟩, a0L := ⟨0, 4000000⟩, a0U := ⟨137079, 4000000⟩ } t_bn_p35_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_12 : SlimCountTreeJ := .split 3 t_bn_p35_10 t_bn_p35_11

private theorem ok_bn_p35_12 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 4000000⟩, a0U := ⟨137079, 4000000⟩ } t_bn_p35_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 64⟩, uShiftU := ⟨31, 64⟩, a0L := ⟨0, 4000000⟩, a0U := ⟨137079, 4000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 64⟩, uShiftU := ⟨32, 64⟩, a0L := ⟨0, 4000000⟩, a0U := ⟨137079, 4000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_10 ok_bn_p35_11

private def t_bn_p35_13 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p35_13 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 64⟩, uShiftU := ⟨31, 64⟩, a0L := ⟨137079, 4000000⟩, a0U := ⟨274158, 4000000⟩ } t_bn_p35_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_14 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9812788], [0, 0, 0, 9524956], [0, 0, 0, 9237123], [0, 0, 0, 8949291], [0, 0, 0, 8661459]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 10128434], [0, 0, 0, 9840601], [0, 0, 0, 9552769], [0, 0, 0, 9264937], [0, 0, 0, 8977105]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p35_14 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 64⟩, uShiftU := ⟨32, 64⟩, a0L := ⟨137079, 4000000⟩, a0U := ⟨274158, 4000000⟩ } t_bn_p35_14 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_15 : SlimCountTreeJ := .split 3 t_bn_p35_13 t_bn_p35_14

private theorem ok_bn_p35_15 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 4000000⟩, a0U := ⟨274158, 4000000⟩ } t_bn_p35_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 64⟩, uShiftU := ⟨31, 64⟩, a0L := ⟨137079, 4000000⟩, a0U := ⟨274158, 4000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 64⟩, uShiftU := ⟨32, 64⟩, a0L := ⟨137079, 4000000⟩, a0U := ⟨274158, 4000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_13 ok_bn_p35_14

private def t_bn_p35_16 : SlimCountTreeJ := .split 4 t_bn_p35_12 t_bn_p35_15

private theorem ok_bn_p35_16 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ } t_bn_p35_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 4000000⟩, a0U := ⟨137079, 4000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 4000000⟩, a0U := ⟨274158, 4000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_12 ok_bn_p35_15

private def t_bn_p35_17 : SlimCountTreeJ := .split 1 t_bn_p35_9 t_bn_p35_16

private theorem ok_bn_p35_17 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ } t_bn_p35_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨93039, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_9 ok_bn_p35_16

private def t_bn_p35_18 : SlimCountTreeJ := .split 3 t_bn_p35_8 t_bn_p35_17

private theorem ok_bn_p35_18 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ } t_bn_p35_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_8 ok_bn_p35_17

private def t_bn_p35_19 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_19 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ } t_bn_p35_19 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_20 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p35_20 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨93039, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ } t_bn_p35_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_21 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 2125641], [0, 0, 2073554], [0, 0, 2021466], [0, 0, 1969378], [0, 0, 1917291]⟩)⟩, [], [4], 2, true⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 6, true⟩))) (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 510798], [0, 0, 548030], [0, 0, 585263], [0, 0, 622496], [0, 0, 659728]⟩)⟩, [], [4], 4, true⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 559241], [0, 0, 596474], [0, 0, 633706], [0, 0, 670939], [0, 0, 708172]⟩)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 533051], [0, 0, 570284], [0, 0, 607516], [0, 0, 644749], [0, 0, 681982]⟩)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p35_21 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨274158, 4000000⟩, a0U := ⟨411237, 4000000⟩ } t_bn_p35_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_22 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_22 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨411237, 4000000⟩, a0U := ⟨548316, 4000000⟩ } t_bn_p35_22 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_23 : SlimCountTreeJ := .split 4 t_bn_p35_21 t_bn_p35_22

private theorem ok_bn_p35_23 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ } t_bn_p35_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨274158, 4000000⟩, a0U := ⟨411237, 4000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨411237, 4000000⟩, a0U := ⟨548316, 4000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_21 ok_bn_p35_22

private def t_bn_p35_24 : SlimCountTreeJ := .split 1 t_bn_p35_20 t_bn_p35_23

private theorem ok_bn_p35_24 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ } t_bn_p35_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨93039, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_20 ok_bn_p35_23

private def t_bn_p35_25 : SlimCountTreeJ := .split 3 t_bn_p35_19 t_bn_p35_24

private theorem ok_bn_p35_25 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ } t_bn_p35_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_19 ok_bn_p35_24

private def t_bn_p35_26 : SlimCountTreeJ := .split 4 t_bn_p35_18 t_bn_p35_25

private theorem ok_bn_p35_26 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_18 ok_bn_p35_25

private def t_bn_p35_27 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_bn_p35_27 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ } t_bn_p35_27 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_28 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 10940623], [0, 0, 0, 10652790], [0, 0, 0, 10364958], [0, 0, 0, 10077126], [0, 0, 0, 9789294]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupled 11 ⟨[2842511, 0, 0], [2765585, 0, 0], [2688658, 0, 0], [2611732, 0, 0], [2534806, 0, 0]⟩)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7732384], [0, 0, 0, 7529155], [0, 0, 0, 7325926], [0, 0, 0, 7122698], [0, 0, 0, 6919469]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 7, true⟩)))) (.split 4 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupled 12 ⟨[2051133, 0, 0], [1996818, 0, 0], [1942503, 0, 0], [1888188, 0, 0], [1833872, 0, 0]⟩)⟩, [], [4], 4, true⟩))) (.split 2 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], (.coupled 11 ⟨[2989373, 0, 0], [2912447, 0, 0], [2835520, 0, 0], [2758594, 0, 0], [2681667, 0, 0]⟩)⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p35_28 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 64⟩, uShiftU := ⟨31, 64⟩, a0L := ⟨0, 4000000⟩, a0U := ⟨137079, 4000000⟩ } t_bn_p35_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_29 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6863805], [0, 0, 0, 6660576], [0, 0, 0, 6457347], [0, 0, 0, 6254119], [0, 0, 0, 6050890]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 6, true⟩)) (.split 2 (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9868550], [0, 0, 0, 9572265], [0, 0, 0, 9275980], [0, 0, 0, 8979695], [0, 0, 0, 9022228]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 6, true⟩)))) (.split 4 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupled 12 ⟨[1821183, 0, 0], [1766867, 0, 0], [1712552, 0, 0], [1658237, 0, 0], [1603922, 0, 0]⟩)⟩, [], [4], 4, true⟩))) (.split 2 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], (.coupled 11 ⟨[2663695, 0, 0], [2586769, 0, 0], [2509842, 0, 0], [2432916, 0, 0], [2355990, 0, 0]⟩)⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p35_29 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 64⟩, uShiftU := ⟨32, 64⟩, a0L := ⟨0, 4000000⟩, a0U := ⟨137079, 4000000⟩ } t_bn_p35_29 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_30 : SlimCountTreeJ := .split 3 t_bn_p35_28 t_bn_p35_29

private theorem ok_bn_p35_30 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 4000000⟩, a0U := ⟨137079, 4000000⟩ } t_bn_p35_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 64⟩, uShiftU := ⟨31, 64⟩, a0L := ⟨0, 4000000⟩, a0U := ⟨137079, 4000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 64⟩, uShiftU := ⟨32, 64⟩, a0L := ⟨0, 4000000⟩, a0U := ⟨137079, 4000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_28 ok_bn_p35_29

private def t_bn_p35_31 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5775711], [0, 0, 0, 5628162], [0, 0, 0, 5480613], [0, 0, 0, 5333064], [0, 0, 0, 5185514]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 6, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5937518], [0, 0, 0, 5789969], [0, 0, 0, 5642420], [0, 0, 0, 5494871], [0, 0, 0, 5347321]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)))) (.split 4 (.split 2 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩))) (.slim (.split 2 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 74081871998438427⟩), (false, ⟨false, 71612476265157146⟩), (false, ⟨false, 70995127331836825⟩), (false, ⟨false, 70840790098506745⟩), (false, ⟨false, 70802205790174225⟩), (false, ⟨false, 70782913636007965⟩), (false, ⟨false, 70773267558924835⟩), (true, ⟨false, 14779448922346061⟩), (true, ⟨false, 11084586691759545⟩), (true, ⟨false, 10160871134112916⟩), (true, ⟨false, 9929942244701258⟩), (true, ⟨false, 9915509189113029⟩), (true, ⟨false, 9908292661318914⟩)], [(false, ⟨false, 70770458044774401⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 8711588], [0, 0, 0, 8502391], [0, 0, 0, 8293194], [0, 0, 0, 8083997], [0, 0, 0, 7874800]⟩) (.active ⟨[0, 0, 48667, 0], [0, 0, 117071, 0], [0, 0, 185476, 0], [0, 0, 253880, 0], [0, 0, 322284, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p35_31 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 64⟩, uShiftU := ⟨31, 64⟩, a0L := ⟨137079, 4000000⟩, a0U := ⟨274158, 4000000⟩ } t_bn_p35_31 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_32 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 2 (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7197267], [0, 0, 0, 6988070], [0, 0, 0, 6778873], [0, 0, 0, 6569676], [0, 0, 0, 6360479]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 2 (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7426679], [0, 0, 0, 7217482], [0, 0, 0, 7008285], [0, 0, 0, 6799088], [0, 0, 0, 6589891]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)))) (.split 4 (.split 2 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))) (.split 2 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p35_32 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 64⟩, uShiftU := ⟨32, 64⟩, a0L := ⟨137079, 4000000⟩, a0U := ⟨274158, 4000000⟩ } t_bn_p35_32 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_33 : SlimCountTreeJ := .split 3 t_bn_p35_31 t_bn_p35_32

private theorem ok_bn_p35_33 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 4000000⟩, a0U := ⟨274158, 4000000⟩ } t_bn_p35_33 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 64⟩, uShiftU := ⟨31, 64⟩, a0L := ⟨137079, 4000000⟩, a0U := ⟨274158, 4000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 64⟩, uShiftU := ⟨32, 64⟩, a0L := ⟨137079, 4000000⟩, a0U := ⟨274158, 4000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_31 ok_bn_p35_32

private def t_bn_p35_34 : SlimCountTreeJ := .split 4 t_bn_p35_30 t_bn_p35_33

private theorem ok_bn_p35_34 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ } t_bn_p35_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 4000000⟩, a0U := ⟨137079, 4000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 4000000⟩, a0U := ⟨274158, 4000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_30 ok_bn_p35_33

private def t_bn_p35_35 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_35 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨279117, 1600000⟩, lamU := ⟨372156, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ } t_bn_p35_35 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_36 : SlimCountTreeJ := .split 1 t_bn_p35_34 t_bn_p35_35

private theorem ok_bn_p35_36 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ } t_bn_p35_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨279117, 1600000⟩, lamU := ⟨372156, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_34 ok_bn_p35_35

private def t_bn_p35_37 : SlimCountTreeJ := .split 3 t_bn_p35_27 t_bn_p35_36

private theorem ok_bn_p35_37 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ } t_bn_p35_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_27 ok_bn_p35_36

private def t_bn_p35_38 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p35_38 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ } t_bn_p35_38 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_39 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 2153177], [0, 0, 2101089], [0, 0, 2049002], [0, 0, 1996914], [0, 0, 1944827]⟩)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p35_39 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 64⟩, uShiftU := ⟨31, 64⟩, a0L := ⟨274158, 4000000⟩, a0U := ⟨411237, 4000000⟩ } t_bn_p35_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_40 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupled 11 ⟨[0, 0, 387147], [0, 0, 412577], [0, 0, 438008], [0, 0, 463438], [0, 0, 488869]⟩)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupled 12 ⟨[0, 0, 952439], [0, 0, 927320], [0, 0, 902201], [0, 0, 877081], [0, 0, 851962]⟩)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p35_40 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 64⟩, uShiftU := ⟨32, 64⟩, a0L := ⟨274158, 4000000⟩, a0U := ⟨411237, 4000000⟩ } t_bn_p35_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_41 : SlimCountTreeJ := .split 3 t_bn_p35_39 t_bn_p35_40

private theorem ok_bn_p35_41 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨274158, 4000000⟩, a0U := ⟨411237, 4000000⟩ } t_bn_p35_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 64⟩, uShiftU := ⟨31, 64⟩, a0L := ⟨274158, 4000000⟩, a0U := ⟨411237, 4000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 64⟩, uShiftU := ⟨32, 64⟩, a0L := ⟨274158, 4000000⟩, a0U := ⟨411237, 4000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_39 ok_bn_p35_40

private def t_bn_p35_42 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_42 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨411237, 4000000⟩, a0U := ⟨548316, 4000000⟩ } t_bn_p35_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_43 : SlimCountTreeJ := .split 4 t_bn_p35_41 t_bn_p35_42

private theorem ok_bn_p35_43 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ } t_bn_p35_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨274158, 4000000⟩, a0U := ⟨411237, 4000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨411237, 4000000⟩, a0U := ⟨548316, 4000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_41 ok_bn_p35_42

private def t_bn_p35_44 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_44 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨279117, 1600000⟩, lamU := ⟨372156, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ } t_bn_p35_44 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_45 : SlimCountTreeJ := .split 1 t_bn_p35_43 t_bn_p35_44

private theorem ok_bn_p35_45 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ } t_bn_p35_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨279117, 1600000⟩, lamU := ⟨372156, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_43 ok_bn_p35_44

private def t_bn_p35_46 : SlimCountTreeJ := .split 3 t_bn_p35_38 t_bn_p35_45

private theorem ok_bn_p35_46 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ } t_bn_p35_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_38 ok_bn_p35_45

private def t_bn_p35_47 : SlimCountTreeJ := .split 4 t_bn_p35_37 t_bn_p35_46

private theorem ok_bn_p35_47 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨137079, 2000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨137079, 2000000⟩, a0U := ⟨274158, 2000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_37 ok_bn_p35_46

private def t_bn_p35_48 : SlimCountTreeJ := .split 1 t_bn_p35_26 t_bn_p35_47

private theorem ok_bn_p35_48 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_48 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_26 ok_bn_p35_47

private def t_bn_p35_49 : SlimCountTreeJ := .split 3 t_bn_p35_7 t_bn_p35_48

private theorem ok_bn_p35_49 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_49 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_7 ok_bn_p35_48

private def t_bn_p35_50 : SlimCountTreeJ := .split 3 t_bn_p35_6 t_bn_p35_49

private theorem ok_bn_p35_50 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_6 ok_bn_p35_49

private def t_bn_p35_51 : SlimCountTreeJ := .split 3 t_bn_p35_5 t_bn_p35_50

private theorem ok_bn_p35_51 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_5 ok_bn_p35_50

private def t_bn_p35_52 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2188143], [0, 0, 0, 2855056], [0, 0, 0, 3788019], [0, 0, 0, 4720982], [0, 0, 0, 5653945]⟩) (.active ⟨[0, 0, 0, 1403800], [0, 0, 0, 736887], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5714195], [0, 0, 0, 6073399], [0, 0, 0, 7212270], [0, 0, 0, 8351141], [0, 0, 0, 9490012]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5107677], [0, 0, 0, 5722412], [0, 0, 0, 6337146], [0, 0, 0, 6951880], [0, 0, 0, 7566614]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward)) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 97801304977098500⟩), (false, ⟨false, 97693147125580373⟩), (false, ⟨false, 97639068199821309⟩), (true, ⟨false, 83065229965921217⟩), (true, ⟨false, 76143127468761115⟩), (true, ⟨false, 76034969617242988⟩), (true, ⟨false, 76007930154363456⟩)], [(false, ⟨false, 97618828211249862⟩)], (.normalized 17 (.active ⟨[0, 0, 0, 1496390], [0, 0, 0, 1865380], [0, 0, 0, 2422951], [0, 0, 0, 2980521], [0, 0, 0, 3538091]⟩) (.active ⟨[0, 0, 0, 2016805], [0, 0, 0, 1647814], [0, 0, 0, 1090244], [0, 0, 0, 532674], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p35_52 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_52 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_53 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩))

private theorem ok_bn_p35_53 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_53 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_54 : SlimCountTreeJ := .split 3 t_bn_p35_52 t_bn_p35_53

private theorem ok_bn_p35_54 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_54 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_52 ok_bn_p35_53

private def t_bn_p35_55 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.split 3 (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5706848], [0, 0, 0, 6114474], [0, 0, 0, 6522100], [0, 0, 0, 6929726], [0, 0, 0, 7337352]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupled 11 ⟨[0, 0, 1173360], [0, 0, 1032049], [0, 0, 890738], [0, 0, 786377], [0, 0, 888494]⟩)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3900393], [0, 0, 0, 4360332], [0, 0, 0, 4820271], [0, 0, 0, 5280210], [0, 0, 0, 5740149]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward) .leafJointInward))

private theorem ok_bn_p35_55 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_55 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_56 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4503201], [0, 0, 0, 5223893], [0, 0, 0, 5944585], [0, 0, 0, 6665276], [0, 0, 0, 7385968]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩)) .leafJointInward) .leafJointInward))

private theorem ok_bn_p35_56 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_57 : SlimCountTreeJ := .split 3 t_bn_p35_55 t_bn_p35_56

private theorem ok_bn_p35_57 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_57 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_55 ok_bn_p35_56

private def t_bn_p35_58 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_58 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨279117, 1600000⟩, lamU := ⟨372156, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_58 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_59 : SlimCountTreeJ := .split 1 t_bn_p35_57 t_bn_p35_58

private theorem ok_bn_p35_59 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨279117, 1600000⟩, lamU := ⟨372156, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_57 ok_bn_p35_58

private def t_bn_p35_60 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p35_60 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_60 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_61 : SlimCountTreeJ := .split 3 t_bn_p35_59 t_bn_p35_60

private theorem ok_bn_p35_61 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_59 ok_bn_p35_60

private def t_bn_p35_62 : SlimCountTreeJ := .split 1 t_bn_p35_54 t_bn_p35_61

private theorem ok_bn_p35_62 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_62 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_54 ok_bn_p35_61

private def t_bn_p35_63 : SlimCountTreeJ := .split 3 t_bn_p35_51 t_bn_p35_62

private theorem ok_bn_p35_63 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_63 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_51 ok_bn_p35_62

private def t_bn_p35_64 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_64 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 400000⟩, lamU := ⟨186078, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_64 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_65 : SlimCountTreeJ := .split 1 t_bn_p35_63 t_bn_p35_64

private theorem ok_bn_p35_65 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      spec_bn_p35.rootBoxShift t_bn_p35_65 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 400000⟩, lamU := ⟨186078, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_63 ok_bn_p35_64

private def t_bn_p35_66 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward)))))

private theorem ok_bn_p35_66 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_66 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_67 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p35_67 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨93039, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_67 = true := by
  prawitz_kernel_rfl

private def pc_bn_p35_68 : ProbSlabCache :=
  { n := 14, pL := ⟨70, 200⟩, pU := ⟨71, 200⟩,
    massTbl := [(⟨false, 2486770717266554⟩, ⟨false, 2770682316164486⟩), (⟨false, 19161628627619800⟩, ⟨false, 20886682075701512⟩), (⟨false, 68551097764701825⟩, ⟨false, 73103387264955320⟩), (⟨false, 150918695854071964⟩, ⟨false, 157453449493749864⟩), (⟨false, 228425390430291054⟩, ⟨false, 233152223288822838⟩), (⟨false, 251087009695654132⟩, ⟨false, 251445003419391782⟩), (⟨false, 202801046292642798⟩, ⟨false, 207588316776475635⟩), (⟨false, 124800643872394776⟩, ⟨false, 130576039788524616⟩), (⟨false, 58800303362953152⟩, ⟨false, 62884003657846371⟩), (⟨false, 21107801207214722⟩, ⟨false, 23073717104429992⟩), (⟨false, 5682869555788425⟩, ⟨false, 6349743854319866⟩), (⟨false, 1112729703230964⟩, ⟨false, 1270843731238172⟩), (⟨false, 149790536973350⟩, ⟨false, 174864156817714⟩), (⟨false, 12408683536256⟩, ⟨false, 14806625085350⟩), (⟨false, 477257059086⟩, ⟨false, 582098771351⟩)],
    cumHiTbl := [⟨false, 2770682316164486⟩, ⟨false, 23657364391865998⟩, ⟨false, 96760751656821318⟩, ⟨false, 254214201150571182⟩, ⟨false, 487366424439394020⟩, ⟨false, 738453434135050154⟩, ⟨false, 941254480427695955⟩, ⟨false, 1066055124300094163⟩, ⟨false, 1124855427663050318⟩, ⟨false, 1145963228870267042⟩, ⟨false, 1151646098426056468⟩, ⟨false, 1152758828129288160⟩, ⟨false, 1152908618666261692⟩, ⟨false, 1152921027349797962⟩, ⟨false, 1152921504606857050⟩],
    cdfMidTbl := [⟨⟨false, 2625164715843747⟩, ⟨false, 2625164715843749⟩⟩, ⟨⟨false, 22633176874436625⟩, ⟨false, 22633176874436655⟩⟩, ⟨⟨false, 93433729551465072⟩, ⟨false, 93433729551465193⟩⟩, ⟨⟨false, 247609450438893676⟩, ⟨false, 247609450438894161⟩⟩, ⟨⟨false, 478426576979821603⟩, ⟨false, 478426576979823089⟩⟩, ⟨⟨false, 729740977306237029⟩, ⟨false, 729740977306240517⟩⟩, ⟨⟨false, 934964898808308501⟩, ⟨false, 934964898808314992⟩⟩, ⟨⟨false, 1062649721452730973⟩, ⟨false, 1062649721452740896⟩⟩, ⟨⟨false, 1123472559266456961⟩, ⟨false, 1123472559266469887⟩⟩, ⟨⟨false, 1145547257160241497⟩, ⟨false, 1145547257160256425⟩⟩, ⟨⟨false, 1151556006973028218⟩, ⟨false, 1151556006973044147⟩⟩, ⟨⟨false, 1152745524310483938⟩, ⟨false, 1152745524310500231⟩⟩, ⟨⟨false, 1152907418079384711⟩, ⟨false, 1152907418079401186⟩⟩, ⟨⟨false, 1152920977343664489⟩, ⟨false, 1152920977343680992⟩⟩, ⟨⟨false, 1152921504606836979⟩, ⟨false, 1152921504606853483⟩⟩] }

private theorem pc_bn_p35_68_eq :
    pc_bn_p35_68 = buildProbSlabCache spec_bn_p35.n ⟨70, 200⟩ ⟨71, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p35_69 : ProbSlabCache :=
  { n := 14, pL := ⟨71, 200⟩, pU := ⟨72, 200⟩,
    massTbl := [(⟨false, 2230074519853062⟩, ⟨false, 2486770717266555⟩), (⟨false, 17561836843842858⟩, ⟨false, 19161628627619814⟩), (⟨false, 64210465960300387⟩, ⟨false, 68551097764701916⟩), (⟨false, 144473548410675848⟩, ⟨false, 150918695854072328⟩), (⟨false, 223482520197763827⟩, ⟨false, 228425390430292055⟩), (⟨false, 251417835222483930⟩, ⟨false, 251480271253817606⟩), (⟨false, 207588316776472632⟩, ⟨false, 212133798468974382⟩), (⟨false, 130576039788521184⟩, ⟨false, 136371727587199104⟩), (⟨false, 62884003657843368⟩, ⟨false, 67120459671824559⟩), (⟨false, 23073717104427990⟩, ⟨false, 25170172376935586⟩), (⟨false, 6349743854318865⟩, ⟨false, 7079110981013071⟩), (⟨false, 1270843731237808⟩, ⟨false, 1447999973389060⟩), (⟨false, 174864156817623⟩, ⟨false, 203624996257865⟩), (⟨false, 14806625085322⟩, ⟨false, 17621393906942⟩), (⟨false, 582098771350⟩, ⟨false, 708002433761⟩)],
    cumHiTbl := [⟨false, 2486770717266555⟩, ⟨false, 21648399344886369⟩, ⟨false, 90199497109588285⟩, ⟨false, 241118192963660613⟩, ⟨false, 469543583393952668⟩, ⟨false, 720988586813344450⟩, ⟨false, 928576903589820085⟩, ⟨false, 1059152943378344701⟩, ⟨false, 1122036947036191072⟩, ⟨false, 1145110664140621064⟩, ⟨false, 1151460407994940930⟩, ⟨false, 1152731251726179102⟩, ⟨false, 1152906115882996816⟩, ⟨false, 1152920922508082166⟩, ⟨false, 1152921504606853517⟩],
    cdfMidTbl := [⟨⟨false, 2355177197428906⟩, ⟨false, 2355177197428907⟩⟩, ⟨⟨false, 20701732641991818⟩, ⟨false, 20701732641991833⟩⟩, ⟨⟨false, 87056297956082144⟩, ⟨false, 87056297956082250⟩⟩, ⟨⟨false, 234740388849699604⟩, ⟨false, 234740388849700074⟩⟩, ⟨⟨false, 460720033767656534⟩, ⟨false, 460720033767658005⟩⟩, ⟨⟨false, 712199327333943320⟩, ⟨false, 712199327333946793⟩⟩, ⟨⟨false, 922091578189851941⟩, ⟨false, 922091578189858417⟩⟩, ⟨⟨false, 1055563915587939629⟩, ⟨false, 1055563915587949537⟩⟩, ⟨⟨false, 1120547286081852500⟩, ⟨false, 1120547286081865411⟩⟩, ⟨⟨false, 1144652660869476630⟩, ⟨false, 1144652660869491543⟩⟩, ⟨⟨false, 1151359020002998678⟩, ⟨false, 1151359020003014592⟩⟩, ⟨⟨false, 1152715948699275286⟩, ⟨false, 1152715948699291564⟩⟩, ⟨⟨false, 1152904704344768974⟩, ⟨false, 1152904704344785434⟩⟩, ⟨⟨false, 1152920862415589432⟩, ⟨false, 1152920862415605934⟩⟩, ⟨⟨false, 1152921504606842163⟩, ⟨false, 1152921504606858666⟩⟩] }

private theorem pc_bn_p35_69_eq :
    pc_bn_p35_69 = buildProbSlabCache spec_bn_p35.n ⟨71, 200⟩ ⟨72, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p35_70 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 23528894], [0, 0, 0, 21136279], [0, 0, 0, 18743664], [0, 0, 0, 16351050], [0, 0, 0, 13958435]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)))))

private theorem ok_bn_p35_70 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_68 spec_bn_p35 5
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨93039, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_70 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_71 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22967093], [0, 0, 0, 21332905], [0, 0, 0, 19698717], [0, 0, 0, 18064529], [0, 0, 0, 16430341]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16343157], [0, 0, 0, 15189311], [0, 0, 0, 14035465], [0, 0, 0, 12881619], [0, 0, 0, 11727774]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22937767], [0, 0, 0, 21313659], [0, 0, 0, 19689550], [0, 0, 0, 18065442], [0, 0, 0, 16441333]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 125321833464025005⟩), (false, ⟨false, 116370273930880362⟩), (false, ⟨false, 114132384047594201⟩), (false, ⟨false, 113013439105951120⟩), (false, ⟨false, 112733702870540350⟩), (false, ⟨false, 112663768811687657⟩), (true, ⟨false, 125321833464025005⟩), (true, ⟨false, 116370273930880362⟩), (true, ⟨false, 114132384047594201⟩), (true, ⟨false, 113013439105951120⟩), (true, ⟨false, 112733702870540350⟩), (true, ⟨false, 112663768811687657⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16807946], [0, 0, 0, 15661217], [0, 0, 0, 14514489], [0, 0, 0, 13367760], [0, 0, 0, 12221031]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8457240], [0, 0, 0, 7619519], [0, 0, 0, 6781798], [0, 0, 0, 5944077], [0, 0, 0, 5106356]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p35_71 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_68 spec_bn_p35 5
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨93039, 3200000⟩, lamU := ⟨186078, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_71 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_72 : SlimCountTreeJ := .split 1 t_bn_p35_70 t_bn_p35_71

private theorem ok_bn_p35_72 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_68 spec_bn_p35 5
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨93039, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨93039, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨93039, 3200000⟩, lamU := ⟨186078, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_70 ok_bn_p35_71

private def t_bn_p35_73 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12863242], [0, 0, 0, 12056467], [0, 0, 0, 11249693], [0, 0, 0, 10442918], [0, 0, 0, 9636144]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 23817727], [0, 0, 0, 21455330], [0, 0, 0, 19092932], [0, 0, 0, 16730535], [0, 0, 0, 14368137]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9074043], [0, 0, 0, 8507353], [0, 0, 0, 7940664], [0, 0, 0, 7373975], [0, 0, 0, 6807285]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16261895], [0, 0, 0, 14659764], [0, 0, 0, 13057632], [0, 0, 0, 11455500], [0, 0, 0, 9853368]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))))

private theorem ok_bn_p35_73 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_69 spec_bn_p35 5
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨93039, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_73 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_74 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 129643275997267247⟩), (false, ⟨false, 120383041997462443⟩), (false, ⟨false, 115752924997560041⟩), (false, ⟨false, 113437866497608840⟩), (false, ⟨false, 113148484185114940⟩), (false, ⟨false, 113003793028867990⟩), (false, ⟨false, 112931447450744515⟩), (false, ⟨false, 112895274661682777⟩), (true, ⟨false, 129643275997267247⟩), (true, ⟨false, 120383041997462443⟩), (true, ⟨false, 115752924997560041⟩), (true, ⟨false, 113437866497608840⟩), (true, ⟨false, 113148484185114940⟩), (true, ⟨false, 113003793028867990⟩), (true, ⟨false, 112931447450744515⟩), (true, ⟨false, 112895274661682777⟩)], [(false, ⟨false, 112867712338767327⟩), (true, ⟨false, 112867712338767327⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 23689730], [0, 0, 0, 22076180], [0, 0, 0, 20462631], [0, 0, 0, 18849082], [0, 0, 0, 17235533]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 129643275997267247⟩), (false, ⟨false, 120383041997462443⟩), (false, ⟨false, 115752924997560041⟩), (false, ⟨false, 114595395747584440⟩), (false, ⟨false, 114016631122596640⟩), (false, ⟨false, 113980458333534902⟩), (true, ⟨false, 129643275997267247⟩), (true, ⟨false, 120383041997462443⟩), (true, ⟨false, 115752924997560041⟩), (true, ⟨false, 114595395747584440⟩), (true, ⟨false, 114016631122596640⟩), (true, ⟨false, 113980458333534902⟩)], [(false, ⟨false, 113952631073199566⟩), (true, ⟨false, 113952631073199566⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 20402793], [0, 0, 0, 19601727], [0, 0, 0, 18800661], [0, 0, 0, 17999595], [0, 0, 0, 17198529]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p35_74 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_69 spec_bn_p35 5
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨93039, 3200000⟩, lamU := ⟨186078, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_74 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_75 : SlimCountTreeJ := .split 1 t_bn_p35_73 t_bn_p35_74

private theorem ok_bn_p35_75 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_69 spec_bn_p35 5
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨93039, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_75 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨93039, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨93039, 3200000⟩, lamU := ⟨186078, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_73 ok_bn_p35_74

private def t_bn_p35_76 : SlimCountTreeJ := .split 0 t_bn_p35_72 t_bn_p35_75

private theorem ok_bn_p35_76 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨93039, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_76 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨93039, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨93039, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_68_eq pc_bn_p35_69_eq ok_bn_p35_72 ok_bn_p35_75

private def t_bn_p35_77 : SlimCountTreeJ := .split 3 t_bn_p35_67 t_bn_p35_76

private theorem ok_bn_p35_77 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨93039, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_77 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨93039, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨93039, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_67 ok_bn_p35_76

private def t_bn_p35_78 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 30152367], [0, 0, 0, 28518179], [0, 0, 0, 26883991], [0, 0, 0, 25249803], [0, 0, 0, 23615615]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 30080068], [0, 0, 0, 28455959], [0, 0, 0, 26831851], [0, 0, 0, 25207743], [0, 0, 0, 23583634]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_78 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_68 spec_bn_p35 5
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨186078, 3200000⟩, lamU := ⟨279117, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_78 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_79 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) .leafJointInward) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 96880266097455451⟩), (false, ⟨false, 95218421062042413⟩), (false, ⟨false, 94387498544335894⟩), (false, ⟨false, 94179767914909264⟩), (false, ⟨false, 94127835257552606⟩), (true, ⟨false, 79768561699825782⟩), (true, ⟨false, 73121181558173633⟩), (true, ⟨false, 69797491487347559⟩), (true, ⟨false, 69589760857920929⟩), (true, ⟨false, 69485895543207614⟩), (true, ⟨false, 69433962885850956⟩), (true, ⟨false, 69407996557172627⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 26858718], [0, 0, 0, 25711989], [0, 0, 0, 24565260], [0, 0, 0, 23418531], [0, 0, 0, 22271802]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 99945908502508642⟩), (false, ⟨false, 98166991650751269⟩), (false, ⟨false, 97277533224872582⟩), (false, ⟨false, 96832804011933239⟩), (false, ⟨false, 96610439405463567⟩), (false, ⟨false, 96499257102228731⟩), (false, ⟨false, 96443665950611313⟩), (true, ⟨false, 85388008884353892⟩), (true, ⟨false, 78272341477324401⟩), (true, ⟨false, 76493424625567028⟩), (true, ⟨false, 75603966199688341⟩), (true, ⟨false, 75159236986748998⟩), (true, ⟨false, 75048054683514162⟩), (true, ⟨false, 74992463531896744⟩), (true, ⟨false, 74964667956088035⟩)], [(false, ⟨false, 96423674308440303⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 22241610], [0, 0, 0, 21087765], [0, 0, 0, 19933919], [0, 0, 0, 18780073], [0, 0, 0, 17626227]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩))))) .leafJointInward)

private theorem ok_bn_p35_79 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_68 spec_bn_p35 5
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨279117, 3200000⟩, lamU := ⟨372156, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_79 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_80 : SlimCountTreeJ := .split 1 t_bn_p35_78 t_bn_p35_79

private theorem ok_bn_p35_80 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_68 spec_bn_p35 5
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_80 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨186078, 3200000⟩, lamU := ⟨279117, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨279117, 3200000⟩, lamU := ⟨372156, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_78 ok_bn_p35_79

private def t_bn_p35_81 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 29996603], [0, 0, 0, 28383053], [0, 0, 0, 26769504], [0, 0, 0, 25155955], [0, 0, 0, 23542405]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 106217917911754123⟩), (false, ⟨false, 105215785313254197⟩), (false, ⟨false, 104714719014004234⟩), (false, ⟨false, 104464185864379253⟩), (false, ⟨false, 104338919289566762⟩), (false, ⟨false, 104276286002160517⟩), (false, ⟨false, 104244969358457394⟩), (true, ⟨false, 96204729455992823⟩), (true, ⟨false, 92196199061993122⟩), (true, ⟨false, 90191933864993271⟩), (true, ⟨false, 89189801266493346⟩), (true, ⟨false, 89064534691680855⟩), (true, ⟨false, 89001901404274609⟩), (true, ⟨false, 88970584760571486⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 30768679], [0, 0, 0, 29166547], [0, 0, 0, 27564415], [0, 0, 0, 25962283], [0, 0, 0, 24360151]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20904136], [0, 0, 0, 19772924], [0, 0, 0, 18641712], [0, 0, 0, 17510500], [0, 0, 0, 16379288]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward))))

private theorem ok_bn_p35_81 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_69 spec_bn_p35 5
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨186078, 3200000⟩, lamU := ⟨279117, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_81 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_82 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 0 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 96912738141098720⟩), (false, ⟨false, 95252922608413387⟩), (false, ⟨false, 95149184137620553⟩), (true, ⟨false, 79671145568895973⟩), (true, ⟨false, 73031883438154642⟩), (true, ⟨false, 71372067905469309⟩), (true, ⟨false, 70542160139126642⟩), (true, ⟨false, 70334683197540975⟩), (true, ⟨false, 70282813962144558⟩), (true, ⟨false, 70256879344446350⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 26748496], [0, 0, 0, 25609223], [0, 0, 0, 24469949], [0, 0, 0, 23330676], [0, 0, 0, 22191402]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21622674], [0, 0, 0, 20483401], [0, 0, 0, 19344127], [0, 0, 0, 18204854], [0, 0, 0, 17065580]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21548418], [0, 0, 0, 20417206], [0, 0, 0, 19285994], [0, 0, 0, 18154782], [0, 0, 0, 17023570]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))) .leafJointInward)

private theorem ok_bn_p35_82 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_69 spec_bn_p35 5
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨279117, 3200000⟩, lamU := ⟨372156, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_82 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_83 : SlimCountTreeJ := .split 1 t_bn_p35_81 t_bn_p35_82

private theorem ok_bn_p35_83 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_69 spec_bn_p35 5
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_83 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨186078, 3200000⟩, lamU := ⟨279117, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨279117, 3200000⟩, lamU := ⟨372156, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_81 ok_bn_p35_82

private def t_bn_p35_84 : SlimCountTreeJ := .split 0 t_bn_p35_80 t_bn_p35_83

private theorem ok_bn_p35_84 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_84 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_68_eq pc_bn_p35_69_eq ok_bn_p35_80 ok_bn_p35_83

private def t_bn_p35_85 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) .leafJointInward)) (.slim (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8641210], [0, 0, 0, 7803489], [0, 0, 0, 6965768], [0, 0, 0, 6128047], [0, 0, 0, 5290326]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 121000390930782764⟩), (false, ⟨false, 116678948397540522⟩), (false, ⟨false, 115598587764229961⟩), (false, ⟨false, 115058407447574681⟩), (false, ⟨false, 114788317289247041⟩), (false, ⟨false, 114653272210083221⟩), (false, ⟨false, 114585749670501311⟩), (false, ⟨false, 114551988400710356⟩), (true, ⟨false, 121000390930782764⟩), (true, ⟨false, 116678948397540522⟩), (true, ⟨false, 115598587764229961⟩), (true, ⟨false, 115058407447574681⟩), (true, ⟨false, 114788317289247041⟩), (true, ⟨false, 114653272210083221⟩), (true, ⟨false, 114585749670501311⟩), (true, ⟨false, 114551988400710356⟩)], [(false, ⟨false, 114524021606667213⟩), (true, ⟨false, 114524021606667213⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 8919882], [0, 0, 0, 8087328], [0, 0, 0, 7254774], [0, 0, 0, 6422221], [0, 0, 0, 5589667]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 24107810], [0, 0, 0, 20851024], [0, 0, 0, 17594238], [0, 0, 0, 14337452], [0, 0, 0, 11080666]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward))

private theorem ok_bn_p35_85 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_68 spec_bn_p35 5
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_85 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_86 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 94257776200775660⟩), (false, ⟨false, 86402961517377688⟩), (false, ⟨false, 84439257846528195⟩), (false, ⟨false, 84316526367100101⟩), (false, ⟨false, 84255160627386054⟩), (true, ⟨false, 106866902330159844⟩), (true, ⟨false, 102939494988460858⟩), (true, ⟨false, 100975791317611365⟩)], [(true, ⟨false, 100954217424743145⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 12350967], [0, 0, 0, 11529679], [0, 0, 0, 10708390], [0, 0, 0, 9887102], [0, 0, 0, 9065814]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16963733], [0, 0, 0, 14693399], [0, 0, 0, 12423064], [0, 0, 0, 10152729], [0, 0, 0, 7882394]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward))

private theorem ok_bn_p35_86 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_69 spec_bn_p35 5
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_86 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_87 : SlimCountTreeJ := .split 0 t_bn_p35_85 t_bn_p35_86

private theorem ok_bn_p35_87 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_87 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_68_eq pc_bn_p35_69_eq ok_bn_p35_85 ok_bn_p35_86

private def t_bn_p35_88 : SlimCountTreeJ := .split 3 t_bn_p35_84 t_bn_p35_87

private theorem ok_bn_p35_88 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_88 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_84 ok_bn_p35_87

private def t_bn_p35_89 : SlimCountTreeJ := .split 1 t_bn_p35_77 t_bn_p35_88

private theorem ok_bn_p35_89 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_89 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨93039, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 1600000⟩, lamU := ⟨186078, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_77 ok_bn_p35_88

private def t_bn_p35_90 : SlimCountTreeJ := .split 3 t_bn_p35_66 t_bn_p35_89

private theorem ok_bn_p35_90 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_90 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_66 ok_bn_p35_89

private def t_bn_p35_91 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) .leafJointInward))

private theorem ok_bn_p35_91 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_91 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_92 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p35_92 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_68 spec_bn_p35 5
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_92 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_93 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward)))) .leafJointInward) .leafJointInward)

private theorem ok_bn_p35_93 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_69 spec_bn_p35 5
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_93 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_94 : SlimCountTreeJ := .split 0 t_bn_p35_92 t_bn_p35_93

private theorem ok_bn_p35_94 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_94 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_68_eq pc_bn_p35_69_eq ok_bn_p35_92 ok_bn_p35_93

private def t_bn_p35_95 : SlimCountTreeJ := .split 3 t_bn_p35_91 t_bn_p35_94

private theorem ok_bn_p35_95 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_95 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_91 ok_bn_p35_94

private def t_bn_p35_96 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_96 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨279117, 1600000⟩, lamU := ⟨372156, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_96 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_97 : SlimCountTreeJ := .split 1 t_bn_p35_95 t_bn_p35_96

private theorem ok_bn_p35_97 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_97 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨279117, 1600000⟩, lamU := ⟨372156, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_95 ok_bn_p35_96

private def t_bn_p35_98 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p35_98 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_68 spec_bn_p35 5
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_98 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_99 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 1 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)) .leafJointInward) .leafJointInward) (.split 1 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward))) (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15816380], [0, 0, 0, 14989239], [0, 0, 0, 14162098], [0, 0, 0, 13334957], [0, 0, 0, 12507816]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 93841258869938512⟩), (false, ⟨false, 93648370304879426⟩), (false, ⟨false, 93600148163614654⟩), (true, ⟨false, 74069208982688914⟩), (true, ⟨false, 67896774900798171⟩), (true, ⟨false, 66353666380325485⟩), (true, ⟨false, 65967889250207313⟩), (true, ⟨false, 65775000685148227⟩), (true, ⟨false, 65678556402618684⟩), (true, ⟨false, 65654445331986298⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 22229407], [0, 0, 0, 21098195], [0, 0, 0, 19966983], [0, 0, 0, 18835771], [0, 0, 0, 17704559]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)) .leafJointInward))))

private theorem ok_bn_p35_99 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_69 spec_bn_p35 5
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨372156, 3200000⟩, lamU := ⟨465195, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_99 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_100 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_100 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_69 spec_bn_p35 5
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨465195, 3200000⟩, lamU := ⟨558234, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_100 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_101 : SlimCountTreeJ := .split 1 t_bn_p35_99 t_bn_p35_100

private theorem ok_bn_p35_101 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_69 spec_bn_p35 5
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_101 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨372156, 3200000⟩, lamU := ⟨465195, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨465195, 3200000⟩, lamU := ⟨558234, 3200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_99 ok_bn_p35_100

private def t_bn_p35_102 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_102 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_69 spec_bn_p35 5
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_102 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_103 : SlimCountTreeJ := .split 2 t_bn_p35_101 t_bn_p35_102

private theorem ok_bn_p35_103 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_69 spec_bn_p35 5
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_103 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_101 ok_bn_p35_102

private def t_bn_p35_104 : SlimCountTreeJ := .split 0 t_bn_p35_98 t_bn_p35_103

private theorem ok_bn_p35_104 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_104 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_68_eq pc_bn_p35_69_eq ok_bn_p35_98 ok_bn_p35_103

private def t_bn_p35_105 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 93696302006040155⟩), (false, ⟨false, 93308259924923571⟩), (false, ⟨false, 93259754664783998⟩), (false, ⟨false, 93235502034714211⟩), (true, ⟨false, 74504079574383985⟩), (true, ⟨false, 68295406276518653⟩), (true, ⟨false, 66743237952052320⟩), (true, ⟨false, 65967153789819153⟩), (true, ⟨false, 65918648529679580⟩), (true, ⟨false, 65894395899609793⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17881513], [0, 0, 0, 15582005], [0, 0, 0, 13282497], [0, 0, 0, 10982989], [0, 0, 0, 8683480]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 93783112881110667⟩), (false, ⟨false, 93589770050513863⟩), (false, ⟨false, 93565602196689262⟩), (true, ⟨false, 74243646949172450⟩), (true, ⟨false, 68056676370074745⟩), (true, ⟨false, 66509933725300319⟩), (true, ⟨false, 66123248064106712⟩), (true, ⟨false, 66026576648808310⟩), (true, ⟨false, 65978240941159109⟩), (true, ⟨false, 65954073087334509⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17795252], [0, 0, 0, 16655979], [0, 0, 0, 15516705], [0, 0, 0, 14377432], [0, 0, 0, 13238158]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12745912], [0, 0, 0, 11610745], [0, 0, 0, 10475578], [0, 0, 0, 9340410], [0, 0, 0, 8205243]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) .leafJointInward) .leafJointInward))

private theorem ok_bn_p35_105 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_105 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_106 : SlimCountTreeJ := .split 3 t_bn_p35_104 t_bn_p35_105

private theorem ok_bn_p35_106 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_106 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_104 ok_bn_p35_105

private def t_bn_p35_107 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_107 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨279117, 1600000⟩, lamU := ⟨372156, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_107 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_108 : SlimCountTreeJ := .split 1 t_bn_p35_106 t_bn_p35_107

private theorem ok_bn_p35_108 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_108 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨279117, 1600000⟩, lamU := ⟨372156, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_106 ok_bn_p35_107

private def t_bn_p35_109 : SlimCountTreeJ := .split 3 t_bn_p35_97 t_bn_p35_108

private theorem ok_bn_p35_109 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_109 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_97 ok_bn_p35_108

private def t_bn_p35_110 : SlimCountTreeJ := .split 1 t_bn_p35_90 t_bn_p35_109

private theorem ok_bn_p35_110 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_110 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_90 ok_bn_p35_109

private def t_bn_p35_111 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5512047], [0, 0, 0, 3842547], [0, 0, 0, 2173047], [0, 0, 0, 503546], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1371843], [0, 0, 0, 3041343], [0, 0, 0, 4710844]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3519531], [0, 0, 0, 3905952], [0, 0, 0, 2257632], [0, 0, 0, 609312], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1255563], [0, 0, 0, 2903882], [0, 0, 0, 4552202]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p35_111 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_111 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_112 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_bn_p35_112 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_112 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_113 : SlimCountTreeJ := .split 3 t_bn_p35_111 t_bn_p35_112

private theorem ok_bn_p35_113 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_113 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_111 ok_bn_p35_112

private def t_bn_p35_114 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4399081], [0, 0, 0, 3951072], [0, 0, 0, 5167370], [0, 0, 0, 6383667], [0, 0, 0, 7599964]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3360867], [0, 0, 0, 3004521], [0, 0, 0, 3935898], [0, 0, 0, 4867274], [0, 0, 0, 5798651]⟩) (.active ⟨[0, 0, 0, 106973], [0, 0, 0, 463320], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) .leafJointInward) .leafJointInward))

private theorem ok_bn_p35_114 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_114 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_115 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 93696302006040155⟩), (false, ⟨false, 93308259924923571⟩), (false, ⟨false, 93259754664783998⟩), (false, ⟨false, 93235502034714211⟩), (true, ⟨false, 74504079574383985⟩), (true, ⟨false, 68295406276518653⟩), (true, ⟨false, 66743237952052320⟩), (true, ⟨false, 65967153789819153⟩), (true, ⟨false, 65918648529679580⟩), (true, ⟨false, 65894395899609793⟩)], [], .fast⟩, [], [4, 6], 4, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward) .leafJointInward))

private theorem ok_bn_p35_115 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_115 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_116 : SlimCountTreeJ := .split 3 t_bn_p35_114 t_bn_p35_115

private theorem ok_bn_p35_116 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_116 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_114 ok_bn_p35_115

private def t_bn_p35_117 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_117 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨279117, 1600000⟩, lamU := ⟨372156, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_117 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_118 : SlimCountTreeJ := .split 1 t_bn_p35_116 t_bn_p35_117

private theorem ok_bn_p35_118 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_118 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨186078, 1600000⟩, lamU := ⟨279117, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨279117, 1600000⟩, lamU := ⟨372156, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_116 ok_bn_p35_117

private def t_bn_p35_119 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)

private theorem ok_bn_p35_119 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_119 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_120 : SlimCountTreeJ := .split 3 t_bn_p35_118 t_bn_p35_119

private theorem ok_bn_p35_120 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_120 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_118 ok_bn_p35_119

private def t_bn_p35_121 : SlimCountTreeJ := .split 1 t_bn_p35_113 t_bn_p35_120

private theorem ok_bn_p35_121 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_121 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_113 ok_bn_p35_120

private def t_bn_p35_122 : SlimCountTreeJ := .split 3 t_bn_p35_110 t_bn_p35_121

private theorem ok_bn_p35_122 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_122 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_110 ok_bn_p35_121

private def t_bn_p35_123 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_123 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 400000⟩, lamU := ⟨186078, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_123 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_124 : SlimCountTreeJ := .split 1 t_bn_p35_122 t_bn_p35_123

private theorem ok_bn_p35_124 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      spec_bn_p35.rootBoxShift t_bn_p35_124 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 400000⟩, lamU := ⟨186078, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_122 ok_bn_p35_123

private def t_bn_p35_125 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 2, true⟩))))

private theorem ok_bn_p35_125 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 6
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_125 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_126 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 50594740266560805⟩), (false, ⟨false, 47964736608430109⟩), (false, ⟨false, 47307235693897435⟩), (false, ⟨false, 46978485236631098⟩), (true, ⟨false, 31560043897568349⟩), (true, ⟨false, 26300036581306957⟩), (true, ⟨false, 24985034752241609⟩), (true, ⟨false, 24327533837708935⟩), (true, ⟨false, 23998783380442598⟩), (true, ⟨false, 23916595766126013⟩), (true, ⟨false, 23896048862546867⟩)], [(false, ⟨false, 46760174386102671⟩), (false, ⟨false, 46651018960838457⟩), (false, ⟨false, 46596441248206350⟩), (false, ⟨false, 46589619034127336⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) .leafJointInward))

private theorem ok_bn_p35_126 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 6
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_126 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_127 : SlimCountTreeJ := .split 1 t_bn_p35_125 t_bn_p35_126

private theorem ok_bn_p35_127 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 6
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_127 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨93039, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 800000⟩, lamU := ⟨186078, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_125 ok_bn_p35_126

private def t_bn_p35_128 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_128 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 6
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_128 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_129 : SlimCountTreeJ := .split 3 t_bn_p35_127 t_bn_p35_128

private theorem ok_bn_p35_129 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 6
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_129 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_127 ok_bn_p35_128

private def t_bn_p35_130 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_130 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 6
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 400000⟩, lamU := ⟨186078, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ } t_bn_p35_130 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_131 : SlimCountTreeJ := .split 1 t_bn_p35_129 t_bn_p35_130

private theorem ok_bn_p35_131 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 6
      spec_bn_p35.rootBoxShift t_bn_p35_131 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨93039, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨93039, 400000⟩, lamU := ⟨186078, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨137079, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_129 ok_bn_p35_130

private def t_bn_p35_132 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_132 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 7
      spec_bn_p35.rootBoxShift t_bn_p35_132 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_133 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_133 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 8
      spec_bn_p35.rootBoxShift t_bn_p35_133 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_134 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_134 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 9
      spec_bn_p35.rootBoxShift t_bn_p35_134 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_135 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_135 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 10
      spec_bn_p35.rootBoxShift t_bn_p35_135 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_136 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_136 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 11
      spec_bn_p35.rootBoxShift t_bn_p35_136 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_137 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_137 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 12
      spec_bn_p35.rootBoxShift t_bn_p35_137 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_138 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_138 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 13
      spec_bn_p35.rootBoxShift t_bn_p35_138 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_139 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_139 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 14
      spec_bn_p35.rootBoxShift t_bn_p35_139 = true := by
  prawitz_kernel_rfl

private def roots_bn_p35 : List SlimCountTreeJ :=
  [t_bn_p35_1, t_bn_p35_2, t_bn_p35_3, t_bn_p35_4, t_bn_p35_65, t_bn_p35_124, t_bn_p35_131, t_bn_p35_132, t_bn_p35_133, t_bn_p35_134, t_bn_p35_135, t_bn_p35_136, t_bn_p35_137, t_bn_p35_138, t_bn_p35_139]

private theorem roots_bn_p35_ok :
    checkJointCountForestFast spec_bn_p35 roots_bn_p35 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p35_eq rc0_bn_p35_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p35_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p35_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p35_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p35_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p35_65
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p35_124
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p35_131
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p35_132
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p35_133
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p35_134
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p35_135
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p35_136
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p35_137
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p35_138
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_bn_p35_139
    (by decide))))))))))))))))

theorem bn_p35_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p35 P H) :
    Real.sqrt (spec_bn_p35.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p35.n H - gaussianCDF (H / Real.sqrt (spec_bn_p35.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p35_ok

end BerryEsseen.Data.Finite12To14.N14

end
