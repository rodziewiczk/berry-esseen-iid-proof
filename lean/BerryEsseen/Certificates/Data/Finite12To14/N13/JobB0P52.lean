module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p52 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨52, 100⟩, pU := ⟨53, 100⟩,
    lamMax := ⟨55499, 500000⟩, d0 := ⟨16843, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨103349, 100000⟩,
    rNeg := ⟨9, 5⟩, rPos := ⟨8, 5⟩,
    outer0 := ⟨386139, 1000000⟩, outer1 := ⟨335457, 1000000⟩,
    hMinus := ⟨697251, 500000⟩, hPlus := ⟨697251, 500000⟩,
    dCap := ⟨12233, 20000⟩,
    bCharge := ⟨61663, 250000⟩, gCharge := ⟨10835423, 1000000⟩, hCharge := ⟨3288341, 1000000⟩,
    gapA := ⟨241493, 250000⟩, gapB := ⟨433793, 500000⟩,
    quads := [
    { a := ⟨false, 530451, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 37089, 500000⟩, ⟨true, 12157, 500000⟩)),
    useAlloc := false }

private def sqN_b0_p52 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_b0_p52_eq :
    sqN_b0_p52 = sqrtCheckedF (DInterval.ofNat spec_b0_p52.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p52 : ProbSlabCache :=
  { n := 13, pL := ⟨52, 100⟩, pU := ⟨53, 100⟩,
    massTbl := [(⟨false, 62961039978380⟩, ⟨false, 82781983043899⟩), (⟨false, 922982054151144⟩, ⟨false, 1165846261201583⟩), (⟨false, 6244857302554572⟩, ⟨false, 7578000697810218⟩), (⟨false, 25820934804179658⟩, ⟨false, 30101502771857374⟩), (⟨false, 72793060884123580⟩, ⟨false, 81524903340446995⟩), (⟨false, 147754425709476729⟩, ⟨false, 158973561513871533⟩), (⟨false, 222155590428432804⟩, ⟨false, 229628477742257880⟩), (⟨false, 248764184220778512⟩, ⟨false, 250515878568234708⟩), (⟨false, 202120899679382112⟩, ⟨false, 211872471767815716⟩), (⟨false, 121646837769998255⟩, ⟨false, 132733345197331450⟩), (⟨false, 52713629700332744⟩, ⟨false, 59871211025179268⟩), (⟨false, 15574481502370986⟩, ⟨false, 18413003003875272⟩), (⟨false, 2812059160150318⟩, ⟨false, 3460599855338249⟩), (⟨false, 234338263345860⟩, ⟨false, 300182966175004⟩)],
    cumHiTbl := [⟨false, 82781983043899⟩, ⟨false, 1248628244245482⟩, ⟨false, 8826628942055700⟩, ⟨false, 38928131713913074⟩, ⟨false, 120453035054360069⟩, ⟨false, 279426596568231602⟩, ⟨false, 509055074310489482⟩, ⟨false, 757819258531269710⟩, ⟨false, 959940158210653109⟩, ⟨false, 1081586995980652079⟩, ⟨false, 1134300625680985109⟩, ⟨false, 1149875107183356251⟩, ⟨false, 1152687166343506595⟩, ⟨false, 1152921504606852456⟩],
    cdfMidTbl := [⟨⟨false, 72246475467848⟩, ⟨false, 72246475467850⟩⟩, ⟨⟨false, 1110314254558515⟩, ⟨false, 1110314254558530⟩⟩, ⟨⟨false, 7994342684317671⟩, ⟨false, 7994342684317764⟩⟩, ⟨⟨false, 35892773689131183⟩, ⟨false, 35892773689131562⟩⟩, ⟨⟨false, 112980543570852353⟩, ⟨false, 112980543570854162⟩⟩, ⟨⟨false, 266344633125014840⟩, ⟨false, 266344633125017936⟩⟩, ⟨⟨false, 492354870362726624⟩, ⟨false, 492354870362731436⟩⟩, ⟨⟨false, 742155658888619228⟩, ⟨false, 742155658888625756⟩⟩, ⟨⟨false, 949227365166662120⟩, ⟨false, 949227365166669935⟩⟩, ⟨⟨false, 1076376658495284685⟩, ⟨false, 1076376658495293215⟩⟩, ⟨⟨false, 1132590030282675789⟩, ⟨false, 1132590030282684605⟩⟩, ⟨⟨false, 1149534730869305631⟩, ⟨false, 1149534730869314525⟩⟩, ⟨⟨false, 1152656123082632174⟩, ⟨false, 1152656123082641094⟩⟩, ⟨⟨false, 1152921504606842124⟩, ⟨false, 1152921504606851046⟩⟩] }

private theorem rc0_b0_p52_eq :
    rc0_b0_p52 = buildProbSlabCache spec_b0_p52.n
      spec_b0_p52.rootBoxShift.pL spec_b0_p52.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p52_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_1 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 0
      spec_b0_p52.rootBoxShift t_b0_p52_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_2 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 1
      spec_b0_p52.rootBoxShift t_b0_p52_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_3 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 2
      spec_b0_p52.rootBoxShift t_b0_p52_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_4 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 3
      spec_b0_p52.rootBoxShift t_b0_p52_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_5 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 4
      spec_b0_p52.rootBoxShift t_b0_p52_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_6 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 5
      spec_b0_p52.rootBoxShift t_b0_p52_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_7 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) .leafJointInward))))

private theorem ok_b0_p52_7 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 6
      spec_b0_p52.rootBoxShift t_b0_p52_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_8 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩))))) .leafJointInward))

private theorem ok_b0_p52_8 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 7
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨55499, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨16843, 500000⟩ } t_b0_p52_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_9 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩))))) .leafJointInward))

private theorem ok_b0_p52_9 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 7
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨55499, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨16843, 500000⟩ } t_b0_p52_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_10 : SlimCountTreeJ := .split 2 t_b0_p52_8 t_b0_p52_9

private theorem ok_b0_p52_10 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 7
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨55499, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨16843, 500000⟩ } t_b0_p52_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨55499, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨16843, 500000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨55499, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨16843, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p52_8 ok_b0_p52_9

private def t_b0_p52_11 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_b0_p52_11 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 7
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨55499, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨16843, 500000⟩ } t_b0_p52_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_12 : SlimCountTreeJ := .split 3 t_b0_p52_10 t_b0_p52_11

private theorem ok_b0_p52_12 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 7
      spec_b0_p52.rootBoxShift t_b0_p52_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨55499, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨16843, 500000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨55499, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨16843, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p52_10 ok_b0_p52_11

private def t_b0_p52_13 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p52_13 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 8
      spec_b0_p52.rootBoxShift t_b0_p52_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_14 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_14 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 9
      spec_b0_p52.rootBoxShift t_b0_p52_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_15 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_15 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 10
      spec_b0_p52.rootBoxShift t_b0_p52_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_16 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_16 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 11
      spec_b0_p52.rootBoxShift t_b0_p52_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_17 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_17 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 12
      spec_b0_p52.rootBoxShift t_b0_p52_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_18 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_18 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 13
      spec_b0_p52.rootBoxShift t_b0_p52_18 = true := by
  prawitz_kernel_rfl

private def roots_b0_p52 : List SlimCountTreeJ :=
  [t_b0_p52_1, t_b0_p52_2, t_b0_p52_3, t_b0_p52_4, t_b0_p52_5, t_b0_p52_6, t_b0_p52_7, t_b0_p52_12, t_b0_p52_13, t_b0_p52_14, t_b0_p52_15, t_b0_p52_16, t_b0_p52_17, t_b0_p52_18]

private theorem roots_b0_p52_ok :
    checkJointCountForestFast spec_b0_p52 roots_b0_p52 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p52_eq rc0_b0_p52_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p52_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p52_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p52_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p52_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p52_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p52_6
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p52_7
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p52_12
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p52_13
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p52_14
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p52_15
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p52_16
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p52_17
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p52_18
    (by decide)))))))))))))))

theorem b0_p52_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p52 P H) :
    Real.sqrt (spec_b0_p52.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p52.n H - gaussianCDF (H / Real.sqrt (spec_b0_p52.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p52_ok

end BerryEsseen.Data.Finite12To14.N13

end
