module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p38 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨38, 100⟩, pU := ⟨39, 100⟩,
    lamMax := ⟨212391, 500000⟩, d0 := ⟨1469, 12500⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨23, 10⟩,
    outer0 := ⟨428543, 1000000⟩, outer1 := ⟨13807, 25000⟩,
    hMinus := ⟨930559, 500000⟩, hPlus := ⟨1338509, 1000000⟩,
    dCap := ⟨233267, 200000⟩,
    bCharge := ⟨757, 40000⟩, gCharge := ⟨976359, 100000⟩, hCharge := ⟨108047, 40000⟩,
    gapA := ⟨65297, 125000⟩, gapB := ⟨194997, 200000⟩,
    quads := [
    { a := ⟨false, 114591, 125000⟩, fPlus := ⟨false, 40111, 250000⟩, fMinus := ⟨false, 672993, 1000000⟩, qBudget := ⟨124123, 200000⟩ },
    { a := ⟨false, 483631, 500000⟩, fPlus := ⟨false, 40111, 250000⟩, fMinus := ⟨false, 672993, 1000000⟩, qBudget := ⟨324617, 500000⟩ },
    { a := ⟨false, 229197, 250000⟩, fPlus := ⟨false, 160429, 1000000⟩, fMinus := ⟨false, 168259, 250000⟩, qBudget := ⟨620659, 1000000⟩ },
    { a := ⟨false, 483663, 500000⟩, fPlus := ⟨false, 160429, 1000000⟩, fMinus := ⟨false, 168259, 250000⟩, qBudget := ⟨2029, 3125⟩ },
    { a := ⟨false, 840773, 1000000⟩, fPlus := ⟨false, 158323, 1000000⟩, fMinus := ⟨false, 339413, 500000⟩, qBudget := ⟨125333, 200000⟩ },
    { a := ⟨false, 222041, 250000⟩, fPlus := ⟨false, 158323, 1000000⟩, fMinus := ⟨false, 339413, 500000⟩, qBudget := ⟨655559, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 67591, 500000⟩, ⟨false, 146677, 500000⟩)),
    useAlloc := false }

private def sqN_bn_p38 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_bn_p38_eq :
    sqN_bn_p38 = sqrtCheckedF (DInterval.ofNat spec_bn_p38.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p38 : ProbSlabCache :=
  { n := 14, pL := ⟨38, 100⟩, pU := ⟨39, 100⟩,
    massTbl := [(⟨false, 1138721262511278⟩, ⟨false, 1429826667639257⟩), (⟨false, 10192488677559958⟩, ⟨false, 12268835277162660⟩), (⟨false, 42357309504286049⟩, ⟨false, 48877456668696383⟩), (⟨false, 108323611191288948⟩, ⟨false, 119828603445836376⟩), (⟨false, 190454218037143060⟩, ⟨false, 201969178388547570⟩), (⟨false, 243531623063887158⟩, ⟨false, 247575121895639538⟩), (⟨false, 227609386258890636⟩, ⟨false, 233550818839959621⟩), (⟨false, 159431459499315432⟩, ⟨false, 170650715405309568⟩), (⟨false, 85501548844389678⟩, ⟨false, 95466486282069903⟩), (⟨false, 34936116732116600⟩, ⟨false, 40690633497275762⟩), (⟨false, 10706229321132345⟩, ⟨false, 13007661527817957⟩), (⟨false, 2386139086234540⟩, ⟨false, 3024135914067996⟩), (⟨false, 365618085793961⟩, ⟨false, 483365986264980⟩), (⟨false, 34475154491736⟩, ⟨false, 47544195370336⟩), (⟨false, 1509280957011⟩, ⟨false, 2171222036819⟩)],
    cumHiTbl := [⟨false, 1429826667639257⟩, ⟨false, 13698661944801917⟩, ⟨false, 62576118613498300⟩, ⟨false, 182404722059334676⟩, ⟨false, 384373900447882246⟩, ⟨false, 631949022343521784⟩, ⟨false, 859558408602415423⟩, ⟨false, 1018989868101734287⟩, ⟨false, 1104491416946126968⟩, ⟨false, 1139427533678245570⟩, ⟨false, 1150133762999378916⟩, ⟨false, 1152519902085614184⟩, ⟨false, 1152885520171408327⟩, ⟨false, 1152919995325900077⟩, ⟨false, 1152921504606857090⟩],
    cdfMidTbl := [⟨⟨false, 1276589772416509⟩, ⟨false, 1276589772416510⟩⟩, ⟨⟨false, 12464913143676635⟩, ⟨false, 12464913143676664⟩⟩, ⟨⟨false, 57991383447056246⟩, ⟨false, 57991383447056366⟩⟩, ⟨⟨false, 171992626157957974⟩, ⟨false, 171992626157958458⟩⟩, ⟨⟨false, 368250863101319567⟩, ⟨false, 368250863101321052⟩⟩, ⟨⟨false, 613972558136097529⟩, ⟨false, 613972558136101016⟩⟩, ⟨⟨false, 844711222985826565⟩, ⟨false, 844711222985833055⟩⟩, ⟨⟨false, 1009792544179127077⟩, ⟨false, 1009792544179136999⟩⟩, ⟨⟨false, 1100218186580742598⟩, ⟨false, 1100218186580755523⟩⟩, ⟨⟨false, 1137956801566782566⟩, ⟨false, 1137956801566797493⟩⟩, ⟨⟨false, 1149769294875420588⟩, ⟨false, 1149769294875436516⟩⟩, ⟨⟨false, 1152458317742427428⟩, ⟨false, 1152458317742444084⟩⟩, ⟨⟨false, 1152879160752101242⟩, ⟨false, 1152879160752118080⟩⟩, ⟨⟨false, 1152919692223952252⟩, ⟨false, 1152919692223969118⟩⟩, ⟨⟨false, 1152921504606839899⟩, ⟨false, 1152921504606856766⟩⟩] }

private theorem rc0_bn_p38_eq :
    rc0_bn_p38 = buildProbSlabCache spec_bn_p38.n
      spec_bn_p38.rootBoxShift.pL spec_bn_p38.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p38_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_1 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 0
      spec_bn_p38.rootBoxShift t_bn_p38_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_2 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 1
      spec_bn_p38.rootBoxShift t_bn_p38_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_3 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 2
      spec_bn_p38.rootBoxShift t_bn_p38_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_4 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 3
      spec_bn_p38.rootBoxShift t_bn_p38_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_5 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_6 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p38_6 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_7 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_8 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p38_8 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_9 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_bn_p38_9 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_10 : SlimCountTreeJ := .split 1 t_bn_p38_8 t_bn_p38_9

private theorem ok_bn_p38_10 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_8 ok_bn_p38_9

private def t_bn_p38_11 : SlimCountTreeJ := .split 3 t_bn_p38_7 t_bn_p38_10

private theorem ok_bn_p38_11 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_7 ok_bn_p38_10

private def t_bn_p38_12 : SlimCountTreeJ := .split 1 t_bn_p38_6 t_bn_p38_11

private theorem ok_bn_p38_12 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_6 ok_bn_p38_11

private def t_bn_p38_13 : SlimCountTreeJ := .split 3 t_bn_p38_5 t_bn_p38_12

private theorem ok_bn_p38_13 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_5 ok_bn_p38_12

private def t_bn_p38_14 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_14 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 1000000⟩, lamU := ⟨424782, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_14 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_15 : SlimCountTreeJ := .split 1 t_bn_p38_13 t_bn_p38_14

private theorem ok_bn_p38_15 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      spec_bn_p38.rootBoxShift t_bn_p38_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 1000000⟩, lamU := ⟨424782, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_13 ok_bn_p38_14

private def t_bn_p38_16 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))))

private theorem ok_bn_p38_16 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_17 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_17 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨212391, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_17 = true := by
  prawitz_kernel_rfl

private def pc_bn_p38_18 : ProbSlabCache :=
  { n := 14, pL := ⟨76, 200⟩, pU := ⟨77, 200⟩,
    massTbl := [(⟨false, 1276589772416509⟩, ⟨false, 1429826667639257⟩), (⟨false, 11188323371260126⟩, ⟨false, 12268835277162660⟩), (⟨false, 45526470303379611⟩, ⟨false, 48877456668696383⟩), (⟨false, 114001242710901728⟩, ⟨false, 119828603445836376⟩), (⟨false, 196258236943361593⟩, ⟨false, 201969178388547570⟩), (⟨false, 245721695034777962⟩, ⟨false, 247575121895639538⟩), (⟨false, 227609386258890636⟩, ⟨false, 230738664849732039⟩), (⟨false, 159431459499315432⟩, ⟨false, 165081321193303944⟩), (⟨false, 85501548844389678⟩, ⟨false, 90425642401618524⟩), (⟨false, 34936116732116600⟩, ⟨false, 37738614986041970⟩), (⟨false, 10706229321132345⟩, ⟨false, 11812493308639023⟩), (⟨false, 2386139086234540⟩, ⟨false, 2689022867007568⟩), (⟨false, 365618085793961⟩, ⟨false, 420843009673996⟩), (⟨false, 34475154491736⟩, ⟨false, 40531471851038⟩), (⟨false, 1509280957011⟩, ⟨false, 1812382887648⟩)],
    cumHiTbl := [⟨false, 1429826667639257⟩, ⟨false, 13698661944801917⟩, ⟨false, 62576118613498300⟩, ⟨false, 182404722059334676⟩, ⟨false, 384373900447882246⟩, ⟨false, 631949022343521784⟩, ⟨false, 859558408602415423⟩, ⟨false, 1018989868101734287⟩, ⟨false, 1104491416946126968⟩, ⟨false, 1139427533678245570⟩, ⟨false, 1150133762999378916⟩, ⟨false, 1152519902085614184⟩, ⟨false, 1152885520171408327⟩, ⟨false, 1152919995325900077⟩, ⟨false, 1152921504606857090⟩],
    cdfMidTbl := [⟨⟨false, 1351192440671283⟩, ⟨false, 1351192440671284⟩⟩, ⟨⟨false, 13068820812808481⟩, ⟨false, 13068820812808496⟩⟩, ⟨⟨false, 60247692942729285⟩, ⟨false, 60247692942729391⟩⟩, ⟨⟨false, 177144331580427841⟩, ⟨false, 177144331580428311⟩⟩, ⟨⟨false, 376270893146466948⟩, ⟨false, 376270893146468419⟩⟩, ⟨⟨false, 622962098973218634⟩, ⟨false, 622962098973222107⟩⟩, ⟨⟨false, 852175182929653212⟩, ⟨false, 852175182929659688⟩⟩, ⟨⟨false, 1014440547164862876⟩, ⟨false, 1014440547164872784⟩⟩, ⟨⟨false, 1102389031525140417⟩, ⟨false, 1102389031525153328⟩⟩, ⟨⟨false, 1138707838831812307⟩, ⟨false, 1138707838831829222⟩⟩, ⟨⟨false, 1149956376317481791⟩, ⟨false, 1149956376317499707⟩⟩, ⟨⟨false, 1152490091790882539⟩, ⟨false, 1152490091790900819⟩⟩, ⟨⟨false, 1152882458660751240⟩, ⟨false, 1152882458660769611⟩⟩, ⟨⟨false, 1152919850209234508⟩, ⟨false, 1152919850209252921⟩⟩, ⟨⟨false, 1152921504606839465⟩, ⟨false, 1152921504606857879⟩⟩] }

private theorem pc_bn_p38_18_eq :
    pc_bn_p38_18 = buildProbSlabCache spec_bn_p38.n ⟨76, 200⟩ ⟨77, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p38_19 : ProbSlabCache :=
  { n := 14, pL := ⟨77, 200⟩, pU := ⟨78, 200⟩,
    massTbl := [(⟨false, 1138721262511278⟩, ⟨false, 1276589772416510⟩), (⟨false, 10192488677559958⟩, ⟨false, 11188323371260154⟩), (⟨false, 42357309504286049⟩, ⟨false, 45526470303379702⟩), (⟨false, 108323611191288948⟩, ⟨false, 114001242710902092⟩), (⟨false, 190454218037143060⟩, ⟨false, 196258236943362594⟩), (⟨false, 243531623063887158⟩, ⟨false, 245721695034779964⟩), (⟨false, 230738664849729036⟩, ⟨false, 233550818839959621⟩), (⟨false, 165081321193300512⟩, ⟨false, 170650715405309568⟩), (⟨false, 90425642401615521⟩, ⟨false, 95466486282069903⟩), (⟨false, 37738614986039968⟩, ⟨false, 40690633497275762⟩), (⟨false, 11812493308638022⟩, ⟨false, 13007661527817957⟩), (⟨false, 2689022867006840⟩, ⟨false, 3024135914067996⟩), (⟨false, 420843009673814⟩, ⟨false, 483365986264980⟩), (⟨false, 40531471851010⟩, ⟨false, 47544195370336⟩), (⟨false, 1812382887647⟩, ⟨false, 2171222036819⟩)],
    cumHiTbl := [⟨false, 1276589772416510⟩, ⟨false, 12464913143676664⟩, ⟨false, 57991383447056366⟩, ⟨false, 171992626157958458⟩, ⟨false, 368250863101321052⟩, ⟨false, 613972558136101016⟩, ⟨false, 844711222985833055⟩, ⟨false, 1009792544179136999⟩, ⟨false, 1100218186580755523⟩, ⟨false, 1137956801566797493⟩, ⟨false, 1149769294875436516⟩, ⟨false, 1152458317742444084⟩, ⟨false, 1152879160752118080⟩, ⟨false, 1152919692223969118⟩, ⟨false, 1152921504606856766⟩],
    cdfMidTbl := [⟨⟨false, 1205827106359842⟩, ⟨false, 1205827106359844⟩⟩, ⟨⟨false, 11886010048404150⟩, ⟨false, 11886010048404180⟩⟩, ⟨⟨false, 55805537861096591⟩, ⟨false, 55805537861096712⟩⟩, ⟨⟨false, 166948832734032371⟩, ⟨false, 166948832734032856⟩⟩, ⟨⟨false, 360315483507864907⟩, ⟨false, 360315483507866393⟩⟩, ⟨⟨false, 604983490609448973⟩, ⟨false, 604983490609452461⟩⟩, ⟨⟨false, 837168436124217219⟩, ⟨false, 837168436124223710⟩⟩, ⟨⟨false, 1005045597895827939⟩, ⟨false, 1005045597895837862⟩⟩, ⟨⟨false, 1097977598162254260⟩, ⟨false, 1097977598162267186⟩⟩, ⟨⟨false, 1137173407798433456⟩, ⟨false, 1137173407798448384⟩⟩, ⟨⟨false, 1149572082275184018⟩, ⟨false, 1149572082275199947⟩⟩, ⟨⟨false, 1152424467498035546⟩, ⟨false, 1152424467498051839⟩⟩, ⟨⟨false, 1152875610058792616⟩, ⟨false, 1152875610058809091⟩⟩, ⟨⟨false, 1152919520323732864⟩, ⟨false, 1152919520323749367⟩⟩, ⟨⟨false, 1152921504606842409⟩, ⟨false, 1152921504606858913⟩⟩] }

private theorem pc_bn_p38_19_eq :
    pc_bn_p38_19 = buildProbSlabCache spec_bn_p38.n ⟨77, 200⟩ ⟨78, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p38_20 : SlimCountTreeJ :=
  (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))) (.split 1 (.leafRhoFloor ⟨10490672, 1000000000⟩ ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))))))

private theorem ok_bn_p38_20 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨212391, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_21 : SlimCountTreeJ :=
  (.split 3 (.split 1 .leafRhoVarEmpty (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)))) (.split 1 .leafRhoVarEmpty (.slim (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩)))))

private theorem ok_bn_p38_21 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨212391, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_22 : SlimCountTreeJ := .split 0 t_bn_p38_20 t_bn_p38_21

private theorem ok_bn_p38_22 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨212391, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_22 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨212391, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨212391, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_20 ok_bn_p38_21

private def t_bn_p38_23 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))))))

private theorem ok_bn_p38_23 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨212391, 8000000⟩, lamU := ⟨424782, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_24 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))))

private theorem ok_bn_p38_24 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨212391, 8000000⟩, lamU := ⟨424782, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_24 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_25 : SlimCountTreeJ := .split 3 t_bn_p38_23 t_bn_p38_24

private theorem ok_bn_p38_25 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨212391, 8000000⟩, lamU := ⟨424782, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨212391, 8000000⟩, lamU := ⟨424782, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨212391, 8000000⟩, lamU := ⟨424782, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_23 ok_bn_p38_24

private def t_bn_p38_26 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))))))

private theorem ok_bn_p38_26 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨212391, 8000000⟩, lamU := ⟨424782, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_26 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_27 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))

private theorem ok_bn_p38_27 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨212391, 8000000⟩, lamU := ⟨424782, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_27 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_28 : SlimCountTreeJ := .split 3 t_bn_p38_26 t_bn_p38_27

private theorem ok_bn_p38_28 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨212391, 8000000⟩, lamU := ⟨424782, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨212391, 8000000⟩, lamU := ⟨424782, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨212391, 8000000⟩, lamU := ⟨424782, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_26 ok_bn_p38_27

private def t_bn_p38_29 : SlimCountTreeJ := .split 0 t_bn_p38_25 t_bn_p38_28

private theorem ok_bn_p38_29 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 8000000⟩, lamU := ⟨424782, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_29 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨212391, 8000000⟩, lamU := ⟨424782, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨212391, 8000000⟩, lamU := ⟨424782, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_25 ok_bn_p38_28

private def t_bn_p38_30 : SlimCountTreeJ := .split 1 t_bn_p38_22 t_bn_p38_29

private theorem ok_bn_p38_30 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨212391, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨212391, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 8000000⟩, lamU := ⟨424782, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_22 ok_bn_p38_29

private def t_bn_p38_31 : SlimCountTreeJ := .split 3 t_bn_p38_17 t_bn_p38_30

private theorem ok_bn_p38_31 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨212391, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨212391, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨212391, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_17 ok_bn_p38_30

private def t_bn_p38_32 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p38_32 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_32 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_33 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_33 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 16000000⟩, lamU := ⟨1061955, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_34 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))))

private theorem ok_bn_p38_34 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 16000000⟩, lamU := ⟨1274346, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_35 : SlimCountTreeJ := .split 1 t_bn_p38_33 t_bn_p38_34

private theorem ok_bn_p38_35 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 16000000⟩, lamU := ⟨1061955, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 16000000⟩, lamU := ⟨1274346, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_33 ok_bn_p38_34

private def t_bn_p38_36 : SlimCountTreeJ := .split 3 t_bn_p38_32 t_bn_p38_35

private theorem ok_bn_p38_36 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_32 ok_bn_p38_35

private def t_bn_p38_37 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p38_37 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_38 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_38 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 16000000⟩, lamU := ⟨1061955, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_38 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_39 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))))

private theorem ok_bn_p38_39 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 16000000⟩, lamU := ⟨1274346, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_40 : SlimCountTreeJ := .split 1 t_bn_p38_38 t_bn_p38_39

private theorem ok_bn_p38_40 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_40 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 16000000⟩, lamU := ⟨1061955, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 16000000⟩, lamU := ⟨1274346, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_38 ok_bn_p38_39

private def t_bn_p38_41 : SlimCountTreeJ := .split 3 t_bn_p38_37 t_bn_p38_40

private theorem ok_bn_p38_41 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_37 ok_bn_p38_40

private def t_bn_p38_42 : SlimCountTreeJ := .split 0 t_bn_p38_36 t_bn_p38_41

private theorem ok_bn_p38_42 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_42 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_36 ok_bn_p38_41

private def t_bn_p38_43 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_43 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_43 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_44 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p38_44 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_44 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_45 : SlimCountTreeJ := .split 3 t_bn_p38_43 t_bn_p38_44

private theorem ok_bn_p38_45 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_43 ok_bn_p38_44

private def t_bn_p38_46 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p38_46 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 16000000⟩, lamU := ⟨1486737, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_46 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_47 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_47 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 16000000⟩, lamU := ⟨1699128, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_47 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_48 : SlimCountTreeJ := .split 1 t_bn_p38_46 t_bn_p38_47

private theorem ok_bn_p38_48 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_48 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 16000000⟩, lamU := ⟨1486737, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 16000000⟩, lamU := ⟨1699128, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_46 ok_bn_p38_47

private def t_bn_p38_49 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p38_49 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 16000000⟩, lamU := ⟨1486737, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_50 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p38_50 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 16000000⟩, lamU := ⟨1699128, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_50 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_51 : SlimCountTreeJ := .split 1 t_bn_p38_49 t_bn_p38_50

private theorem ok_bn_p38_51 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 16000000⟩, lamU := ⟨1486737, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 16000000⟩, lamU := ⟨1699128, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_49 ok_bn_p38_50

private def t_bn_p38_52 : SlimCountTreeJ := .split 3 t_bn_p38_48 t_bn_p38_51

private theorem ok_bn_p38_52 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_48 ok_bn_p38_51

private def t_bn_p38_53 : SlimCountTreeJ := .split 2 t_bn_p38_45 t_bn_p38_52

private theorem ok_bn_p38_53 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_53 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_45 ok_bn_p38_52

private def t_bn_p38_54 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p38_54 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_54 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_55 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_55 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_55 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_56 : SlimCountTreeJ := .split 3 t_bn_p38_54 t_bn_p38_55

private theorem ok_bn_p38_56 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_54 ok_bn_p38_55

private def t_bn_p38_57 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_bn_p38_57 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_57 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_58 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p38_58 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 16000000⟩, lamU := ⟨1486737, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_58 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_59 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p38_59 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 16000000⟩, lamU := ⟨1699128, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_59 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_60 : SlimCountTreeJ := .split 1 t_bn_p38_58 t_bn_p38_59

private theorem ok_bn_p38_60 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_60 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 16000000⟩, lamU := ⟨1486737, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 16000000⟩, lamU := ⟨1699128, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_58 ok_bn_p38_59

private def t_bn_p38_61 : SlimCountTreeJ := .split 3 t_bn_p38_57 t_bn_p38_60

private theorem ok_bn_p38_61 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_57 ok_bn_p38_60

private def t_bn_p38_62 : SlimCountTreeJ := .split 2 t_bn_p38_56 t_bn_p38_61

private theorem ok_bn_p38_62 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_62 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_56 ok_bn_p38_61

private def t_bn_p38_63 : SlimCountTreeJ := .split 0 t_bn_p38_53 t_bn_p38_62

private theorem ok_bn_p38_63 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_63 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_53 ok_bn_p38_62

private def t_bn_p38_64 : SlimCountTreeJ := .split 1 t_bn_p38_42 t_bn_p38_63

private theorem ok_bn_p38_64 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_64 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_42 ok_bn_p38_63

private def t_bn_p38_65 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p38_65 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 16000000⟩, lamU := ⟨1061955, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_65 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_66 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p38_66 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 16000000⟩, lamU := ⟨1274346, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_66 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_67 : SlimCountTreeJ := .split 1 t_bn_p38_65 t_bn_p38_66

private theorem ok_bn_p38_67 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_67 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 16000000⟩, lamU := ⟨1061955, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 16000000⟩, lamU := ⟨1274346, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_65 ok_bn_p38_66

private def t_bn_p38_68 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p38_68 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_68 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_69 : SlimCountTreeJ := .split 3 t_bn_p38_67 t_bn_p38_68

private theorem ok_bn_p38_69 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_69 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_67 ok_bn_p38_68

private def t_bn_p38_70 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p38_70 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 16000000⟩, lamU := ⟨1061955, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_70 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_71 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p38_71 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 16000000⟩, lamU := ⟨1274346, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_71 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_72 : SlimCountTreeJ := .split 1 t_bn_p38_70 t_bn_p38_71

private theorem ok_bn_p38_72 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 16000000⟩, lamU := ⟨1061955, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 16000000⟩, lamU := ⟨1274346, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_70 ok_bn_p38_71

private def t_bn_p38_73 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p38_73 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_73 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_74 : SlimCountTreeJ := .split 3 t_bn_p38_72 t_bn_p38_73

private theorem ok_bn_p38_74 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_72 ok_bn_p38_73

private def t_bn_p38_75 : SlimCountTreeJ := .split 0 t_bn_p38_69 t_bn_p38_74

private theorem ok_bn_p38_75 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_75 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_69 ok_bn_p38_74

private def t_bn_p38_76 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p38_76 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_76 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_77 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p38_77 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_77 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_78 : SlimCountTreeJ := .split 2 t_bn_p38_76 t_bn_p38_77

private theorem ok_bn_p38_78 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_78 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_76 ok_bn_p38_77

private def t_bn_p38_79 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_79 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_79 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_80 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p38_80 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_80 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_81 : SlimCountTreeJ := .split 2 t_bn_p38_79 t_bn_p38_80

private theorem ok_bn_p38_81 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_81 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_79 ok_bn_p38_80

private def t_bn_p38_82 : SlimCountTreeJ := .split 0 t_bn_p38_78 t_bn_p38_81

private theorem ok_bn_p38_82 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_82 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_78 ok_bn_p38_81

private def t_bn_p38_83 : SlimCountTreeJ := .split 1 t_bn_p38_75 t_bn_p38_82

private theorem ok_bn_p38_83 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_83 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_75 ok_bn_p38_82

private def t_bn_p38_84 : SlimCountTreeJ := .split 3 t_bn_p38_64 t_bn_p38_83

private theorem ok_bn_p38_84 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_84 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_64 ok_bn_p38_83

private def t_bn_p38_85 : SlimCountTreeJ := .split 1 t_bn_p38_31 t_bn_p38_84

private theorem ok_bn_p38_85 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_85 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨212391, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_31 ok_bn_p38_84

private def t_bn_p38_86 : SlimCountTreeJ := .split 3 t_bn_p38_16 t_bn_p38_85

private theorem ok_bn_p38_86 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_86 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_16 ok_bn_p38_85

private def t_bn_p38_87 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p38_87 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_87 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_88 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))) .leafJointInward)

private theorem ok_bn_p38_88 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_88 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_89 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_89 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_89 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_90 : SlimCountTreeJ := .split 0 t_bn_p38_88 t_bn_p38_89

private theorem ok_bn_p38_90 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_90 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_88 ok_bn_p38_89

private def t_bn_p38_91 : SlimCountTreeJ := .split 1 t_bn_p38_87 t_bn_p38_90

private theorem ok_bn_p38_91 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_91 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_87 ok_bn_p38_90

private def t_bn_p38_92 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_bn_p38_92 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_92 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_93 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))

private theorem ok_bn_p38_93 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_93 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_94 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))))

private theorem ok_bn_p38_94 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_94 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_95 : SlimCountTreeJ := .split 1 t_bn_p38_93 t_bn_p38_94

private theorem ok_bn_p38_95 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_95 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_93 ok_bn_p38_94

private def t_bn_p38_96 : SlimCountTreeJ := .split 3 t_bn_p38_92 t_bn_p38_95

private theorem ok_bn_p38_96 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_96 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_92 ok_bn_p38_95

private def t_bn_p38_97 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_97 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_97 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_98 : SlimCountTreeJ := .split 2 t_bn_p38_96 t_bn_p38_97

private theorem ok_bn_p38_98 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_98 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_96 ok_bn_p38_97

private def t_bn_p38_99 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p38_99 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_99 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_100 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))

private theorem ok_bn_p38_100 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_100 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_101 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_bn_p38_101 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_101 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_102 : SlimCountTreeJ := .split 1 t_bn_p38_100 t_bn_p38_101

private theorem ok_bn_p38_102 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_102 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_100 ok_bn_p38_101

private def t_bn_p38_103 : SlimCountTreeJ := .split 3 t_bn_p38_99 t_bn_p38_102

private theorem ok_bn_p38_103 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_103 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_99 ok_bn_p38_102

private def t_bn_p38_104 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p38_104 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_104 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_105 : SlimCountTreeJ := .split 2 t_bn_p38_103 t_bn_p38_104

private theorem ok_bn_p38_105 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_105 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_103 ok_bn_p38_104

private def t_bn_p38_106 : SlimCountTreeJ := .split 0 t_bn_p38_98 t_bn_p38_105

private theorem ok_bn_p38_106 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_106 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_98 ok_bn_p38_105

private def t_bn_p38_107 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))

private theorem ok_bn_p38_107 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_107 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_108 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p38_108 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_108 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_109 : SlimCountTreeJ := .split 1 t_bn_p38_107 t_bn_p38_108

private theorem ok_bn_p38_109 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_109 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_107 ok_bn_p38_108

private def pc_bn_p38_110 : ProbSlabCache :=
  { n := 14, pL := ⟨152, 400⟩, pU := ⟨153, 400⟩,
    massTbl := [(⟨false, 1351192440671283⟩, ⟨false, 1429826667639257⟩), (⟨false, 11717628372137198⟩, ⟨false, 12268835277162660⟩), (⟨false, 47178872129920804⟩, ⟨false, 48877456668696383⟩), (⟨false, 116896638637698556⟩, ⟨false, 119828603445836376⟩), (⟨false, 199126561566039107⟩, ⟨false, 201969178388547570⟩), (⟨false, 246691205826751686⟩, ⟨false, 247575121895639538⟩), (⟨false, 227609386258890636⟩, ⟨false, 229213083956437581⟩), (⟨false, 159431459499315432⟩, ⟨false, 162265364235213096⟩), (⟨false, 85501548844389678⟩, ⟨false, 87948484360280544⟩), (⟨false, 34936116732116600⟩, ⟨false, 36318807306675894⟩), (⟨false, 10706229321132345⟩, ⟨false, 11248537485670485⟩), (⟨false, 2386139086234540⟩, ⟨false, 2533715473401112⟩), (⟨false, 365618085793961⟩, ⟨false, 392366869868792⟩), (⟨false, 34475154491736⟩, ⟨false, 37391548483310⟩), (⟨false, 1509280957011⟩, ⟨false, 1654397604958⟩)],
    cumHiTbl := [⟨false, 1429826667639257⟩, ⟨false, 13698661944801917⟩, ⟨false, 62576118613498300⟩, ⟨false, 182404722059334676⟩, ⟨false, 384373900447882246⟩, ⟨false, 631949022343521784⟩, ⟨false, 859558408602415423⟩, ⟨false, 1018989868101734287⟩, ⟨false, 1104491416946126968⟩, ⟨false, 1139427533678245570⟩, ⟨false, 1150133762999378916⟩, ⟨false, 1152519902085614184⟩, ⟨false, 1152885520171408327⟩, ⟨false, 1152919995325900077⟩, ⟨false, 1152921504606857090⟩],
    cdfMidTbl := [⟨⟨false, 1389993300430365⟩, ⟨false, 1389993300430366⟩⟩, ⟨⟨false, 13380440558688253⟩, ⟨false, 13380440558688282⟩⟩, ⟨⟨false, 61402787406155427⟩, ⟨false, 61402787406155547⟩⟩, ⟨⟨false, 179760894787791731⟩, ⟨false, 179760894787792215⟩⟩, ⟨⟨false, 380312132295563882⟩, ⟨false, 380312132295565367⟩⟩, ⟨⟨false, 627456081547565684⟩, ⟨false, 627456081547569171⟩⟩, ⟨⟨false, 855877004341081136⟩, ⟨false, 855877004341087626⟩⟩, ⟨⟨false, 1016727524288028824⟩, ⟨false, 1016727524288038746⟩⟩, ⟨⟨false, 1103448701077609157⟩, ⟨false, 1103448701077622082⟩⟩, ⟨⟨false, 1139071541375011515⟩, ⟨false, 1139071541375026442⟩⟩, ⟨⟨false, 1150046254799968797⟩, ⟨false, 1150046254799984725⟩⟩, ⟨⟨false, 1152505235585725929⟩, ⟨false, 1152505235585742221⟩⟩, ⟨⟨false, 1152884017979491523⟩, ⟨false, 1152884017979507906⟩⟩, ⟨⟨false, 1152919924313632459⟩, ⟨false, 1152919924313648870⟩⟩, ⟨⟨false, 1152921504606837796⟩, ⟨false, 1152921504606854208⟩⟩] }

private theorem pc_bn_p38_110_eq :
    pc_bn_p38_110 = buildProbSlabCache spec_bn_p38.n ⟨152, 400⟩ ⟨153, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p38_111 : ProbSlabCache :=
  { n := 14, pL := ⟨153, 400⟩, pU := ⟨154, 400⟩,
    massTbl := [(⟨false, 1276589772416509⟩, ⟨false, 1351192440671284⟩), (⟨false, 11188323371260126⟩, ⟨false, 11717628372137212⟩), (⟨false, 45526470303379611⟩, ⟨false, 47178872129920895⟩), (⟨false, 114001242710901728⟩, ⟨false, 116896638637698920⟩), (⟨false, 196258236943361593⟩, ⟨false, 199126561566040108⟩), (⟨false, 245721695034777962⟩, ⟨false, 246691205826753688⟩), (⟨false, 229213083956434578⟩, ⟨false, 230738664849732039⟩), (⟨false, 162265364235209664⟩, ⟨false, 165081321193303944⟩), (⟨false, 87948484360277541⟩, ⟨false, 90425642401618524⟩), (⟨false, 36318807306671890⟩, ⟨false, 37738614986041970⟩), (⟨false, 11248537485669484⟩, ⟨false, 11812493308639023⟩), (⟨false, 2533715473400748⟩, ⟨false, 2689022867007568⟩), (⟨false, 392366869868701⟩, ⟨false, 420843009673996⟩), (⟨false, 37391548483268⟩, ⟨false, 40531471851038⟩), (⟨false, 1654397604957⟩, ⟨false, 1812382887648⟩)],
    cumHiTbl := [⟨false, 1351192440671284⟩, ⟨false, 13068820812808496⟩, ⟨false, 60247692942729391⟩, ⟨false, 177144331580428311⟩, ⟨false, 376270893146468419⟩, ⟨false, 622962098973222107⟩, ⟨false, 852175182929659688⟩, ⟨false, 1014440547164872784⟩, ⟨false, 1102389031525153328⟩, ⟨false, 1138707838831829222⟩, ⟨false, 1149956376317499707⟩, ⟨false, 1152490091790900819⟩, ⟨false, 1152882458660769611⟩, ⟨false, 1152919850209252921⟩, ⟨false, 1152921504606857879⟩],
    cdfMidTbl := [⟨⟨false, 1313399334313856⟩, ⟨false, 1313399334313857⟩⟩, ⟨⟨false, 12763683997358384⟩, ⟨false, 12763683997358399⟩⟩, ⟨⟨false, 59110627293718090⟩, ⟨false, 59110627293718196⟩⟩, ⟨⟨false, 174554940413250942⟩, ⟨false, 174554940413251412⟩⟩, ⟨⟨false, 372250399543403926⟩, ⟨false, 372250399543405397⟩⟩, ⟨⟨false, 618467462232883808⟩, ⟨false, 618467462232887281⟩⟩, ⟨⟨false, 848453176976302442⟩, ⟨false, 848453176976308918⟩⟩, ⟨⟨false, 1012128898625050322⟩, ⟨false, 1012128898625063662⟩⟩, ⟨⟨false, 1101312246957495689⟩, ⟨false, 1101312246957512032⟩⟩, ⟨⟨false, 1138336300964337591⟩, ⟨false, 1138336300964355936⟩⟩, ⟨⟨false, 1149864074372147250⟩, ⟨false, 1149864074372166596⟩⟩, ⟨⟨false, 1152474457139027138⟩, ⟨false, 1152474457139046848⟩⟩, ⟨⟨false, 1152880840257400461⟩, ⟨false, 1152880840257420262⟩⟩, ⟨⟨false, 1152919772888806479⟩, ⟨false, 1152919772888826308⟩⟩, ⟨⟨false, 1152921504606836274⟩, ⟨false, 1152921504606856104⟩⟩] }

private theorem pc_bn_p38_111_eq :
    pc_bn_p38_111 = buildProbSlabCache spec_bn_p38.n ⟨153, 400⟩ ⟨154, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p38_112 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_112 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_110 spec_bn_p38 5
      { pL := ⟨152, 400⟩, pU := ⟨153, 400⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_112 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_113 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p38_113 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_111 spec_bn_p38 5
      { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_113 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_114 : SlimCountTreeJ := .split 0 t_bn_p38_112 t_bn_p38_113

private theorem ok_bn_p38_114 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_114 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨152, 400⟩, pU := ⟨153, 400⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_110_eq pc_bn_p38_111_eq ok_bn_p38_112 ok_bn_p38_113

private def t_bn_p38_115 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36022516080136697⟩), (false, ⟨false, 29663927238922098⟩), (false, ⟨false, 26484632818314799⟩), (false, ⟨false, 25689809213162974⟩), (false, ⟨false, 25491103311875017⟩), (false, ⟨false, 25466265074214022⟩), (true, ⟨false, 27633424652266137⟩), (true, ⟨false, 21274835811051538⟩), (true, ⟨false, 18095541390444239⟩), (true, ⟨false, 17300717785292414⟩), (true, ⟨false, 16903305982716501⟩), (true, ⟨false, 16704600081428545⟩), (true, ⟨false, 16679761843767550⟩), (true, ⟨false, 16673552284352301⟩)], [(false, ⟨false, 25196149239650706⟩), (false, ⟨false, 25061091322369048⟩), (false, ⟨false, 24993562363728219⟩), (false, ⟨false, 24959797884407805⟩), (false, ⟨false, 24942915644747598⟩), (false, ⟨false, 24934474524917494⟩), (false, ⟨false, 24930253965002442⟩), (false, ⟨false, 24928143685044916⟩), (false, ⟨false, 24927088545066153⟩), (false, ⟨false, 24926560975076772⟩), (true, ⟨false, 16453889120037880⟩), (true, ⟨false, 16398973328959275⟩), (true, ⟨false, 16371515433419972⟩), (true, ⟨false, 16357786485650321⟩), (true, ⟨false, 16350922011765495⟩), (true, ⟨false, 16347489774823082⟩), (true, ⟨false, 16346631715587479⟩), (true, ⟨false, 16346202685969677⟩), (false, ⟨false, 24825234563991192⟩), (false, ⟨false, 24774571358448402⟩), (false, ⟨false, 24749239755677007⟩), (false, ⟨false, 24736573954291310⟩), (false, ⟨false, 24730241053598461⟩), (false, ⟨false, 24727074603252037⟩), (false, ⟨false, 24725491378078825⟩), (false, ⟨false, 24724699765492219⟩), (false, ⟨false, 24724303959198916⟩), (true, ⟨false, 16301516569840528⟩), (true, ⟨false, 16279173511775954⟩), (true, ⟨false, 16273587747259810⟩), (true, ⟨false, 16270794865001738⟩), (true, ⟨false, 16269398423872702⟩), (true, ⟨false, 16268700203308184⟩), (true, ⟨false, 16268351093025925⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p38_115 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_115 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_116 : SlimCountTreeJ := .split 1 t_bn_p38_114 t_bn_p38_115

private theorem ok_bn_p38_116 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_116 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_114 ok_bn_p38_115

private def t_bn_p38_117 : SlimCountTreeJ := .split 3 t_bn_p38_109 t_bn_p38_116

private theorem ok_bn_p38_117 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_117 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_109 ok_bn_p38_116

private def t_bn_p38_118 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_118 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_118 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_119 : SlimCountTreeJ := .split 2 t_bn_p38_117 t_bn_p38_118

private theorem ok_bn_p38_119 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_119 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_117 ok_bn_p38_118

private def t_bn_p38_120 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p38_120 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_120 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_121 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p38_121 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_121 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_122 : SlimCountTreeJ := .split 1 t_bn_p38_120 t_bn_p38_121

private theorem ok_bn_p38_122 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_122 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_120 ok_bn_p38_121

private def pc_bn_p38_123 : ProbSlabCache :=
  { n := 14, pL := ⟨154, 400⟩, pU := ⟨155, 400⟩,
    massTbl := [(⟨false, 1205827106359842⟩, ⟨false, 1276589772416510⟩), (⟨false, 10680182942044308⟩, ⟨false, 11188323371260154⟩), (⟨false, 43919527812692441⟩, ⟨false, 45526470303379702⟩), (⟨false, 111143294872935780⟩, ⟨false, 114001242710902092⟩), (⟨false, 193366650773832536⟩, ⟨false, 196258236943362594⟩), (⟨false, 244668007101584066⟩, ⟨false, 245721695034779964⟩), (⟨false, 230738664849729036⟩, ⟨false, 232184945514771249⟩), (⟨false, 165081321193300512⟩, ⟨false, 167877161771614152⟩), (⟨false, 90425642401615521⟩, ⟨false, 92932000266429324⟩), (⟨false, 37738614986039968⟩, ⟨false, 39195809636181198⟩), (⟨false, 11812493308638022⟩, ⟨false, 12398674476751563⟩), (⟨false, 2689022867006840⟩, ⟨false, 2852385222851892⟩), (⟨false, 420843009673814⟩, ⟨false, 451142560757252⟩), (⟨false, 40531471851010⟩, ⟨false, 43910264940276⟩), (⟨false, 1812382887647⟩, ⟨false, 1984283109546⟩)],
    cumHiTbl := [⟨false, 1276589772416510⟩, ⟨false, 12464913143676664⟩, ⟨false, 57991383447056366⟩, ⟨false, 171992626157958458⟩, ⟨false, 368250863101321052⟩, ⟨false, 613972558136101016⟩, ⟨false, 844711222985833055⟩, ⟨false, 1009792544179136999⟩, ⟨false, 1100218186580755523⟩, ⟨false, 1137956801566797493⟩, ⟨false, 1149769294875436516⟩, ⟨false, 1152458317742444084⟩, ⟨false, 1152879160752118080⟩, ⟨false, 1152919692223969118⟩, ⟨false, 1152921504606856766⟩],
    cdfMidTbl := [⟨⟨false, 1240740080209812⟩, ⟨false, 1240740080209813⟩⟩, ⟨⟨false, 12172393006864888⟩, ⟨false, 12172393006864917⟩⟩, ⟨⟨false, 56889755335147441⟩, ⟨false, 56889755335147561⟩⟩, ⟨⟨false, 169457290646261961⟩, ⟨false, 169457290646262445⟩⟩, ⟨⟨false, 364272490504957377⟩, ⟨false, 364272490504958862⟩⟩, ⟨⟨false, 609477772608162801⟩, ⟨false, 609477772608166288⟩⟩, ⟨⟨false, 840949561314548028⟩, ⟨false, 840949561314554518⟩⟩, ⟨⟨false, 1007431452988151820⟩, ⟨false, 1007431452988165174⟩⟩, ⟨⟨false, 1099106690180108238⟩, ⟨false, 1099106690180124595⟩⟩, ⟨⟨false, 1137569213319706796⟩, ⟨false, 1137569213319725155⟩⟩, ⟨⟨false, 1149671982820863130⟩, ⟨false, 1149671982820882490⟩⟩, ⟨⟨false, 1152441659381394374⟩, ⟨false, 1152441659381414098⟩⟩, ⟨⟨false, 1152877418066325216⟩, ⟨false, 1152877418066345031⟩⟩, ⟨⟨false, 1152919608081566828⟩, ⟨false, 1152919608081586671⟩⟩, ⟨⟨false, 1152921504606837363⟩, ⟨false, 1152921504606857207⟩⟩] }

private theorem pc_bn_p38_123_eq :
    pc_bn_p38_123 = buildProbSlabCache spec_bn_p38.n ⟨154, 400⟩ ⟨155, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p38_124 : ProbSlabCache :=
  { n := 14, pL := ⟨155, 400⟩, pU := ⟨156, 400⟩,
    massTbl := [(⟨false, 1138721262511278⟩, ⟨false, 1205827106359844⟩), (⟨false, 10192488677559958⟩, ⟨false, 10680182942044336⟩), (⟨false, 42357309504286049⟩, ⟨false, 43919527812692532⟩), (⟨false, 108323611191288948⟩, ⟨false, 111143294872936144⟩), (⟨false, 190454218037143060⟩, ⟨false, 193366650773833537⟩), (⟨false, 243531623063887158⟩, ⟨false, 244668007101586068⟩), (⟨false, 232184945514768246⟩, ⟨false, 233550818839959621⟩), (⟨false, 167877161771610720⟩, ⟨false, 170650715405309568⟩), (⟨false, 92932000266426321⟩, ⟨false, 95466486282069903⟩), (⟨false, 39195809636179196⟩, ⟨false, 40690633497275762⟩), (⟨false, 12398674476750562⟩, ⟨false, 13007661527817957⟩), (⟨false, 2852385222851528⟩, ⟨false, 3024135914067996⟩), (⟨false, 451142560757070⟩, ⟨false, 483365986264980⟩), (⟨false, 43910264940248⟩, ⟨false, 47544195370336⟩), (⟨false, 1984283109545⟩, ⟨false, 2171222036819⟩)],
    cumHiTbl := [⟨false, 1205827106359844⟩, ⟨false, 11886010048404180⟩, ⟨false, 55805537861096712⟩, ⟨false, 166948832734032856⟩, ⟨false, 360315483507866393⟩, ⟨false, 604983490609452461⟩, ⟨false, 837168436124223710⟩, ⟨false, 1005045597895837862⟩, ⟨false, 1097977598162267186⟩, ⟨false, 1137173407798448384⟩, ⟨false, 1149572082275199947⟩, ⟨false, 1152424467498051839⟩, ⟨false, 1152875610058809091⟩, ⟨false, 1152919520323749367⟩, ⟨false, 1152921504606858913⟩],
    cdfMidTbl := [⟨⟨false, 1171828212426164⟩, ⟨false, 1171828212426166⟩⟩, ⟨⟨false, 11605652418772824⟩, ⟨false, 11605652418772854⟩⟩, ⟨⟨false, 54738526924150663⟩, ⟨false, 54738526924150784⟩⟩, ⟨⟨false, 164467148365234399⟩, ⟨false, 164467148365235248⟩⟩, ⟨⟨false, 356380038932692459⟩, ⟨false, 356380038932694309⟩⟩, ⟨⟨false, 600490096055308143⟩, ⟨false, 600490096055311995⟩⟩, ⟨⟨false, 833368095334856766⟩, ⟨false, 833368095334863621⟩⟩, ⟨⟨false, 1002634955459751870⟩, ⟨false, 1002634955459762157⟩⟩, ⟨⟨false, 1096830751597762437⟩, ⟨false, 1096830751597775727⟩⟩, ⟨⟨false, 1136769255481771167⟩, ⟨false, 1136769255481786459⟩⟩, ⟨⟨false, 1149469536369221323⟩, ⟨false, 1149469536369238617⟩⟩, ⟨⟨false, 1152406727189817719⟩, ⟨false, 1152406727189835377⟩⟩, ⟨⟨false, 1152873734523767330⟩, ⟨false, 1152873734523785079⟩⟩, ⟨⟨false, 1152919428807504418⟩, ⟨false, 1152919428807522181⟩⟩, ⟨⟨false, 1152921504606838662⟩, ⟨false, 1152921504606856426⟩⟩] }

private theorem pc_bn_p38_124_eq :
    pc_bn_p38_124 = buildProbSlabCache spec_bn_p38.n ⟨155, 400⟩ ⟨156, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p38_125 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p38_125 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_123 spec_bn_p38 5
      { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_125 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_126 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.ownSingle 10)⟩, [], [4], 4, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p38_126 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_124 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_126 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_127 : SlimCountTreeJ := .split 0 t_bn_p38_125 t_bn_p38_126

private theorem ok_bn_p38_127 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_127 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_123_eq pc_bn_p38_124_eq ok_bn_p38_125 ok_bn_p38_126

private def t_bn_p38_128 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 2 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p38_128 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_128 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_129 : SlimCountTreeJ := .split 1 t_bn_p38_127 t_bn_p38_128

private theorem ok_bn_p38_129 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_129 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_127 ok_bn_p38_128

private def t_bn_p38_130 : SlimCountTreeJ := .split 3 t_bn_p38_122 t_bn_p38_129

private theorem ok_bn_p38_130 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_130 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_122 ok_bn_p38_129

private def t_bn_p38_131 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_131 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_131 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_132 : SlimCountTreeJ := .split 2 t_bn_p38_130 t_bn_p38_131

private theorem ok_bn_p38_132 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_132 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_130 ok_bn_p38_131

private def t_bn_p38_133 : SlimCountTreeJ := .split 0 t_bn_p38_119 t_bn_p38_132

private theorem ok_bn_p38_133 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_133 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_119 ok_bn_p38_132

private def t_bn_p38_134 : SlimCountTreeJ := .split 1 t_bn_p38_106 t_bn_p38_133

private theorem ok_bn_p38_134 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_134 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_106 ok_bn_p38_133

private def t_bn_p38_135 : SlimCountTreeJ := .split 3 t_bn_p38_91 t_bn_p38_134

private theorem ok_bn_p38_135 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_135 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_91 ok_bn_p38_134

private def t_bn_p38_136 : SlimCountTreeJ :=
  (.split 0 (.split 3 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) .leafJointInward)) (.slim (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p38_136 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_136 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_137 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward))

private theorem ok_bn_p38_137 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_137 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_138 : SlimCountTreeJ := .split 1 t_bn_p38_136 t_bn_p38_137

private theorem ok_bn_p38_138 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_138 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_136 ok_bn_p38_137

private def t_bn_p38_139 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 48891289745146784⟩), (false, ⟨false, 43333280012550564⟩), (false, ⟨false, 40554275146252454⟩), (false, ⟨false, 40206899537965190⟩), (false, ⟨false, 40033211733821558⟩), (false, ⟨false, 40011500758303604⟩), (false, ⟨false, 40000645270544627⟩), (true, ⟨false, 11116019465192439⟩), (true, ⟨false, 5558009732596219⟩), (true, ⟨false, 2779004866298109⟩), (true, ⟨false, 2084253649723581⟩), (true, ⟨false, 1736878041436317⟩), (true, ⟨false, 1563190237292685⟩), (true, ⟨false, 1476346335220869⟩), (true, ⟨false, 1454635359702915⟩)], [(false, ⟨false, 38887957775249486⟩), (false, ⟨false, 38331614027601915⟩), (false, ⟨false, 38192528090690022⟩), (false, ⟨false, 38122985122234076⟩), (false, ⟨false, 38088213638006103⟩), (false, ⟨false, 38070827895892116⟩), (false, ⟨false, 38062135024835123⟩), (false, ⟨false, 38057788589306626⟩), (false, ⟨false, 38055615371542378⟩), (false, ⟨false, 38054528762660254⟩), (false, ⟨false, 38053985458219192⟩), (true, ⟨false, 727317679851457⟩), (true, ⟨false, 363658839925728⟩), (true, ⟨false, 272744129944296⟩), (true, ⟨false, 227286774953580⟩), (true, ⟨false, 215922436205901⟩), (true, ⟨false, 210240266832061⟩), (true, ⟨false, 207399182145141⟩), (false, ⟨false, 38019146060936086⟩), (false, ⟨false, 38001726362294533⟩), (false, ⟨false, 37993016512973756⟩), (false, ⟨false, 37988661588313368⟩), (false, ⟨false, 37986484125983174⟩), (false, ⟨false, 37985395394818077⟩), (false, ⟨false, 37984851029235528⟩), (false, ⟨false, 37984578846444254⟩), (false, ⟨false, 37984442755048617⟩), (false, ⟨false, 37984374709350798⟩), (true, ⟨false, 181474284376998⟩), (true, ⟨false, 180664131321743⟩), (true, ⟨false, 180259054794116⟩), (true, ⟨false, 180056516530302⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p38_139 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_139 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_140 : SlimCountTreeJ := .split 3 t_bn_p38_138 t_bn_p38_139

private theorem ok_bn_p38_140 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_140 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_138 ok_bn_p38_139

private def t_bn_p38_141 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_141 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_141 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_142 : SlimCountTreeJ := .split 2 t_bn_p38_140 t_bn_p38_141

private theorem ok_bn_p38_142 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_142 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_140 ok_bn_p38_141

private def t_bn_p38_143 : SlimCountTreeJ := .split 1 t_bn_p38_135 t_bn_p38_142

private theorem ok_bn_p38_143 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_143 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_135 ok_bn_p38_142

private def t_bn_p38_144 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_144 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_144 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_145 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p38_145 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_145 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_146 : SlimCountTreeJ := .split 1 t_bn_p38_144 t_bn_p38_145

private theorem ok_bn_p38_146 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_146 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_144 ok_bn_p38_145

private def t_bn_p38_147 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_147 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_147 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_148 : SlimCountTreeJ := .split 3 t_bn_p38_146 t_bn_p38_147

private theorem ok_bn_p38_148 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_148 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_146 ok_bn_p38_147

private def t_bn_p38_149 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p38_149 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_149 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_150 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.slim (.split 0 (.leaf ⟨⟨[(true, ⟨false, 61561610172419715⟩), (true, ⟨false, 55403598660656065⟩), (true, ⟨false, 52324592904774240⟩), (true, ⟨false, 52276483439838586⟩), (true, ⟨false, 52252428707370759⟩), (true, ⟨false, 52240401341136846⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17922320], [0, 0, 0, 17164030], [0, 0, 0, 16405740], [0, 0, 0, 15647450], [0, 0, 0, 14889160]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32360782594408917⟩), (false, ⟨false, 32171776193041386⟩), (false, ⟨false, 32124524592699503⟩), (false, ⟨false, 32100898792528561⟩), (true, ⟨false, 56791741178099934⟩), (true, ⟨false, 51372276129479302⟩), (true, ⟨false, 48662543605168986⟩), (true, ⟨false, 47307677343013828⟩), (true, ⟨false, 46968960777475038⟩), (true, ⟨false, 46799602494705643⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17838442], [0, 0, 0, 17088053], [0, 0, 0, 16337663], [0, 0, 0, 15587274], [0, 0, 0, 14836885]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 46590322824203026⟩), (false, ⟨false, 40231578314776095⟩), (false, ⟨false, 39436735251097728⟩), (false, ⟨false, 39039313719258545⟩), (false, ⟨false, 38840602953338953⟩), (false, ⟨false, 38741247570379157⟩), (false, ⟨false, 38691569878899259⟩), (false, ⟨false, 38666731033159310⟩), (false, ⟨false, 38654311610289336⟩), (true, ⟨false, 36992439905230004⟩), (true, ⟨false, 30633695395803073⟩), (true, ⟨false, 29838852332124706⟩), (true, ⟨false, 29640141566205114⟩), (true, ⟨false, 29590463874725216⟩), (true, ⟨false, 29584254163290228⟩)], [(true, ⟨false, 29501296299588445⟩), (true, ⟨false, 29459817367737553⟩), (true, ⟨false, 29454632501256191⟩), (true, ⟨false, 29453336284635850⟩), (true, ⟨false, 29452072030388228⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_150 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_150 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_151 : SlimCountTreeJ := .split 1 t_bn_p38_149 t_bn_p38_150

private theorem ok_bn_p38_151 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_151 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_149 ok_bn_p38_150

private def t_bn_p38_152 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p38_152 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_152 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_153 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14505473], [0, 0, 0, 13752632], [0, 0, 0, 12999790], [0, 0, 0, 12246949], [0, 0, 0, 11494107]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14759250], [0, 0, 0, 14006409], [0, 0, 0, 13253567], [0, 0, 0, 12500726], [0, 0, 0, 11747885]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_153 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_153 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_154 : SlimCountTreeJ := .split 1 t_bn_p38_152 t_bn_p38_153

private theorem ok_bn_p38_154 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_154 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_152 ok_bn_p38_153

private def t_bn_p38_155 : SlimCountTreeJ := .split 3 t_bn_p38_151 t_bn_p38_154

private theorem ok_bn_p38_155 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_155 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_151 ok_bn_p38_154

private def t_bn_p38_156 : SlimCountTreeJ := .split 2 t_bn_p38_148 t_bn_p38_155

private theorem ok_bn_p38_156 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_156 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_148 ok_bn_p38_155

private def t_bn_p38_157 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_157 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_157 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_158 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p38_158 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_158 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_159 : SlimCountTreeJ := .split 1 t_bn_p38_157 t_bn_p38_158

private theorem ok_bn_p38_159 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_159 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_157 ok_bn_p38_158

private def t_bn_p38_160 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_160 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_160 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_161 : SlimCountTreeJ := .split 3 t_bn_p38_159 t_bn_p38_160

private theorem ok_bn_p38_161 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_161 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_159 ok_bn_p38_160

private def t_bn_p38_162 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_162 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_162 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_163 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23133064372785364⟩), (false, ⟨false, 16716014675320266⟩), (false, ⟨false, 15913883463137128⟩), (false, ⟨false, 15512817857045559⟩), (false, ⟨false, 15312285053999775⟩), (false, ⟨false, 15287218453619052⟩), (false, ⟨false, 15274685153428690⟩), (true, ⟨false, 38109045654694273⟩), (true, ⟨false, 31691995957229175⟩), (true, ⟨false, 30087733532862900⟩), (true, ⟨false, 29987467131340007⟩), (true, ⟨false, 29937333930578561⟩), (true, ⟨false, 29931067280483380⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)))) .leafJointInward)

private theorem ok_bn_p38_163 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_123 spec_bn_p38 5
      { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_163 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_164 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12921455], [0, 0, 0, 12375650], [0, 0, 0, 11829845], [0, 0, 0, 11284040], [0, 0, 0, 10738234]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))

private theorem ok_bn_p38_164 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_124 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_164 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_165 : SlimCountTreeJ := .split 0 t_bn_p38_163 t_bn_p38_164

private theorem ok_bn_p38_165 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_165 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_123_eq pc_bn_p38_124_eq ok_bn_p38_163 ok_bn_p38_164

private def t_bn_p38_166 : SlimCountTreeJ := .split 1 t_bn_p38_162 t_bn_p38_165

private theorem ok_bn_p38_166 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_166 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_162 ok_bn_p38_165

private def t_bn_p38_167 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p38_167 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_167 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_168 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) .leafJointInward) (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩))))

private theorem ok_bn_p38_168 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_168 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_169 : SlimCountTreeJ := .split 1 t_bn_p38_167 t_bn_p38_168

private theorem ok_bn_p38_169 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_169 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1699128, 16000000⟩, lamU := ⟨1911519, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1911519, 16000000⟩, lamU := ⟨2123910, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_167 ok_bn_p38_168

private def t_bn_p38_170 : SlimCountTreeJ := .split 3 t_bn_p38_166 t_bn_p38_169

private theorem ok_bn_p38_170 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_170 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_166 ok_bn_p38_169

private def t_bn_p38_171 : SlimCountTreeJ := .split 2 t_bn_p38_161 t_bn_p38_170

private theorem ok_bn_p38_171 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_171 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_161 ok_bn_p38_170

private def t_bn_p38_172 : SlimCountTreeJ := .split 0 t_bn_p38_156 t_bn_p38_171

private theorem ok_bn_p38_172 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_172 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_156 ok_bn_p38_171

private def t_bn_p38_173 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p38_173 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_173 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_174 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17977763], [0, 0, 0, 17219473], [0, 0, 0, 16461183], [0, 0, 0, 15702894], [0, 0, 0, 14944604]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16401261], [0, 0, 0, 16026066], [0, 0, 0, 15650872], [0, 0, 0, 15275677], [0, 0, 0, 14900482]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_174 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_174 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_175 : SlimCountTreeJ := .split 1 t_bn_p38_173 t_bn_p38_174

private theorem ok_bn_p38_175 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_175 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_173 ok_bn_p38_174

private def t_bn_p38_176 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20452475], [0, 0, 0, 19408035], [0, 0, 0, 18363594], [0, 0, 0, 17319154], [0, 0, 0, 16274713]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20372726], [0, 0, 0, 19339168], [0, 0, 0, 18305609], [0, 0, 0, 17272051], [0, 0, 0, 16238493]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_176 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_176 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_177 : SlimCountTreeJ := .split 3 t_bn_p38_175 t_bn_p38_176

private theorem ok_bn_p38_177 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_177 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_175 ok_bn_p38_176

private def t_bn_p38_178 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_178 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_178 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_179 : SlimCountTreeJ := .split 2 t_bn_p38_177 t_bn_p38_178

private theorem ok_bn_p38_179 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_179 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_177 ok_bn_p38_178

private def t_bn_p38_180 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.ownSingle 9)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p38_180 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_180 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_181 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.ownSingle 9)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩)))))

private theorem ok_bn_p38_181 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_181 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_182 : SlimCountTreeJ := .split 1 t_bn_p38_180 t_bn_p38_181

private theorem ok_bn_p38_182 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_182 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_180 ok_bn_p38_181

private def t_bn_p38_183 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p38_183 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_183 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_184 : SlimCountTreeJ := .split 3 t_bn_p38_182 t_bn_p38_183

private theorem ok_bn_p38_184 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_184 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_182 ok_bn_p38_183

private def t_bn_p38_185 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.split 0 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(true, ⟨false, 44379245444390439⟩), (true, ⟨false, 35383199483078092⟩), (true, ⟨false, 33134187992750005⟩), (true, ⟨false, 32009682247585961⟩), (true, ⟨false, 31447429375003939⟩), (true, ⟨false, 31166302938712928⟩), (true, ⟨false, 31096021329640175⟩), (true, ⟨false, 31087236128506081⟩)], [(true, ⟨false, 31078056279664791⟩), (true, ⟨false, 31075761317454468⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 25404625354011873⟩), (false, ⟨false, 23287573241177550⟩), (false, ⟨false, 22229047184760388⟩), (false, ⟨false, 21699784156551807⟩), (false, ⟨false, 21666705217288770⟩), (true, ⟨false, 43981790338116817⟩), (true, ⟨false, 35184471929941281⟩), (true, ⟨false, 30785812725853513⟩), (true, ⟨false, 30751448200821577⟩), (true, ⟨false, 30734265938305609⟩), (true, ⟨false, 30725674807047625⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_185 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_185 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_186 : SlimCountTreeJ := .split 2 t_bn_p38_184 t_bn_p38_185

private theorem ok_bn_p38_186 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_186 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_184 ok_bn_p38_185

private def t_bn_p38_187 : SlimCountTreeJ := .split 0 t_bn_p38_179 t_bn_p38_186

private theorem ok_bn_p38_187 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_187 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_179 ok_bn_p38_186

private def t_bn_p38_188 : SlimCountTreeJ := .split 1 t_bn_p38_172 t_bn_p38_187

private theorem ok_bn_p38_188 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_188 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_172 ok_bn_p38_187

private def t_bn_p38_189 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_189 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_189 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_190 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_190 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_190 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_191 : SlimCountTreeJ := .split 3 t_bn_p38_189 t_bn_p38_190

private theorem ok_bn_p38_191 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_191 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_189 ok_bn_p38_190

private def t_bn_p38_192 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)))) (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11479147], [0, 0, 0, 10442212], [0, 0, 0, 9405276], [0, 0, 0, 8368340], [0, 0, 0, 7331404]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p38_192 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_192 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_193 : SlimCountTreeJ := .split 2 t_bn_p38_191 t_bn_p38_192

private theorem ok_bn_p38_193 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_193 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_191 ok_bn_p38_192

private def t_bn_p38_194 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_194 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_194 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_195 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_195 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_195 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_196 : SlimCountTreeJ := .split 3 t_bn_p38_194 t_bn_p38_195

private theorem ok_bn_p38_196 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_196 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_194 ok_bn_p38_195

private def t_bn_p38_197 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_197 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_197 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_198 : SlimCountTreeJ := .split 2 t_bn_p38_196 t_bn_p38_197

private theorem ok_bn_p38_198 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_198 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_196 ok_bn_p38_197

private def t_bn_p38_199 : SlimCountTreeJ := .split 0 t_bn_p38_193 t_bn_p38_198

private theorem ok_bn_p38_199 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_199 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_193 ok_bn_p38_198

private def t_bn_p38_200 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p38_200 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_200 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_201 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p38_201 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_201 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_202 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12031850], [0, 0, 0, 10987410], [0, 0, 0, 9942969], [0, 0, 0, 8898529], [0, 0, 0, 7854088]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11972655], [0, 0, 0, 10939097], [0, 0, 0, 9905539], [0, 0, 0, 8871980], [0, 0, 0, 7838422]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_202 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_202 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_203 : SlimCountTreeJ := .split 1 t_bn_p38_201 t_bn_p38_202

private theorem ok_bn_p38_203 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_203 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_201 ok_bn_p38_202

private def t_bn_p38_204 : SlimCountTreeJ := .split 3 t_bn_p38_200 t_bn_p38_203

private theorem ok_bn_p38_204 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_204 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_200 ok_bn_p38_203

private def t_bn_p38_205 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_205 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_205 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_206 : SlimCountTreeJ := .split 2 t_bn_p38_204 t_bn_p38_205

private theorem ok_bn_p38_206 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_206 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_204 ok_bn_p38_205

private def t_bn_p38_207 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p38_207 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_207 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_208 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p38_208 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_208 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_209 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11909161], [0, 0, 0, 10886696], [0, 0, 0, 9864231], [0, 0, 0, 8841765], [0, 0, 0, 7819300]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11869142], [0, 0, 0, 10857970], [0, 0, 0, 9846799], [0, 0, 0, 8835627], [0, 0, 0, 7824456]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_209 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_209 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_210 : SlimCountTreeJ := .split 1 t_bn_p38_208 t_bn_p38_209

private theorem ok_bn_p38_210 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_210 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_208 ok_bn_p38_209

private def t_bn_p38_211 : SlimCountTreeJ := .split 3 t_bn_p38_207 t_bn_p38_210

private theorem ok_bn_p38_211 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_211 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_207 ok_bn_p38_210

private def t_bn_p38_212 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(true, ⟨false, 68317365954674812⟩), (true, ⟨false, 64793736961956652⟩), (true, ⟨false, 63912829713777112⟩), (true, ⟨false, 63885301362271501⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 11582872], [0, 0, 0, 10109864], [0, 0, 0, 8636856], [0, 0, 0, 7163848], [0, 0, 0, 5690840]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 50494356722607013⟩), (false, ⟨false, 48416666357949781⟩), (false, ⟨false, 47897243766785473⟩), (false, ⟨false, 47864779854837703⟩), (false, ⟨false, 47856663876850760⟩), (true, ⟨false, 42655340959314748⟩), (true, ⟨false, 41616495776986132⟩), (true, ⟨false, 41356784481403978⟩), (true, ⟨false, 41226928833612901⟩), (true, ⟨false, 41162001009717362⟩), (true, ⟨false, 41129537097769593⟩), (true, ⟨false, 41113305141795708⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 11815625], [0, 0, 0, 10342617], [0, 0, 0, 8869609], [0, 0, 0, 7396601], [0, 0, 0, 5923593]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_212 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_212 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_213 : SlimCountTreeJ := .split 2 t_bn_p38_211 t_bn_p38_212

private theorem ok_bn_p38_213 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_213 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_211 ok_bn_p38_212

private def t_bn_p38_214 : SlimCountTreeJ := .split 0 t_bn_p38_206 t_bn_p38_213

private theorem ok_bn_p38_214 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_214 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_206 ok_bn_p38_213

private def t_bn_p38_215 : SlimCountTreeJ := .split 1 t_bn_p38_199 t_bn_p38_214

private theorem ok_bn_p38_215 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_215 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_199 ok_bn_p38_214

private def t_bn_p38_216 : SlimCountTreeJ := .split 3 t_bn_p38_188 t_bn_p38_215

private theorem ok_bn_p38_216 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_216 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_188 ok_bn_p38_215

private def t_bn_p38_217 : SlimCountTreeJ :=
  (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 54648954495438809⟩), (false, ⟨false, 54121651863704919⟩), (false, ⟨false, 54055739034738182⟩), (true, ⟨false, 16873684215484464⟩), (true, ⟨false, 12655263161613348⟩), (true, ⟨false, 12127960529879458⟩), (true, ⟨false, 11864309214012513⟩)], [(false, ⟨false, 53801356710444684⟩), (false, ⟨false, 53674165548297935⟩), (false, ⟨false, 53642367757761248⟩), (false, ⟨false, 53626468862492904⟩), (false, ⟨false, 53618519414858732⟩), (false, ⟨false, 53614544691041646⟩), (false, ⟨false, 53606810670333107⟩), (false, ⟨false, 53602943659978837⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58576412829537682⟩), (false, ⟨false, 58024750224550583⟩), (false, ⟨false, 57748918922057034⟩), (false, ⟨false, 57611003270810259⟩), (false, ⟨false, 57542045445186872⟩), (false, ⟨false, 57507566532375178⟩), (false, ⟨false, 57498946804172254⟩), (true, ⟨false, 17653203359587144⟩), (true, ⟨false, 13239902519690358⟩), (true, ⟨false, 12136577309716161⟩), (true, ⟨false, 11998661658469386⟩), (true, ⟨false, 11964182745657692⟩), (true, ⟨false, 11946943289251845⟩), (true, ⟨false, 11938323561048922⟩)], [(false, ⟨false, 57369448856248646⟩), (false, ⟨false, 57337074369267744⟩), (false, ⟨false, 57328980747522518⟩), (false, ⟨false, 57324933936649905⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩))) .leafJointInward)) (.slim (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 48549226996936807⟩), (false, ⟨false, 43462069650517652⟩), (false, ⟨false, 40918490977308075⟩), (false, ⟨false, 39646701640703286⟩), (false, ⟨false, 39010806972400892⟩), (false, ⟨false, 38971063555631992⟩), (false, ⟨false, 38951191847247542⟩), (true, ⟨false, 10174314692838309⟩), (true, ⟨false, 5087157346419154⟩), (true, ⟨false, 2543578673209577⟩), (true, ⟨false, 1271789336604788⟩), (true, ⟨false, 635894668302394⟩), (true, ⟨false, 476921001226795⟩), (true, ⟨false, 397434167688996⟩), (true, ⟨false, 377562459304546⟩)], [(false, ⟨false, 38663052075673020⟩), (false, ⟨false, 38518982189885759⟩), (false, ⟨false, 38446947246992128⟩), (false, ⟨false, 38410929775545313⟩), (false, ⟨false, 38392921039821905⟩), (false, ⟨false, 38383916671960201⟩), (false, ⟨false, 38379414488029349⟩), (false, ⟨false, 38377163396063923⟩), (false, ⟨false, 38376037850081210⟩), (false, ⟨false, 38375475077089854⟩), (false, ⟨false, 38375193690594176⟩), (false, ⟨false, 38375052997346337⟩), (true, ⟨false, 188781229652273⟩), (true, ⟨false, 94390614826136⟩), (true, ⟨false, 47195307413068⟩), (true, ⟨false, 23597653706534⟩), (true, ⟨false, 11798826853267⟩), (true, ⟨false, 5899413426633⟩), (true, ⟨false, 2949706713316⟩), (true, ⟨false, 1474853356658⟩), (true, ⟨false, 737426678329⟩), (true, ⟨false, 368713339164⟩), (true, ⟨false, 184356669582⟩), (true, ⟨false, 92178334791⟩), (false, ⟨false, 38374982650722417⟩), (false, ⟨false, 38374947477410457⟩), (false, ⟨false, 38374929890754477⟩), (false, ⟨false, 38374921097426487⟩), (false, ⟨false, 38374916700762492⟩), (false, ⟨false, 38374914502430495⟩), (false, ⟨false, 38374913403264496⟩), (false, ⟨false, 38374912853681497⟩), (false, ⟨false, 38374912578889997⟩), (false, ⟨false, 38374912441494247⟩), (false, ⟨false, 38374912372796372⟩), (false, ⟨false, 38374912338447435⟩), (true, ⟨false, 46089167395⟩), (true, ⟨false, 23044583697⟩), (true, ⟨false, 11522291848⟩), (true, ⟨false, 5761145924⟩), (true, ⟨false, 2880572962⟩), (true, ⟨false, 1440286481⟩), (true, ⟨false, 720143240⟩), (true, ⟨false, 360071620⟩), (true, ⟨false, 180035810⟩), (true, ⟨false, 90017905⟩), (true, ⟨false, 45008952⟩), (true, ⟨false, 22504476⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53904842936335333⟩), (false, ⟨false, 47738832299554351⟩), (false, ⟨false, 46197329640359105⟩), (false, ⟨false, 46100985724159402⟩), (false, ⟨false, 46052813766059550⟩), (false, ⟨false, 46040770776534587⟩), (true, ⟨false, 12332021273561963⟩), (true, ⟨false, 6166010636780981⟩), (true, ⟨false, 3083005318390490⟩), (true, ⟨false, 3034833360290638⟩), (true, ⟨false, 3010747381240712⟩), (true, ⟨false, 2998704391715749⟩), (true, ⟨false, 2992682896953268⟩)], [(false, ⟨false, 45482277137314434⟩), (false, ⟨false, 45203030317704358⟩), (false, ⟨false, 45063406907899320⟩), (false, ⟨false, 44993595202996801⟩), (false, ⟨false, 44958689350545541⟩), (false, ⟨false, 44941236424319911⟩), (false, ⟨false, 44932509961207096⟩), (false, ⟨false, 44928146729650689⟩), (false, ⟨false, 44925965113872485⟩), (false, ⟨false, 44924874305983383⟩), (true, ⟨false, 2969302561820820⟩), (true, ⟨false, 2957612394254596⟩), (true, ⟨false, 2951767310471484⟩), (true, ⟨false, 2950306039525706⟩), (true, ⟨false, 2949575404052817⟩), (false, ⟨false, 44715371015782757⟩), (false, ⟨false, 44610619370682444⟩), (false, ⟨false, 44558243548132287⟩), (false, ⟨false, 44532055636857209⟩), (false, ⟨false, 44518961681219670⟩), (false, ⟨false, 44512414703400900⟩), (false, ⟨false, 44509141214491515⟩), (false, ⟨false, 44507504470036823⟩), (false, ⟨false, 44506686097809477⟩), (true, ⟨false, 2857401172676166⟩), (true, ⟨false, 2811314056987840⟩), (true, ⟨false, 2805553167526799⟩), (true, ⟨false, 2804112945161538⟩), (true, ⟨false, 2803392833978908⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 40279705058493571⟩), (false, ⟨false, 36605597511219927⟩), (false, ⟨false, 35687070624401516⟩), (false, ⟨false, 35227807180992310⟩), (false, ⟨false, 35170399250566159⟩), (false, ⟨false, 35141695285353083⟩), (false, ⟨false, 35134519294049814⟩), (true, ⟨false, 30191239103662145⟩), (true, ⟨false, 26517131556388501⟩), (true, ⟨false, 24680077782751679⟩), (true, ⟨false, 23761550895933268⟩), (true, ⟨false, 23646735035080966⟩), (true, ⟨false, 23632383052474428⟩)], [], (.normalized 12 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_217 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_217 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_218 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 57977911511444266⟩), (false, ⟨false, 54422367839824803⟩), (false, ⟨false, 53533481921919937⟩), (false, ⟨false, 53089038962967504⟩), (false, ⟨false, 52977928223229396⟩), (false, ⟨false, 52970983801995764⟩), (true, ⟨false, 14222174686477849⟩), (true, ⟨false, 7111087343238924⟩), (true, ⟨false, 6666644384286491⟩), (true, ⟨false, 6444422904810274⟩), (true, ⟨false, 6333312165072166⟩), (true, ⟨false, 6277756795203112⟩), (true, ⟨false, 6249979110268585⟩)], [(false, ⟨false, 52395030865931429⟩), (false, ⟨false, 52107054397899262⟩), (false, ⟨false, 51963066163883178⟩), (false, ⟨false, 51891072046875136⟩), (false, ⟨false, 51855074988371115⟩), (false, ⟨false, 51837076459119105⟩), (false, ⟨false, 51828077194493100⟩), (false, ⟨false, 51823577562180097⟩), (false, ⟨false, 51821327746023596⟩), (false, ⟨false, 51569278029740559⟩), (false, ⟨false, 51443253171599040⟩), (false, ⟨false, 51380240742528281⟩), (false, ⟨false, 51348734527992901⟩), (false, ⟨false, 51332981420725211⟩), (false, ⟨false, 51325104867091366⟩), (false, ⟨false, 51321166590274444⟩), (false, ⟨false, 51319197451865983⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))

private theorem ok_bn_p38_218 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_218 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_219 : SlimCountTreeJ := .split 1 t_bn_p38_217 t_bn_p38_218

private theorem ok_bn_p38_219 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_219 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_217 ok_bn_p38_218

private def t_bn_p38_220 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16464306], [0, 0, 0, 15427370], [0, 0, 0, 14390434], [0, 0, 0, 13353498], [0, 0, 0, 12316562]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12062929], [0, 0, 0, 11686508], [0, 0, 0, 11310087], [0, 0, 0, 10933667], [0, 0, 0, 10557246]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14530905], [0, 0, 0, 14012437], [0, 0, 0, 13493969], [0, 0, 0, 12975501], [0, 0, 0, 12457033]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p38_220 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_220 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_221 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.split 4 (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12316562], [0, 0, 0, 11798094], [0, 0, 0, 11279626], [0, 0, 0, 10761158], [0, 0, 0, 10242690]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7436449], [0, 0, 0, 7060029], [0, 0, 0, 6683608], [0, 0, 0, 6307187], [0, 0, 0, 5930766]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 76213602694051626⟩), (false, ⟨false, 71979635152374977⟩), (false, ⟨false, 69862651381536652⟩), (false, ⟨false, 68804159496117490⟩), (false, ⟨false, 68671848010440094⟩), (false, ⟨false, 68667713276512675⟩), (true, ⟨false, 8467935083353298⟩), (true, ⟨false, 4233967541676649⟩), (true, ⟨false, 2116983770838324⟩), (true, ⟨false, 1058491885419162⟩), (true, ⟨false, 793868914064371⟩), (true, ⟨false, 727713171225673⟩), (true, ⟨false, 711174235515998⟩), (true, ⟨false, 707039501588579⟩)], [(false, ⟨false, 68665912406071631⟩), (false, ⟨false, 68665687297266500⟩)], (.coupled 12 ⟨[0, 0, 129474], [0, 0, 203712], [0, 0, 277949], [0, 0, 352187], [0, 0, 426424]⟩)⟩, [], [4], 3, true⟩)) (.split 4 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9044117], [0, 0, 0, 8667697], [0, 0, 0, 8291276], [0, 0, 0, 7914855], [0, 0, 0, 7538435]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 64392860343104855⟩), (false, ⟨false, 62716456709308118⟩), (false, ⟨false, 62690262902530043⟩), (false, ⟨false, 62677165999141006⟩), (true, ⟨false, 19762124177597983⟩), (true, ⟨false, 17291858655398235⟩), (true, ⟨false, 16056725894298361⟩), (true, ⟨false, 15902334299160876⟩), (true, ⟨false, 15825138501592134⟩), (true, ⟨false, 15815489026896041⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 7786138], [0, 0, 0, 7597928], [0, 0, 0, 7409718], [0, 0, 0, 7221507], [0, 0, 0, 7033297]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5044860], [0, 0, 0, 4904932], [0, 0, 0, 4765004], [0, 0, 0, 4625075], [0, 0, 0, 4485147]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p38_221 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_221 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_222 : SlimCountTreeJ := .split 3 t_bn_p38_220 t_bn_p38_221

private theorem ok_bn_p38_222 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_222 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_220 ok_bn_p38_221

private def t_bn_p38_223 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 625956], [0, 0, 0, 1781168]⟩) (.active ⟨[0, 0, 0, 6113092], [0, 0, 0, 4957880], [0, 0, 0, 3802668], [0, 0, 0, 2647456], [0, 0, 0, 1492244]⟩))⟩, [], [4], 3, true⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11984915], [0, 0, 0, 11616663], [0, 0, 0, 11248411], [0, 0, 0, 10880159], [0, 0, 0, 10511907]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14418571], [0, 0, 0, 13911354], [0, 0, 0, 13404137], [0, 0, 0, 12896921], [0, 0, 0, 12389704]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 5, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))))

private theorem ok_bn_p38_223 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_223 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_224 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 0 (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[(true, ⟨false, 32240029622724058⟩), (true, ⟨false, 28053724445684936⟩), (true, ⟨false, 27007148151425155⟩), (true, ⟨false, 26745504077860210⟩), (true, ⟨false, 26614682041077737⟩), (true, ⟨false, 26549271022686501⟩), (true, ⟨false, 26516565513490883⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 0 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[(false, ⟨false, 46602974735827318⟩), (false, ⟨false, 40237904270588241⟩), (false, ⟨false, 39442270462433356⟩), (false, ⟨false, 39243362010394634⟩), (false, ⟨false, 39193634897384953⟩), (true, ⟨false, 28224949845045726⟩), (true, ⟨false, 21859879379806649⟩), (true, ⟨false, 21064245571651764⟩), (true, ⟨false, 20666428667574321⟩), (true, ⟨false, 20566974441554960⟩), (true, ⟨false, 20554542663302540⟩)], [], (.normalized 12 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_224 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_224 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_225 : SlimCountTreeJ := .split 2 t_bn_p38_223 t_bn_p38_224

private theorem ok_bn_p38_225 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_225 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_223 ok_bn_p38_224

private def t_bn_p38_226 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 1970366], [0, 0, 0, 2547972], [0, 0, 0, 3125578], [0, 0, 0, 3703183], [0, 0, 0, 4280789]⟩) (.active ⟨[0, 0, 0, 1303047], [0, 0, 0, 725441], [0, 0, 0, 147835], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2310664], [0, 0, 0, 2622441], [0, 0, 0, 2934218], [0, 0, 0, 3245996], [0, 0, 0, 3557773]⟩) (.active ⟨[0, 0, 0, 962749], [0, 0, 0, 650972], [0, 0, 0, 339194], [0, 0, 0, 27417], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 76213602694051626⟩), (false, ⟨false, 71979635152374977⟩), (false, ⟨false, 69862651381536652⟩), (false, ⟨false, 69598028410181861⟩), (false, ⟨false, 69465716924504466⟩), (false, ⟨false, 69399561181665768⟩), (false, ⟨false, 69395426447738349⟩), (true, ⟨false, 8467935083353298⟩), (true, ⟨false, 4233967541676649⟩), (true, ⟨false, 2116983770838324⟩), (true, ⟨false, 1587737828128743⟩), (true, ⟨false, 1323114856773952⟩), (true, ⟨false, 1290036985354603⟩), (true, ⟨false, 1273498049644928⟩), (true, ⟨false, 1269363315717509⟩)], [(false, ⟨false, 69393815355124052⟩), (false, ⟨false, 69393009808816903⟩), (false, ⟨false, 69392607035663329⟩), (false, ⟨false, 69392204950842780⟩)], (.coupled 12 ⟨[0, 0, 124823], [0, 0, 199000], [0, 0, 273176], [0, 0, 347353], [0, 0, 421529]⟩)⟩, [], [4], 3, true⟩)) (.split 4 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8958119], [0, 0, 0, 8589867], [0, 0, 0, 8221615], [0, 0, 0, 7853363], [0, 0, 0, 7485111]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 19437318081186567⟩), (true, ⟨false, 17007653321038246⟩), (true, ⟨false, 15792820940964085⟩), (true, ⟨false, 15489112845945545⟩), (true, ⟨false, 15337258798436275⟩), (true, ⟨false, 15318277042497616⟩), (true, ⟨false, 15308786164528286⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 7711725], [0, 0, 0, 7527599], [0, 0, 0, 7343473], [0, 0, 0, 7159347], [0, 0, 0, 6975221]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63511563385029683⟩), (false, ⟨false, 63379247627977537⟩), (true, ⟨false, 14819103558561379⟩), (true, ⟨false, 11114327668921034⟩), (true, ⟨false, 10188133696510947⟩), (true, ⟨false, 9725036710305904⟩), (true, ⟨false, 9609262463754643⟩), (true, ⟨false, 9551375340479012⟩), (true, ⟨false, 9522431778841197⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 3179113], [0, 0, 0, 3388791], [0, 0, 0, 3598469], [0, 0, 0, 3808147], [0, 0, 0, 4017826]⟩) (.active ⟨[0, 0, 0, 75782], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 64474061867207709⟩), (false, ⟨false, 63656160431335054⟩), (false, ⟨false, 63451685072366890⟩), (false, ⟨false, 63400566232624849⟩), (false, ⟨false, 63387786522689338⟩), (false, ⟨false, 63381396667721583⟩), (true, ⟨false, 19437318081186567⟩), (true, ⟨false, 17007653321038246⟩), (true, ⟨false, 16400237131001165⟩), (true, ⟨false, 16096529035982625⟩), (true, ⟨false, 16020602012227990⟩), (true, ⟨false, 15982638500350672⟩), (true, ⟨false, 15963656744412013⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 5180864], [0, 0, 0, 5043973], [0, 0, 0, 4907081], [0, 0, 0, 4770190], [0, 0, 0, 4633299]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))))

private theorem ok_bn_p38_226 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_226 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_227 : SlimCountTreeJ :=
  (.split 4 (.split 0 (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[(true, ⟨false, 34169110475818254⟩), (true, ⟨false, 24936591815481689⟩), (true, ⟨false, 20320332485313406⟩), (true, ⟨false, 18012202820229265⟩), (true, ⟨false, 17435170403958229⟩), (true, ⟨false, 17363041351924349⟩), (true, ⟨false, 17354025220420114⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 33088088308919895⟩), (false, ⟨false, 32695715560705260⟩), (false, ⟨false, 32597622373651601⟩), (false, ⟨false, 32573099076888186⟩), (false, ⟨false, 32566968252697332⟩), (false, ⟨false, 32563902840601905⟩), (false, ⟨false, 32563519664089976⟩), (true, ⟨false, 33038222329642264⟩), (true, ⟨false, 24266515622104918⟩), (true, ⟨false, 19880662268336245⟩), (true, ⟨false, 17687735591451908⟩), (true, ⟨false, 16591272253009740⟩), (true, ⟨false, 16043040583788656⟩), (true, ⟨false, 15768924749178114⟩), (true, ⟨false, 15734660269851796⟩), (true, ⟨false, 15717528030188637⟩), (true, ⟨false, 15708961910357057⟩)], [(false, ⟨false, 32433431238290301⟩), (false, ⟨false, 32368387025390463⟩), (false, ⟨false, 32335864918940544⟩), (false, ⟨false, 32319603865715585⟩), (false, ⟨false, 32311473339103105⟩), (false, ⟨false, 32307408075796865⟩), (false, ⟨false, 32305375444143745⟩), (false, ⟨false, 32304359128317185⟩), (false, ⟨false, 32303850970403905⟩), (false, ⟨false, 32303596891447265⟩), (false, ⟨false, 32303469851968945⟩), (false, ⟨false, 32303406332229785⟩), (true, ⟨false, 15601885412462314⟩), (true, ⟨false, 15548347163514943⟩), (true, ⟨false, 15521578039041257⟩), (true, ⟨false, 15508193476804414⟩), (true, ⟨false, 15501501195685993⟩), (true, ⟨false, 15498155055126782⟩), (true, ⟨false, 15496481984847177⟩), (true, ⟨false, 15495645449707374⟩), (true, ⟨false, 15495227182137473⟩), (true, ⟨false, 15495018048352522⟩), (true, ⟨false, 15494913481460047⟩), (true, ⟨false, 15494861198013809⟩), (false, ⟨false, 32303374572360205⟩), (false, ⟨false, 32303358692425415⟩), (false, ⟨false, 32303350752458020⟩), (false, ⟨false, 32303346782474323⟩), (false, ⟨false, 32303344797482474⟩), (false, ⟨false, 32303343804986550⟩), (false, ⟨false, 32303343308738588⟩), (false, ⟨false, 32303343060614607⟩), (false, ⟨false, 32303342936552616⟩), (false, ⟨false, 32303342874521621⟩), (false, ⟨false, 32303342843506123⟩), (false, ⟨false, 32303342827998374⟩), (true, ⟨false, 15494835056290690⟩), (true, ⟨false, 15494821985429131⟩), (true, ⟨false, 15494815449998351⟩), (true, ⟨false, 15494812182282961⟩), (true, ⟨false, 15494810548425266⟩), (true, ⟨false, 15494809731496419⟩), (true, ⟨false, 15494809323031995⟩), (true, ⟨false, 15494809118799783⟩), (true, ⟨false, 15494809016683677⟩), (true, ⟨false, 15494808965625624⟩), (true, ⟨false, 15494808940096598⟩), (true, ⟨false, 15494808927332085⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 42341042256686455⟩), (false, ⟨false, 38106938031017809⟩), (false, ⟨false, 35989885918183486⟩), (false, ⟨false, 35460622889974905⟩), (false, ⟨false, 35195991375870615⟩), (false, ⟨false, 35063675618818470⟩), (false, ⟨false, 34997517740292397⟩), (false, ⟨false, 34964438801029361⟩), (false, ⟨false, 34956169066213602⟩), (false, ⟨false, 34952034198805722⟩), (true, ⟨false, 33256388563600442⟩), (true, ⟨false, 24480230859372783⟩), (true, ⟨false, 20092152007258953⟩), (true, ⟨false, 17898112581202038⟩), (true, ⟨false, 16801092868173581⟩), (true, ⟨false, 16663965404045023⟩), (true, ⟨false, 16629683538012883⟩), (true, ⟨false, 16612542604996813⟩)], [(false, ⟨false, 34412434002077443⟩), (false, ⟨false, 34277533952895373⟩), (false, ⟨false, 34210083928304338⟩), (false, ⟨false, 34176358916008820⟩), (false, ⟨false, 34159496409861061⟩), (false, ⟨false, 34151065156787182⟩), (false, ⟨false, 34146849530250242⟩), (false, ⟨false, 34144741716981772⟩), (false, ⟨false, 34143687810347537⟩), (false, ⟨false, 34143160857030420⟩), (false, ⟨false, 34142897380371861⟩), (true, ⟨false, 16158307880070968⟩), (true, ⟨false, 15931190517608046⟩), (true, ⟨false, 15817631836376585⟩), (true, ⟨false, 15789242166068719⟩), (true, ⟨false, 15775047330914786⟩), (true, ⟨false, 15767949913337820⟩), (true, ⟨false, 15764401204549337⟩), (true, ⟨false, 15762626850155095⟩), (true, ⟨false, 15761739672957974⟩), (true, ⟨false, 15761296084359414⟩), (true, ⟨false, 15761074290060134⟩), (false, ⟨false, 34007865592860512⟩), (false, ⟨false, 33940349699104838⟩), (false, ⟨false, 33906591752227001⟩), (false, ⟨false, 33889712778788082⟩), (false, ⟨false, 33881273292068623⟩), (false, ⟨false, 33877053548708893⟩), (false, ⟨false, 33874943677029028⟩), (false, ⟨false, 33873888741189096⟩), (false, ⟨false, 33873361273269130⟩), (false, ⟨false, 33873097539309147⟩), (false, ⟨false, 33872965672329155⟩), (false, ⟨false, 33872899738839159⟩), (true, ⟨false, 15732573722602629⟩), (true, ⟨false, 15718323438873876⟩), (true, ⟨false, 15711198297009500⟩), (true, ⟨false, 15707635726077312⟩), (true, ⟨false, 15705854440611218⟩), (true, ⟨false, 15704963797878171⟩), (true, ⟨false, 15704518476511647⟩), (true, ⟨false, 15704295815828385⟩), (true, ⟨false, 15704184485486754⟩), (true, ⟨false, 15704128820315939⟩), (true, ⟨false, 15704100987730531⟩), (true, ⟨false, 15704087071437827⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p38_227 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ } t_bn_p38_227 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_228 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_228 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨1469, 25000⟩, a0U := ⟨2938, 25000⟩ } t_bn_p38_228 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_229 : SlimCountTreeJ := .split 4 t_bn_p38_227 t_bn_p38_228

private theorem ok_bn_p38_229 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_229 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨1469, 25000⟩, a0U := ⟨2938, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_227 ok_bn_p38_228

private def t_bn_p38_230 : SlimCountTreeJ := .split 2 t_bn_p38_226 t_bn_p38_229

private theorem ok_bn_p38_230 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_230 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_226 ok_bn_p38_229

private def t_bn_p38_231 : SlimCountTreeJ := .split 3 t_bn_p38_225 t_bn_p38_230

private theorem ok_bn_p38_231 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_231 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_225 ok_bn_p38_230

private def t_bn_p38_232 : SlimCountTreeJ := .split 0 t_bn_p38_222 t_bn_p38_231

private theorem ok_bn_p38_232 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_232 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_222 ok_bn_p38_231

private def t_bn_p38_233 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 55750702217832373⟩), (false, ⟨false, 55375859549305311⟩), (false, ⟨false, 55282148882173545⟩), (false, ⟨false, 55258721215390603⟩), (false, ⟨false, 55247007381999132⟩), (true, ⟨false, 15126781148866568⟩), (true, ⟨false, 11345085861649926⟩), (true, ⟨false, 9454238218041605⟩), (true, ⟨false, 8508814396237444⟩), (true, ⟨false, 8036102485335364⟩), (true, ⟨false, 7917924507609844⟩), (true, ⟨false, 7910538384001999⟩)], [(false, ⟨false, 54528802972184587⟩), (false, ⟨false, 54169700767277314⟩), (false, ⟨false, 53990149664823678⟩), (false, ⟨false, 53945261889210269⟩), (false, ⟨false, 53922818001403564⟩), (false, ⟨false, 53911596057500212⟩), (false, ⟨false, 53905985085548536⟩), (false, ⟨false, 53903179599572698⟩), (false, ⟨false, 53893269987488121⟩), (false, ⟨false, 53890792584466977⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61748184914265351⟩), (false, ⟨false, 58749443566048862⟩), (false, ⟨false, 57999758228994739⟩), (false, ⟨false, 57624915560467678⟩), (false, ⟨false, 57437494226204147⟩), (false, ⟨false, 57343783559072382⟩), (false, ⟨false, 57296928225506499⟩), (false, ⟨false, 57291071308810763⟩), (true, ⟨false, 15951547110887128⟩), (true, ⟨false, 11963660333165346⟩), (true, ⟨false, 9969716944304455⟩), (true, ⟨false, 9471231097089232⟩), (true, ⟨false, 9440075731638280⟩), (true, ⟨false, 9432286890275542⟩)], [(false, ⟨false, 56868092106190627⟩), (false, ⟨false, 56656602504880559⟩), (false, ⟨false, 56550857704225525⟩), (false, ⟨false, 56497985303898008⟩), (false, ⟨false, 56471549103734249⟩), (false, ⟨false, 56458331003652370⟩), (false, ⟨false, 56451721953611430⟩), (false, ⟨false, 56448417428590960⟩), (false, ⟨false, 56349255861375143⟩), (false, ⟨false, 56299675077767234⟩), (false, ⟨false, 56274884685963280⟩), (false, ⟨false, 56262489490061303⟩), (false, ⟨false, 56256291892110314⟩), (false, ⟨false, 56253193093134820⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 11669469], [0, 0, 0, 11481258], [0, 0, 0, 11293048], [0, 0, 0, 11104838], [0, 0, 0, 10916627]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩))))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_233 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_233 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_234 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 12)⟩, [], [6], 6, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.coupledZero 13)⟩, [], [4], 6, true⟩)))) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.coupled 13 ⟨[0, 0, 214461], [0, 0, 227936], [0, 0, 241410], [0, 0, 254885], [0, 0, 268359]⟩)⟩, [], [4], 4, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 7196341], [0, 0, 0, 7008130], [0, 0, 0, 6819920], [0, 0, 0, 6631710], [0, 0, 0, 6443499]⟩) (.active ⟨[0, 0, 225699, 0], [0, 0, 276117, 0], [0, 0, 326534, 0], [0, 0, 376951, 0], [0, 0, 427369, 0]⟩))⟩, [], [4], 3, true⟩))))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_234 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_234 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_235 : SlimCountTreeJ := .split 3 t_bn_p38_233 t_bn_p38_234

private theorem ok_bn_p38_235 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_235 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_233 ok_bn_p38_234

private def t_bn_p38_236 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_236 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_236 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_237 : SlimCountTreeJ := .split 2 t_bn_p38_235 t_bn_p38_236

private theorem ok_bn_p38_237 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_237 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_235 ok_bn_p38_236

private def t_bn_p38_238 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 57924935157092272⟩), (false, ⟨false, 54555847565850958⟩), (false, ⟨false, 52871303770230301⟩), (false, ⟨false, 52766019783004010⟩), (false, ⟨false, 52713377789390864⟩), (false, ⟨false, 52700217290987577⟩), (false, ⟨false, 52693637041785934⟩), (true, ⟨false, 13476350364965253⟩), (true, ⟨false, 6738175182482626⟩), (true, ⟨false, 5895903284672297⟩), (true, ⟨false, 5685335310219715⟩), (true, ⟨false, 5632693316606569⟩), (true, ⟨false, 5606372319799996⟩), (true, ⟨false, 5599792070598353⟩)], [(false, ⟨false, 51663005510578569⟩), (false, ⟨false, 51147689744974887⟩), (false, ⟨false, 51018860803573966⟩), (false, ⟨false, 50954446332873506⟩), (false, ⟨false, 50922239097523276⟩), (false, ⟨false, 50906135479848161⟩), (false, ⟨false, 50898083671010603⟩), (false, ⟨false, 50894057766591824⟩), (false, ⟨false, 50892044814382435⟩), (false, ⟨false, 50885752372954451⟩), (false, ⟨false, 50882606152240459⟩), (false, ⟨false, 50881033041883463⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 4 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 61921396906055501⟩), (false, ⟨false, 59009261553734087⟩), (false, ⟨false, 57553193877573380⟩), (false, ⟨false, 57189176958533203⟩), (false, ⟨false, 57143674843653181⟩), (false, ⟨false, 57132299314933175⟩), (false, ⟨false, 57126611550573172⟩), (true, ⟨false, 15268438377484171⟩), (true, ⟨false, 11451328783113128⟩), (true, ⟨false, 9542773985927606⟩), (true, ⟨false, 9065635286631225⟩), (true, ⟨false, 8946350611807130⟩), (true, ⟨false, 8886708274395082⟩), (true, ⟨false, 8871797690042070⟩), (true, ⟨false, 8864342397865564⟩)], [(false, ⟨false, 56334234878170287⟩), (false, ⟨false, 56136140710069565⟩), (false, ⟨false, 56037093626019204⟩), (false, ⟨false, 55987570083994024⟩), (false, ⟨false, 55962808312981434⟩), (false, ⟨false, 55956617870228286⟩), (false, ⟨false, 55953522648851712⟩), (false, ⟨false, 55950713826132785⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 1628697], [0, 0, 0, 2048053], [0, 0, 0, 2467409], [0, 0, 0, 2886766], [0, 0, 0, 3306122]⟩) (.active ⟨[0, 0, 0, 1589681], [0, 0, 0, 1170325], [0, 0, 0, 750969], [0, 0, 0, 331612], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 15882396540380533⟩), (true, ⟨false, 11911797405285399⟩), (true, ⟨false, 9926497837737832⟩), (true, ⟨false, 8933848053964049⟩), (true, ⟨false, 8809766830992326⟩), (true, ⟨false, 8747726219506464⟩), (true, ⟨false, 8739971143070731⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58748196131152456⟩), (false, ⟨false, 58682038252626383⟩), (false, ⟨false, 58648959313363346⟩), (false, ⟨false, 58632419843731828⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5954092304265078⟩), (true, ⟨false, 5755622560789575⟩), (true, ⟨false, 5730813842855137⟩)], [(false, ⟨false, 58143471772750072⟩), (false, ⟨false, 57898997737259194⟩), (false, ⟨false, 57776760719513755⟩), (false, ⟨false, 57715642210641036⟩), (false, ⟨false, 57685082956204676⟩), (false, ⟨false, 57669803328986496⟩), (false, ⟨false, 57662163515377406⟩), (false, ⟨false, 57658343608572861⟩), (false, ⟨false, 57656433655170589⟩), (false, ⟨false, 57643060250976942⟩), (false, ⟨false, 57636373548880119⟩), (false, ⟨false, 57634701873355913⟩)], (.coupled 13 ⟨[0, 0, 211028], [0, 0, 224492], [0, 0, 237955], [0, 0, 251419], [0, 0, 264882]⟩)⟩, [], [4], 4, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 15882396540380533⟩), (true, ⟨false, 11911797405285399⟩), (true, ⟨false, 9926497837737832⟩), (true, ⟨false, 8933848053964049⟩), (true, ⟨false, 8809766830992326⟩), (true, ⟨false, 8747726219506464⟩), (true, ⟨false, 8739971143070731⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58748196131152456⟩), (false, ⟨false, 58682038252626383⟩), (false, ⟨false, 58648959313363346⟩), (false, ⟨false, 58632419843731828⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5954092304265078⟩), (true, ⟨false, 5755622560789575⟩), (true, ⟨false, 5730813842855137⟩)], [(false, ⟨false, 58143471772750072⟩), (false, ⟨false, 57898997737259194⟩), (false, ⟨false, 57776760719513755⟩), (false, ⟨false, 57715642210641036⟩), (false, ⟨false, 57685082956204676⟩), (false, ⟨false, 57669803328986496⟩), (false, ⟨false, 57662163515377406⟩), (false, ⟨false, 57658343608572861⟩), (false, ⟨false, 57656433655170589⟩), (false, ⟨false, 57643060250976942⟩), (false, ⟨false, 57636373548880119⟩), (false, ⟨false, 57634701873355913⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 4125234], [0, 0, 0, 4334912], [0, 0, 0, 4544590], [0, 0, 0, 4754268], [0, 0, 0, 4963946]⟩) (.active ⟨[0, 0, 217875, 0], [0, 0, 268250, 0], [0, 0, 318626, 0], [0, 0, 369002, 0], [0, 0, 419378, 0]⟩))⟩, [], [4], 3, true⟩))))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p38_238 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_238 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_239 : SlimCountTreeJ := .split 0 t_bn_p38_237 t_bn_p38_238

private theorem ok_bn_p38_239 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_239 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_237 ok_bn_p38_238

private def t_bn_p38_240 : SlimCountTreeJ := .split 1 t_bn_p38_232 t_bn_p38_239

private theorem ok_bn_p38_240 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_240 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_232 ok_bn_p38_239

private def t_bn_p38_241 : SlimCountTreeJ := .split 3 t_bn_p38_219 t_bn_p38_240

private theorem ok_bn_p38_241 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_241 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_219 ok_bn_p38_240

private def t_bn_p38_242 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_242 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_242 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_243 : SlimCountTreeJ := .split 2 t_bn_p38_241 t_bn_p38_242

private theorem ok_bn_p38_243 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_243 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_241 ok_bn_p38_242

private def t_bn_p38_244 : SlimCountTreeJ := .split 1 t_bn_p38_216 t_bn_p38_243

private theorem ok_bn_p38_244 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_244 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_216 ok_bn_p38_243

private def t_bn_p38_245 : SlimCountTreeJ := .split 3 t_bn_p38_143 t_bn_p38_244

private theorem ok_bn_p38_245 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_245 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_143 ok_bn_p38_244

private def t_bn_p38_246 : SlimCountTreeJ := .split 1 t_bn_p38_86 t_bn_p38_245

private theorem ok_bn_p38_246 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_246 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_86 ok_bn_p38_245

private def t_bn_p38_247 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p38_247 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨212391, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_247 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_248 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_248 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_248 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_249 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p38_249 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_249 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_250 : SlimCountTreeJ := .split 1 t_bn_p38_248 t_bn_p38_249

private theorem ok_bn_p38_250 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_250 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 8000000⟩, lamU := ⟨637173, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 8000000⟩, lamU := ⟨849564, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_248 ok_bn_p38_249

private def t_bn_p38_251 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_251 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_251 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_252 : SlimCountTreeJ := .split 3 t_bn_p38_250 t_bn_p38_251

private theorem ok_bn_p38_252 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_252 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_250 ok_bn_p38_251

private def t_bn_p38_253 : SlimCountTreeJ := .split 1 t_bn_p38_247 t_bn_p38_252

private theorem ok_bn_p38_253 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_253 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨212391, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_247 ok_bn_p38_252

private def t_bn_p38_254 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p38_254 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_254 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_255 : SlimCountTreeJ := .split 3 t_bn_p38_253 t_bn_p38_254

private theorem ok_bn_p38_255 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_255 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_253 ok_bn_p38_254

private def t_bn_p38_256 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_256 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_256 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_257 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p38_257 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_257 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_258 : SlimCountTreeJ := .split 3 t_bn_p38_256 t_bn_p38_257

private theorem ok_bn_p38_258 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_258 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_256 ok_bn_p38_257

private def t_bn_p38_259 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_259 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_259 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_260 : SlimCountTreeJ := .split 2 t_bn_p38_258 t_bn_p38_259

private theorem ok_bn_p38_260 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_260 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_258 ok_bn_p38_259

private def t_bn_p38_261 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_261 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_261 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_262 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p38_262 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_262 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_263 : SlimCountTreeJ := .split 3 t_bn_p38_261 t_bn_p38_262

private theorem ok_bn_p38_263 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_263 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_261 ok_bn_p38_262

private def t_bn_p38_264 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p38_264 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_264 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_265 : SlimCountTreeJ := .split 2 t_bn_p38_263 t_bn_p38_264

private theorem ok_bn_p38_265 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_265 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_263 ok_bn_p38_264

private def t_bn_p38_266 : SlimCountTreeJ := .split 0 t_bn_p38_260 t_bn_p38_265

private theorem ok_bn_p38_266 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_266 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_260 ok_bn_p38_265

private def t_bn_p38_267 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4491478], [0, 0, 0, 5332490], [0, 0, 0, 6173502], [0, 0, 0, 7014515], [0, 0, 0, 7855527]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4470925], [0, 0, 0, 5312030], [0, 0, 0, 6153135], [0, 0, 0, 6994241], [0, 0, 0, 7835347]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_267 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_267 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_268 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5824889], [0, 0, 0, 5445744], [0, 0, 0, 5402441], [0, 0, 0, 5822947], [0, 0, 0, 6243454]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6243454], [0, 0, 0, 6663960], [0, 0, 0, 7084466], [0, 0, 0, 7504972], [0, 0, 0, 7925478]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5702265], [0, 0, 0, 5576535], [0, 0, 0, 6417547], [0, 0, 0, 7258560], [0, 0, 0, 8099572]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4540860], [0, 0, 0, 4961413], [0, 0, 0, 5381965], [0, 0, 0, 5802518], [0, 0, 0, 6223070]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6223070], [0, 0, 0, 6643623], [0, 0, 0, 7064176], [0, 0, 0, 7484729], [0, 0, 0, 7905282]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7838422], [0, 0, 0, 7321643], [0, 0, 0, 7649454], [0, 0, 0, 8228708], [0, 0, 0, 8807962]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8852750], [0, 0, 0, 9432004], [0, 0, 0, 10011258], [0, 0, 0, 10590512], [0, 0, 0, 11169766]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p38_268 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_268 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_269 : SlimCountTreeJ := .split 1 t_bn_p38_267 t_bn_p38_268

private theorem ok_bn_p38_269 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_269 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_267 ok_bn_p38_268

private def t_bn_p38_270 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5958478], [0, 0, 0, 6583742], [0, 0, 0, 7209006], [0, 0, 0, 7834271], [0, 0, 0, 8459535]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5941866], [0, 0, 0, 6567199], [0, 0, 0, 7192533], [0, 0, 0, 7817867], [0, 0, 0, 8443200]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p38_270 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_270 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_271 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5892326], [0, 0, 0, 6517590], [0, 0, 0, 7142854], [0, 0, 0, 7768119], [0, 0, 0, 8393383]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 4 (.split 4 (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) .leafJointInward)) (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4610697], [0, 0, 0, 5085169], [0, 0, 0, 5559641], [0, 0, 0, 6034114], [0, 0, 0, 6508586]⟩) (.active ⟨[0, 0, 308604, 0], [0, 0, 422598, 0], [0, 0, 536591, 0], [0, 0, 650585, 0], [0, 0, 764578, 0]⟩))⟩, [], [6], 2, true⟩)))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 5, true⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6061029], [0, 0, 0, 6373696], [0, 0, 0, 6686362], [0, 0, 0, 6999029], [0, 0, 0, 7311696]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p38_271 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_271 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_272 : SlimCountTreeJ := .split 1 t_bn_p38_270 t_bn_p38_271

private theorem ok_bn_p38_272 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_272 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_270 ok_bn_p38_271

private def t_bn_p38_273 : SlimCountTreeJ := .split 3 t_bn_p38_269 t_bn_p38_272

private theorem ok_bn_p38_273 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_273 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_269 ok_bn_p38_272

private def t_bn_p38_274 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_274 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_274 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_275 : SlimCountTreeJ := .split 2 t_bn_p38_273 t_bn_p38_274

private theorem ok_bn_p38_275 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_275 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_273 ok_bn_p38_274

private def t_bn_p38_276 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4448555], [0, 0, 0, 5289465], [0, 0, 0, 6130375], [0, 0, 0, 6971285], [0, 0, 0, 7812196]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4424401], [0, 0, 0, 5264828], [0, 0, 0, 6105256], [0, 0, 0, 6945684], [0, 0, 0, 7786112]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_276 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_276 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_277 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4518451], [0, 0, 0, 4938906], [0, 0, 0, 5359360], [0, 0, 0, 5779815], [0, 0, 0, 6200271]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6200271], [0, 0, 0, 6620726], [0, 0, 0, 7041181], [0, 0, 0, 7461636], [0, 0, 0, 7882091]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7819300], [0, 0, 0, 7308068], [0, 0, 0, 7615063], [0, 0, 0, 8194182], [0, 0, 0, 8773302]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8817934], [0, 0, 0, 9397054], [0, 0, 0, 9976173], [0, 0, 0, 10555292], [0, 0, 0, 11134412]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4518925], [0, 0, 0, 4939139], [0, 0, 0, 5359352], [0, 0, 0, 5779566], [0, 0, 0, 6199780]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7796778], [0, 0, 0, 7291193], [0, 0, 0, 7577787], [0, 0, 0, 8156574], [0, 0, 0, 8735361]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8779826], [0, 0, 0, 9358613], [0, 0, 0, 9937401], [0, 0, 0, 10516188], [0, 0, 0, 11094975]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p38_277 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_277 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_278 : SlimCountTreeJ := .split 1 t_bn_p38_276 t_bn_p38_277

private theorem ok_bn_p38_278 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_278 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_276 ok_bn_p38_277

private def t_bn_p38_279 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4, 6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p38_279 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_279 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_280 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 4 (.split 3 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6043745], [0, 0, 0, 6356339], [0, 0, 0, 6668933], [0, 0, 0, 6981527], [0, 0, 0, 7294121]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8022946], [0, 0, 0, 8863374], [0, 0, 0, 9703802], [0, 0, 0, 10544230], [0, 0, 0, 11384658]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p38_280 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_280 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_281 : SlimCountTreeJ := .split 1 t_bn_p38_279 t_bn_p38_280

private theorem ok_bn_p38_281 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_281 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2123910, 16000000⟩, lamU := ⟨2336301, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2336301, 16000000⟩, lamU := ⟨2548692, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_279 ok_bn_p38_280

private def t_bn_p38_282 : SlimCountTreeJ := .split 3 t_bn_p38_278 t_bn_p38_281

private theorem ok_bn_p38_282 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_282 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_278 ok_bn_p38_281

private def t_bn_p38_283 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.split 0 (.split 4 (.slim (.leaf ⟨⟨[(true, ⟨false, 68388308296819087⟩), (true, ⟨false, 64888212065564641⟩), (true, ⟨false, 63138163949937418⟩), (true, ⟨false, 62700651921030612⟩), (true, ⟨false, 62481895906577209⟩), (true, ⟨false, 62372517899350508⟩), (true, ⟨false, 62317828895737157⟩), (true, ⟨false, 62304156644833819⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4243161], [0, 0, 0, 5234201], [0, 0, 0, 6484577], [0, 0, 0, 7734954], [0, 0, 0, 8985331]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3139017], [0, 0, 0, 3860386], [0, 0, 0, 4809215], [0, 0, 0, 5758044], [0, 0, 0, 6706873]⟩) (.active ⟨[0, 0, 0, 164140], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) .leafJointInward)) (.split 4 (.slim (.leaf ⟨⟨[(true, ⟨false, 68235349906505122⟩), (true, ⟨false, 64718555584467770⟩), (true, ⟨false, 63839357003958432⟩), (true, ⟨false, 63399757713703763⟩), (true, ⟨false, 63179958068576428⟩), (true, ⟨false, 63070058246012761⟩), (true, ⟨false, 63015108334730927⟩), (true, ⟨false, 62987633379090010⟩), (true, ⟨false, 62973895901269552⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4224247], [0, 0, 0, 5215121], [0, 0, 0, 6464780], [0, 0, 0, 7714440], [0, 0, 0, 8964099]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[(true, ⟨false, 51123549410652039⟩), (true, ⟨false, 47987332989577646⟩), (true, ⟨false, 47203278884309048⟩), (true, ⟨false, 46811251831674749⟩), (true, ⟨false, 46615238305357599⟩), (true, ⟨false, 46566234923778311⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)) .leafJointInward))) .leafJointInward) (.split 2 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 50317688982752590⟩), (false, ⟨false, 48262082085577161⟩), (false, ⟨false, 47234278636989447⟩), (false, ⟨false, 46720376912695590⟩), (false, ⟨false, 46463426050548661⟩), (false, ⟨false, 46334950619475197⟩), (false, ⟨false, 46270712903938465⟩), (false, ⟨false, 46238594046170099⟩), (false, ⟨false, 46222534617285916⟩), (true, ⟨false, 42832008699169171⟩), (true, ⟨false, 40776401801993742⟩), (true, ⟨false, 40262500077699885⟩), (true, ⟨false, 40005549215552956⟩), (true, ⟨false, 39877073784479492⟩), (true, ⟨false, 39812836068942760⟩), (true, ⟨false, 39780717211174394⟩), (true, ⟨false, 39764657782290211⟩), (true, ⟨false, 39756628067848119⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4415856], [0, 0, 0, 4980108], [0, 0, 0, 6230484], [0, 0, 0, 7480861], [0, 0, 0, 8731238]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50494356722607013⟩), (false, ⟨false, 48416666357949781⟩), (false, ⟨false, 47377821175621165⟩), (false, ⟨false, 47247965527830088⟩), (true, ⟨false, 42655340959314748⟩), (true, ⟨false, 40577650594657516⟩), (true, ⟨false, 40512722770761977⟩), (true, ⟨false, 40480258858814208⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4394626], [0, 0, 0, 4952281], [0, 0, 0, 6201941], [0, 0, 0, 7451600], [0, 0, 0, 8701260]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_283 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_283 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_284 : SlimCountTreeJ := .split 2 t_bn_p38_282 t_bn_p38_283

private theorem ok_bn_p38_284 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_284 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_282 ok_bn_p38_283

private def t_bn_p38_285 : SlimCountTreeJ := .split 0 t_bn_p38_275 t_bn_p38_284

private theorem ok_bn_p38_285 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_285 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_275 ok_bn_p38_284

private def t_bn_p38_286 : SlimCountTreeJ := .split 1 t_bn_p38_266 t_bn_p38_285

private theorem ok_bn_p38_286 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_286 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_266 ok_bn_p38_285

private def t_bn_p38_287 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_287 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_287 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_288 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_288 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_288 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_289 : SlimCountTreeJ := .split 0 t_bn_p38_287 t_bn_p38_288

private theorem ok_bn_p38_289 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_289 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_287 ok_bn_p38_288

private def t_bn_p38_290 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p38_290 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_290 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_291 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_291 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_291 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_292 : SlimCountTreeJ := .split 3 t_bn_p38_290 t_bn_p38_291

private theorem ok_bn_p38_292 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_292 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_290 ok_bn_p38_291

private def t_bn_p38_293 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_293 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_293 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_294 : SlimCountTreeJ := .split 2 t_bn_p38_292 t_bn_p38_293

private theorem ok_bn_p38_294 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_294 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_292 ok_bn_p38_293

private def t_bn_p38_295 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_295 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_295 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_296 : SlimCountTreeJ :=
  (.split 2 (.split 0 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) .leafJointInward)) (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p38_296 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1469, 50000⟩ } t_bn_p38_296 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_297 : SlimCountTreeJ :=
  (.split 2 (.split 0 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 42341042256686455⟩), (false, ⟨false, 38106938031017809⟩), (false, ⟨false, 37577675002809228⟩), (false, ⟨false, 37313043488704937⟩), (false, ⟨false, 37180727731652792⟩), (false, ⟨false, 37114569853126719⟩), (false, ⟨false, 37098030383495201⟩), (true, ⟨false, 42832008699169171⟩), (true, ⟨false, 34609581110467458⟩), (true, ⟨false, 30498367316116601⟩), (true, ⟨false, 29984465591822744⟩), (true, ⟨false, 29855990160749279⟩), (true, ⟨false, 29839930731865096⟩), (true, ⟨false, 29831901017423004⟩)], [], (.ownSingle 1)⟩, [], [6], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 4 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p38_297 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨1469, 50000⟩, a0U := ⟨2938, 50000⟩ } t_bn_p38_297 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_298 : SlimCountTreeJ := .split 4 t_bn_p38_296 t_bn_p38_297

private theorem ok_bn_p38_298 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ } t_bn_p38_298 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1469, 50000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨1469, 50000⟩, a0U := ⟨2938, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_296 ok_bn_p38_297

private def t_bn_p38_299 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_299 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨1469, 25000⟩, a0U := ⟨2938, 25000⟩ } t_bn_p38_299 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_300 : SlimCountTreeJ := .split 4 t_bn_p38_298 t_bn_p38_299

private theorem ok_bn_p38_300 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_300 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨1469, 25000⟩, a0U := ⟨2938, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_298 ok_bn_p38_299

private def t_bn_p38_301 : SlimCountTreeJ := .split 2 t_bn_p38_295 t_bn_p38_300

private theorem ok_bn_p38_301 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_301 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_295 ok_bn_p38_300

private def t_bn_p38_302 : SlimCountTreeJ := .split 0 t_bn_p38_294 t_bn_p38_301

private theorem ok_bn_p38_302 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_302 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_294 ok_bn_p38_301

private def t_bn_p38_303 : SlimCountTreeJ := .split 1 t_bn_p38_289 t_bn_p38_302

private theorem ok_bn_p38_303 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_303 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_289 ok_bn_p38_302

private def t_bn_p38_304 : SlimCountTreeJ := .split 3 t_bn_p38_286 t_bn_p38_303

private theorem ok_bn_p38_304 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_304 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_286 ok_bn_p38_303

private def t_bn_p38_305 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4409324], [0, 0, 0, 4070032], [0, 0, 0, 4694100], [0, 0, 0, 5318168], [0, 0, 0, 5942236]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4485147], [0, 0, 0, 4205291], [0, 0, 0, 4231870], [0, 0, 0, 4543904], [0, 0, 0, 4855937]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64392860343104855⟩), (false, ⟨false, 62716456709308118⟩), (false, ⟨false, 62690262902530043⟩), (false, ⟨false, 62677165999141006⟩), (true, ⟨false, 19762124177597983⟩), (true, ⟨false, 17291858655398235⟩), (true, ⟨false, 16056725894298361⟩), (true, ⟨false, 15902334299160876⟩), (true, ⟨false, 15825138501592134⟩), (true, ⟨false, 15815489026896041⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 3718164], [0, 0, 0, 3954946], [0, 0, 0, 4191728], [0, 0, 0, 4428510], [0, 0, 0, 4665292]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4509174], [0, 0, 0, 4982738], [0, 0, 0, 5456302], [0, 0, 0, 5929866], [0, 0, 0, 6403430]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 4 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 64392860343104855⟩), (false, ⟨false, 62716456709308118⟩), (false, ⟨false, 62690262902530043⟩), (false, ⟨false, 62677165999141006⟩), (true, ⟨false, 19762124177597983⟩), (true, ⟨false, 17291858655398235⟩), (true, ⟨false, 16056725894298361⟩), (true, ⟨false, 15902334299160876⟩), (true, ⟨false, 15825138501592134⟩), (true, ⟨false, 15815489026896041⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 4665292], [0, 0, 0, 4902074], [0, 0, 0, 5138856], [0, 0, 0, 5375638], [0, 0, 0, 5612420]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5579110], [0, 0, 0, 5815892], [0, 0, 0, 6052674], [0, 0, 0, 6289456], [0, 0, 0, 6526238]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))) .leafJointInward))

private theorem ok_bn_p38_305 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_305 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_306 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 73139872824309611⟩), (false, ⟨false, 70254456586035783⟩), (false, ⟨false, 69533102526467326⟩), (false, ⟨false, 69442933269021268⟩), (false, ⟨false, 69397848640298239⟩), (true, ⟨false, 34624994859285936⟩), (true, ⟨false, 28854162382738280⟩), (true, ⟨false, 25968746144464452⟩), (true, ⟨false, 24526038025327538⟩), (true, ⟨false, 23804683965759081⟩), (true, ⟨false, 23444006935974852⟩), (true, ⟨false, 23263668421082738⟩), (true, ⟨false, 23173499163636681⟩), (true, ⟨false, 23150956849275166⟩), (true, ⟨false, 23139685692094409⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 3543476], [0, 0, 0, 4167030], [0, 0, 0, 4790584], [0, 0, 0, 5414139], [0, 0, 0, 6037693]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))

private theorem ok_bn_p38_306 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2548692, 16000000⟩, lamU := ⟨2761083, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_306 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_307 : SlimCountTreeJ :=
  (.slim (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 64474061867207709⟩), (false, ⟨false, 63656160431335054⟩), (false, ⟨false, 63451685072366890⟩), (false, ⟨false, 63400566232624849⟩), (false, ⟨false, 63387786522689338⟩), (false, ⟨false, 63381396667721583⟩), (true, ⟨false, 19437318081186567⟩), (true, ⟨false, 17007653321038246⟩), (true, ⟨false, 16400237131001165⟩), (true, ⟨false, 16096529035982625⟩), (true, ⟨false, 16020602012227990⟩), (true, ⟨false, 15982638500350672⟩), (true, ⟨false, 15963656744412013⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4633299], [0, 0, 0, 4496407], [0, 0, 0, 4359516], [0, 0, 0, 4222624], [0, 0, 0, 4234208]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4343002], [0, 0, 0, 4498891], [0, 0, 0, 4654779], [0, 0, 0, 4810668], [0, 0, 0, 4966557]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63511563385029683⟩), (false, ⟨false, 63379247627977537⟩), (true, ⟨false, 14819103558561379⟩), (true, ⟨false, 11114327668921034⟩), (true, ⟨false, 10188133696510947⟩), (true, ⟨false, 9725036710305904⟩), (true, ⟨false, 9609262463754643⟩), (true, ⟨false, 9551375340479012⟩), (true, ⟨false, 9522431778841197⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4234227], [0, 0, 0, 4390115], [0, 0, 0, 4546004], [0, 0, 0, 4701893], [0, 0, 0, 4857781]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))))

private theorem ok_bn_p38_307 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ } t_bn_p38_307 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_308 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_308 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1469, 50000⟩ } t_bn_p38_308 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_309 : SlimCountTreeJ :=
  (.slim (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4966557], [0, 0, 0, 5122445], [0, 0, 0, 5278334], [0, 0, 0, 5434223], [0, 0, 0, 5590111]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 14819103558561379⟩), (true, ⟨false, 11114327668921034⟩), (true, ⟨false, 10188133696510947⟩), (true, ⟨false, 9725036710305904⟩), (true, ⟨false, 9493488217203382⟩), (true, ⟨false, 9464544655565566⟩), (true, ⟨false, 9457308765156112⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4893276], [0, 0, 0, 4971221], [0, 0, 0, 5049165], [0, 0, 0, 5127109], [0, 0, 0, 5205054]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 416285], [0, 0, 423017], [0, 0, 429748], [0, 0, 436480], [0, 0, 443212]⟩)⟩, [], [6], 4, true⟩)) (.split 4 (.split 0 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5209805], [0, 0, 0, 5287953], [0, 0, 0, 5366102], [0, 0, 0, 5444251], [0, 0, 0, 5522399]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5190705], [0, 0, 0, 5268809], [0, 0, 0, 5346912], [0, 0, 0, 5425016], [0, 0, 0, 5503120]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 443212], [0, 0, 449944], [0, 0, 456675], [0, 0, 463407], [0, 0, 470139]⟩)⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p38_309 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨34, 64⟩, uShiftU := ⟨35, 64⟩, a0L := ⟨1469, 50000⟩, a0U := ⟨2938, 50000⟩ } t_bn_p38_309 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_310 : SlimCountTreeJ :=
  (.slim (.split 4 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4241970], [0, 0, 0, 4360263], [0, 0, 0, 4478557], [0, 0, 0, 4596851], [0, 0, 0, 4715144]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 3 (.split 4 (.split 0 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5522399], [0, 0, 0, 5600548], [0, 0, 0, 5678696], [0, 0, 0, 5756845], [0, 0, 0, 5834993]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5503120], [0, 0, 0, 5581223], [0, 0, 0, 5659327], [0, 0, 0, 5737431], [0, 0, 0, 5815535]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 470139], [0, 0, 476871], [0, 0, 483602], [0, 0, 490334], [0, 0, 497066]⟩)⟩, [], [6], 4, true⟩)) (.split 4 (.split 0 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5834993], [0, 0, 0, 5913142], [0, 0, 0, 5991290], [0, 0, 0, 6069439], [0, 0, 0, 6147587]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5815535], [0, 0, 0, 5893638], [0, 0, 0, 5971742], [0, 0, 0, 6049846], [0, 0, 0, 6127949]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 369552], [0, 0, 374556], [0, 0, 379561], [0, 0, 384566], [0, 0, 389571]⟩)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_310 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨35, 64⟩, uShiftU := ⟨36, 64⟩, a0L := ⟨1469, 50000⟩, a0U := ⟨2938, 50000⟩ } t_bn_p38_310 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_311 : SlimCountTreeJ := .split 3 t_bn_p38_309 t_bn_p38_310

private theorem ok_bn_p38_311 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨1469, 50000⟩, a0U := ⟨2938, 50000⟩ } t_bn_p38_311 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨34, 64⟩, uShiftU := ⟨35, 64⟩, a0L := ⟨1469, 50000⟩, a0U := ⟨2938, 50000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨35, 64⟩, uShiftU := ⟨36, 64⟩, a0L := ⟨1469, 50000⟩, a0U := ⟨2938, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_309 ok_bn_p38_310

private def t_bn_p38_312 : SlimCountTreeJ := .split 4 t_bn_p38_308 t_bn_p38_311

private theorem ok_bn_p38_312 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ } t_bn_p38_312 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1469, 50000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨1469, 50000⟩, a0U := ⟨2938, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_308 ok_bn_p38_311

private def t_bn_p38_313 : SlimCountTreeJ := .split 3 t_bn_p38_307 t_bn_p38_312

private theorem ok_bn_p38_313 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ } t_bn_p38_313 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_307 ok_bn_p38_312

private def t_bn_p38_314 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_314 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨1469, 25000⟩, a0U := ⟨2938, 25000⟩ } t_bn_p38_314 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_315 : SlimCountTreeJ := .split 4 t_bn_p38_313 t_bn_p38_314

private theorem ok_bn_p38_315 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_315 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨1469, 25000⟩, a0U := ⟨2938, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_313 ok_bn_p38_314

private def t_bn_p38_316 : SlimCountTreeJ := .split 1 t_bn_p38_306 t_bn_p38_315

private theorem ok_bn_p38_316 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_316 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2548692, 16000000⟩, lamU := ⟨2761083, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_306 ok_bn_p38_315

private def t_bn_p38_317 : SlimCountTreeJ :=
  (.split 4 (.split 0 (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[(true, ⟨false, 34169110475818254⟩), (true, ⟨false, 24936591815481689⟩), (true, ⟨false, 20320332485313406⟩), (true, ⟨false, 18012202820229265⟩), (true, ⟨false, 17435170403958229⟩), (true, ⟨false, 17363041351924349⟩), (true, ⟨false, 17354025220420114⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[(true, ⟨false, 33936501939740935⟩), (true, ⟨false, 24715655427154253⟩), (true, ⟨false, 20105232170860912⟩), (true, ⟨false, 17800020542714242⟩), (true, ⟨false, 17727982679334658⟩), (true, ⟨false, 17691963747644866⟩), (true, ⟨false, 17673954281799970⟩), (true, ⟨false, 17664949548877522⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 42341042256686455⟩), (false, ⟨false, 38106938031017809⟩), (false, ⟨false, 35989885918183486⟩), (false, ⟨false, 35460622889974905⟩), (false, ⟨false, 35195991375870615⟩), (false, ⟨false, 35063675618818470⟩), (false, ⟨false, 34997517740292397⟩), (false, ⟨false, 34964438801029361⟩), (false, ⟨false, 34956169066213602⟩), (false, ⟨false, 34952034198805722⟩), (true, ⟨false, 33256388563600442⟩), (true, ⟨false, 24480230859372783⟩), (true, ⟨false, 20092152007258953⟩), (true, ⟨false, 17898112581202038⟩), (true, ⟨false, 16801092868173581⟩), (true, ⟨false, 16663965404045023⟩), (true, ⟨false, 16629683538012883⟩), (true, ⟨false, 16612542604996813⟩)], [(false, ⟨false, 34412434002077443⟩), (false, ⟨false, 34277533952895373⟩), (false, ⟨false, 34210083928304338⟩), (false, ⟨false, 34176358916008820⟩), (false, ⟨false, 34159496409861061⟩), (false, ⟨false, 34151065156787182⟩), (false, ⟨false, 34146849530250242⟩), (false, ⟨false, 34144741716981772⟩), (false, ⟨false, 34143687810347537⟩), (false, ⟨false, 34143160857030420⟩), (false, ⟨false, 34142897380371861⟩), (true, ⟨false, 16158307880070968⟩), (true, ⟨false, 15931190517608046⟩), (true, ⟨false, 15817631836376585⟩), (true, ⟨false, 15789242166068719⟩), (true, ⟨false, 15775047330914786⟩), (true, ⟨false, 15767949913337820⟩), (true, ⟨false, 15764401204549337⟩), (true, ⟨false, 15762626850155095⟩), (true, ⟨false, 15761739672957974⟩), (true, ⟨false, 15761296084359414⟩), (true, ⟨false, 15761074290060134⟩), (false, ⟨false, 34007865592860512⟩), (false, ⟨false, 33940349699104838⟩), (false, ⟨false, 33906591752227001⟩), (false, ⟨false, 33889712778788082⟩), (false, ⟨false, 33881273292068623⟩), (false, ⟨false, 33877053548708893⟩), (false, ⟨false, 33874943677029028⟩), (false, ⟨false, 33873888741189096⟩), (false, ⟨false, 33873361273269130⟩), (false, ⟨false, 33873097539309147⟩), (false, ⟨false, 33872965672329155⟩), (false, ⟨false, 33872899738839159⟩), (true, ⟨false, 15732573722602629⟩), (true, ⟨false, 15718323438873876⟩), (true, ⟨false, 15711198297009500⟩), (true, ⟨false, 15707635726077312⟩), (true, ⟨false, 15705854440611218⟩), (true, ⟨false, 15704963797878171⟩), (true, ⟨false, 15704518476511647⟩), (true, ⟨false, 15704295815828385⟩), (true, ⟨false, 15704184485486754⟩), (true, ⟨false, 15704128820315939⟩), (true, ⟨false, 15704100987730531⟩), (true, ⟨false, 15704087071437827⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 42341042256686455⟩), (false, ⟨false, 38106938031017809⟩), (false, ⟨false, 35989885918183486⟩), (false, ⟨false, 35857570161131340⟩), (false, ⟨false, 35841030691499821⟩), (false, ⟨false, 35832760956684062⟩), (true, ⟨false, 33151756443311666⟩), (true, ⟨false, 24323282678939619⟩), (true, ⟨false, 19909045796753595⟩), (true, ⟨false, 17701927355660583⟩), (true, ⟨false, 17150147745387330⟩)], [(false, ⟨false, 35587770062767199⟩), (false, ⟨false, 35465274615808768⟩), (false, ⟨false, 35404026892329552⟩), (false, ⟨false, 35373403030589944⟩), (false, ⟨false, 35358091099720140⟩), (false, ⟨false, 35350435134285238⟩), (false, ⟨false, 35346607151567787⟩), (false, ⟨false, 35344693160209062⟩), (false, ⟨false, 35343736164529699⟩), (false, ⟨false, 35343257666690018⟩), (true, ⟨false, 16943230391534860⟩), (true, ⟨false, 16839771714608625⟩), (true, ⟨false, 16813907045377066⟩), (true, ⟨false, 16800974710761286⟩), (true, ⟨false, 16794508543453396⟩), (true, ⟨false, 16791275459799451⟩), (true, ⟨false, 16789658917972479⟩), (true, ⟨false, 16788850647058993⟩), (true, ⟨false, 16788446511602250⟩), (false, ⟨false, 35251356175356214⟩), (false, ⟨false, 35205405429689312⟩), (false, ⟨false, 35182430056855861⟩), (false, ⟨false, 35170942370439136⟩), (false, ⟨false, 35165198527230773⟩), (false, ⟨false, 35162326605626592⟩), (false, ⟨false, 35160890644824501⟩), (false, ⟨false, 35160172664423456⟩), (false, ⟨false, 35159813674222933⟩), (true, ⟨false, 16748020336694916⟩), (true, ⟨false, 16727807249241249⟩), (true, ⟨false, 16717700705514415⟩), (true, ⟨false, 16715174069582706⟩), (true, ⟨false, 16713910751616852⟩), (true, ⟨false, 16713279092633925⟩), (true, ⟨false, 16712963263142461⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p38_317 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ } t_bn_p38_317 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_318 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_318 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨1469, 25000⟩, a0U := ⟨2938, 25000⟩ } t_bn_p38_318 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_319 : SlimCountTreeJ := .split 4 t_bn_p38_317 t_bn_p38_318

private theorem ok_bn_p38_319 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_319 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨1469, 25000⟩, a0U := ⟨2938, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_317 ok_bn_p38_318

private def t_bn_p38_320 : SlimCountTreeJ := .split 2 t_bn_p38_316 t_bn_p38_319

private theorem ok_bn_p38_320 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_320 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_316 ok_bn_p38_319

private def t_bn_p38_321 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4481248], [0, 0, 0, 4954423], [0, 0, 0, 5427598], [0, 0, 0, 5900773], [0, 0, 0, 6373947]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))

private theorem ok_bn_p38_321 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2548692, 16000000⟩, lamU := ⟨2761083, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_321 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_322 : SlimCountTreeJ :=
  (.slim (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4715144], [0, 0, 0, 4833438], [0, 0, 0, 4951732], [0, 0, 0, 5070025], [0, 0, 0, 5188319]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 3 (.split 4 (.split 0 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6147587], [0, 0, 0, 6225736], [0, 0, 0, 6303885], [0, 0, 0, 6382033], [0, 0, 0, 6460182]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6127949], [0, 0, 0, 6206053], [0, 0, 0, 6284157], [0, 0, 0, 6362261], [0, 0, 0, 6440364]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 389571], [0, 0, 394576], [0, 0, 399581], [0, 0, 404585], [0, 0, 409590]⟩)⟩, [], [4], 4, true⟩)) (.split 4 (.split 0 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4902209], [0, 0, 0, 4961511], [0, 0, 0, 5020813], [0, 0, 0, 5080115], [0, 0, 0, 5139416]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4887171], [0, 0, 0, 4946439], [0, 0, 0, 5005707], [0, 0, 0, 5064975], [0, 0, 0, 5124242]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 409590], [0, 0, 414595], [0, 0, 419600], [0, 0, 424605], [0, 0, 429610]⟩)⟩, [], [4], 4, true⟩)))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5188319], [0, 0, 0, 5306613], [0, 0, 0, 5424907], [0, 0, 0, 5543200], [0, 0, 0, 5661494]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 14819103558561379⟩), (true, ⟨false, 11114327668921034⟩), (true, ⟨false, 10188133696510947⟩), (true, ⟨false, 9725036710305904⟩), (true, ⟨false, 9493488217203382⟩), (true, ⟨false, 9464544655565566⟩), (true, ⟨false, 9457308765156112⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3964898], [0, 0, 0, 4010587], [0, 0, 0, 4056277], [0, 0, 0, 4101966], [0, 0, 0, 4147656]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 429610], [0, 0, 434614], [0, 0, 439619], [0, 0, 444624], [0, 0, 449629]⟩)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4104700], [0, 0, 0, 4150390], [0, 0, 0, 4196079], [0, 0, 0, 4241769], [0, 0, 0, 4287458]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))))))

private theorem ok_bn_p38_322 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ } t_bn_p38_322 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_323 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4287458], [0, 0, 0, 4470216], [0, 0, 0, 4652975], [0, 0, 0, 4835733], [0, 0, 0, 5018491]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))

private theorem ok_bn_p38_323 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ } t_bn_p38_323 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_324 : SlimCountTreeJ := .split 3 t_bn_p38_322 t_bn_p38_323

private theorem ok_bn_p38_324 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ } t_bn_p38_324 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_322 ok_bn_p38_323

private def t_bn_p38_325 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_325 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨1469, 25000⟩, a0U := ⟨2938, 25000⟩ } t_bn_p38_325 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_326 : SlimCountTreeJ := .split 4 t_bn_p38_324 t_bn_p38_325

private theorem ok_bn_p38_326 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_326 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨1469, 25000⟩, a0U := ⟨2938, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_324 ok_bn_p38_325

private def t_bn_p38_327 : SlimCountTreeJ := .split 1 t_bn_p38_321 t_bn_p38_326

private theorem ok_bn_p38_327 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_327 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2548692, 16000000⟩, lamU := ⟨2761083, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2761083, 16000000⟩, lamU := ⟨2973474, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_321 ok_bn_p38_326

private def t_bn_p38_328 : SlimCountTreeJ :=
  (.split 4 (.split 0 (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[(true, ⟨false, 34169110475818254⟩), (true, ⟨false, 24936591815481689⟩), (true, ⟨false, 20320332485313406⟩), (true, ⟨false, 18012202820229265⟩), (true, ⟨false, 17435170403958229⟩), (true, ⟨false, 17363041351924349⟩), (true, ⟨false, 17354025220420114⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[(true, ⟨false, 33936501939740935⟩), (true, ⟨false, 24715655427154253⟩), (true, ⟨false, 20105232170860912⟩), (true, ⟨false, 17800020542714242⟩), (true, ⟨false, 17727982679334658⟩), (true, ⟨false, 17691963747644866⟩), (true, ⟨false, 17673954281799970⟩), (true, ⟨false, 17664949548877522⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 42341042256686455⟩), (false, ⟨false, 38106938031017809⟩), (false, ⟨false, 35989885918183486⟩), (false, ⟨false, 35460622889974905⟩), (false, ⟨false, 35195991375870615⟩), (false, ⟨false, 35063675618818470⟩), (false, ⟨false, 34997517740292397⟩), (false, ⟨false, 34964438801029361⟩), (false, ⟨false, 34956169066213602⟩), (false, ⟨false, 34952034198805722⟩), (true, ⟨false, 33256388563600442⟩), (true, ⟨false, 24480230859372783⟩), (true, ⟨false, 20092152007258953⟩), (true, ⟨false, 17898112581202038⟩), (true, ⟨false, 16801092868173581⟩), (true, ⟨false, 16663965404045023⟩), (true, ⟨false, 16629683538012883⟩), (true, ⟨false, 16612542604996813⟩)], [(false, ⟨false, 34412434002077443⟩), (false, ⟨false, 34277533952895373⟩), (false, ⟨false, 34210083928304338⟩), (false, ⟨false, 34176358916008820⟩), (false, ⟨false, 34159496409861061⟩), (false, ⟨false, 34151065156787182⟩), (false, ⟨false, 34146849530250242⟩), (false, ⟨false, 34144741716981772⟩), (false, ⟨false, 34143687810347537⟩), (false, ⟨false, 34143160857030420⟩), (false, ⟨false, 34142897380371861⟩), (true, ⟨false, 16158307880070968⟩), (true, ⟨false, 15931190517608046⟩), (true, ⟨false, 15817631836376585⟩), (true, ⟨false, 15789242166068719⟩), (true, ⟨false, 15775047330914786⟩), (true, ⟨false, 15767949913337820⟩), (true, ⟨false, 15764401204549337⟩), (true, ⟨false, 15762626850155095⟩), (true, ⟨false, 15761739672957974⟩), (true, ⟨false, 15761296084359414⟩), (true, ⟨false, 15761074290060134⟩), (false, ⟨false, 34007865592860512⟩), (false, ⟨false, 33940349699104838⟩), (false, ⟨false, 33906591752227001⟩), (false, ⟨false, 33889712778788082⟩), (false, ⟨false, 33881273292068623⟩), (false, ⟨false, 33877053548708893⟩), (false, ⟨false, 33874943677029028⟩), (false, ⟨false, 33873888741189096⟩), (false, ⟨false, 33873361273269130⟩), (false, ⟨false, 33873097539309147⟩), (false, ⟨false, 33872965672329155⟩), (false, ⟨false, 33872899738839159⟩), (true, ⟨false, 15732573722602629⟩), (true, ⟨false, 15718323438873876⟩), (true, ⟨false, 15711198297009500⟩), (true, ⟨false, 15707635726077312⟩), (true, ⟨false, 15705854440611218⟩), (true, ⟨false, 15704963797878171⟩), (true, ⟨false, 15704518476511647⟩), (true, ⟨false, 15704295815828385⟩), (true, ⟨false, 15704184485486754⟩), (true, ⟨false, 15704128820315939⟩), (true, ⟨false, 15704100987730531⟩), (true, ⟨false, 15704087071437827⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 42341042256686455⟩), (false, ⟨false, 38106938031017809⟩), (false, ⟨false, 35989885918183486⟩), (false, ⟨false, 35857570161131340⟩), (false, ⟨false, 35841030691499821⟩), (false, ⟨false, 35832760956684062⟩), (true, ⟨false, 33151756443311666⟩), (true, ⟨false, 24323282678939619⟩), (true, ⟨false, 19909045796753595⟩), (true, ⟨false, 17701927355660583⟩), (true, ⟨false, 17150147745387330⟩)], [(false, ⟨false, 35587770062767199⟩), (false, ⟨false, 35465274615808768⟩), (false, ⟨false, 35404026892329552⟩), (false, ⟨false, 35373403030589944⟩), (false, ⟨false, 35358091099720140⟩), (false, ⟨false, 35350435134285238⟩), (false, ⟨false, 35346607151567787⟩), (false, ⟨false, 35344693160209062⟩), (false, ⟨false, 35343736164529699⟩), (false, ⟨false, 35343257666690018⟩), (true, ⟨false, 16943230391534860⟩), (true, ⟨false, 16839771714608625⟩), (true, ⟨false, 16813907045377066⟩), (true, ⟨false, 16800974710761286⟩), (true, ⟨false, 16794508543453396⟩), (true, ⟨false, 16791275459799451⟩), (true, ⟨false, 16789658917972479⟩), (true, ⟨false, 16788850647058993⟩), (true, ⟨false, 16788446511602250⟩), (false, ⟨false, 35251356175356214⟩), (false, ⟨false, 35205405429689312⟩), (false, ⟨false, 35182430056855861⟩), (false, ⟨false, 35170942370439136⟩), (false, ⟨false, 35165198527230773⟩), (false, ⟨false, 35162326605626592⟩), (false, ⟨false, 35160890644824501⟩), (false, ⟨false, 35160172664423456⟩), (false, ⟨false, 35159813674222933⟩), (true, ⟨false, 16748020336694916⟩), (true, ⟨false, 16727807249241249⟩), (true, ⟨false, 16717700705514415⟩), (true, ⟨false, 16715174069582706⟩), (true, ⟨false, 16713910751616852⟩), (true, ⟨false, 16713279092633925⟩), (true, ⟨false, 16712963263142461⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p38_328 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ } t_bn_p38_328 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_329 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_329 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨1469, 25000⟩, a0U := ⟨2938, 25000⟩ } t_bn_p38_329 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_330 : SlimCountTreeJ := .split 4 t_bn_p38_328 t_bn_p38_329

private theorem ok_bn_p38_330 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_330 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨1469, 25000⟩, a0U := ⟨2938, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_328 ok_bn_p38_329

private def t_bn_p38_331 : SlimCountTreeJ := .split 2 t_bn_p38_327 t_bn_p38_330

private theorem ok_bn_p38_331 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_331 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_327 ok_bn_p38_330

private def t_bn_p38_332 : SlimCountTreeJ := .split 3 t_bn_p38_320 t_bn_p38_331

private theorem ok_bn_p38_332 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_332 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_320 ok_bn_p38_331

private def t_bn_p38_333 : SlimCountTreeJ := .split 0 t_bn_p38_305 t_bn_p38_332

private theorem ok_bn_p38_333 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_333 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_305 ok_bn_p38_332

private def t_bn_p38_334 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 6443499], [0, 0, 0, 6255289], [0, 0, 0, 6067078], [0, 0, 0, 5878868], [0, 0, 0, 5858189]⟩) (.active ⟨[0, 0, 427369, 0], [0, 0, 477786, 0], [0, 0, 528203, 0], [0, 0, 578620, 0], [0, 0, 629038, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 5858189], [0, 0, 0, 6068040], [0, 0, 0, 6277891], [0, 0, 0, 6487741], [0, 0, 0, 6697592]⟩) (.active ⟨[0, 0, 629038, 0], [0, 0, 679455, 0], [0, 0, 729872, 0], [0, 0, 780290, 0], [0, 0, 830707, 0]⟩))⟩, [], [6], 4, true⟩)))) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 4979434], [0, 0, 0, 5135451], [0, 0, 0, 5291468], [0, 0, 0, 5447485], [0, 0, 0, 5603502]⟩) (.active ⟨[0, 0, 417914, 0], [0, 0, 455398, 0], [0, 0, 492881, 0], [0, 0, 530365, 0], [0, 0, 567848, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 14)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 5603502], [0, 0, 0, 5759519], [0, 0, 0, 5915535], [0, 0, 0, 6071552], [0, 0, 0, 6227569]⟩) (.active ⟨[0, 0, 567848, 0], [0, 0, 605332, 0], [0, 0, 642815, 0], [0, 0, 680299, 0], [0, 0, 717782, 0]⟩))⟩, [], [4], 4, true⟩))))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_334 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_334 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_335 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 6227569], [0, 0, 0, 6383586], [0, 0, 0, 6539603], [0, 0, 0, 6695620], [0, 0, 0, 6851637]⟩) (.active ⟨[0, 0, 717782, 0], [0, 0, 755266, 0], [0, 0, 792749, 0], [0, 0, 830233, 0], [0, 0, 867717, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 14)⟩, [], [6], 6, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 5199259], [0, 0, 0, 5317650], [0, 0, 0, 5436041], [0, 0, 0, 5554432], [0, 0, 0, 5672823]⟩) (.active ⟨[0, 0, 470728, 0], [0, 0, 499171, 0], [0, 0, 527615, 0], [0, 0, 556059, 0], [0, 0, 584503, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.coupled 16 ⟨[0, 0, 281377], [0, 0, 287249], [0, 0, 293122], [0, 0, 298994], [0, 0, 304866]⟩)⟩, [], [6], 4, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.coupled 16 ⟨[0, 0, 304866], [0, 0, 310739], [0, 0, 316611], [0, 0, 322483], [0, 0, 328356]⟩)⟩, [], [4], 4, true⟩))))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_335 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_335 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_336 : SlimCountTreeJ := .split 3 t_bn_p38_334 t_bn_p38_335

private theorem ok_bn_p38_336 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_336 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_334 ok_bn_p38_335

private def t_bn_p38_337 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_337 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_337 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_338 : SlimCountTreeJ := .split 2 t_bn_p38_336 t_bn_p38_337

private theorem ok_bn_p38_338 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_338 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_336 ok_bn_p38_337

private def t_bn_p38_339 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 15882396540380533⟩), (true, ⟨false, 11911797405285399⟩), (true, ⟨false, 9926497837737832⟩), (true, ⟨false, 8933848053964049⟩), (true, ⟨false, 8809766830992326⟩), (true, ⟨false, 8747726219506464⟩), (true, ⟨false, 8739971143070731⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58748196131152456⟩), (false, ⟨false, 58682038252626383⟩), (false, ⟨false, 58648959313363346⟩), (false, ⟨false, 58632419843731828⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5954092304265078⟩), (true, ⟨false, 5755622560789575⟩), (true, ⟨false, 5730813842855137⟩)], [(false, ⟨false, 58143471772750072⟩), (false, ⟨false, 57898997737259194⟩), (false, ⟨false, 57776760719513755⟩), (false, ⟨false, 57715642210641036⟩), (false, ⟨false, 57685082956204676⟩), (false, ⟨false, 57669803328986496⟩), (false, ⟨false, 57662163515377406⟩), (false, ⟨false, 57658343608572861⟩), (false, ⟨false, 57656433655170589⟩), (false, ⟨false, 57643060250976942⟩), (false, ⟨false, 57636373548880119⟩), (false, ⟨false, 57634701873355913⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 4963946], [0, 0, 0, 5173625], [0, 0, 0, 5383303], [0, 0, 0, 5592981], [0, 0, 0, 5802659]⟩) (.active ⟨[0, 0, 419378, 0], [0, 0, 469754, 0], [0, 0, 520130, 0], [0, 0, 570505, 0], [0, 0, 620881, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 15882396540380533⟩), (true, ⟨false, 11911797405285399⟩), (true, ⟨false, 9926497837737832⟩), (true, ⟨false, 8933848053964049⟩), (true, ⟨false, 8809766830992326⟩), (true, ⟨false, 8747726219506464⟩), (true, ⟨false, 8739971143070731⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58748196131152456⟩), (false, ⟨false, 58682038252626383⟩), (false, ⟨false, 58648959313363346⟩), (false, ⟨false, 58632419843731828⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5954092304265078⟩), (true, ⟨false, 5755622560789575⟩), (true, ⟨false, 5730813842855137⟩)], [(false, ⟨false, 58143471772750072⟩), (false, ⟨false, 57898997737259194⟩), (false, ⟨false, 57776760719513755⟩), (false, ⟨false, 57715642210641036⟩), (false, ⟨false, 57685082956204676⟩), (false, ⟨false, 57669803328986496⟩), (false, ⟨false, 57662163515377406⟩), (false, ⟨false, 57658343608572861⟩), (false, ⟨false, 57656433655170589⟩), (false, ⟨false, 57643060250976942⟩), (false, ⟨false, 57636373548880119⟩), (false, ⟨false, 57634701873355913⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 4314081], [0, 0, 0, 4469970], [0, 0, 0, 4625858], [0, 0, 0, 4781747], [0, 0, 0, 4937636]⟩) (.active ⟨[0, 0, 263246, 0], [0, 0, 300698, 0], [0, 0, 338151, 0], [0, 0, 375604, 0], [0, 0, 413057, 0]⟩))⟩, [], [4], 4, true⟩)))) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 15882396540380533⟩), (true, ⟨false, 11911797405285399⟩), (true, ⟨false, 9926497837737832⟩), (true, ⟨false, 8933848053964049⟩), (true, ⟨false, 8809766830992326⟩), (true, ⟨false, 8747726219506464⟩), (true, ⟨false, 8739971143070731⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58748196131152456⟩), (false, ⟨false, 58682038252626383⟩), (false, ⟨false, 58648959313363346⟩), (false, ⟨false, 58632419843731828⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5954092304265078⟩), (true, ⟨false, 5755622560789575⟩), (true, ⟨false, 5730813842855137⟩)], [(false, ⟨false, 58143471772750072⟩), (false, ⟨false, 57898997737259194⟩), (false, ⟨false, 57776760719513755⟩), (false, ⟨false, 57715642210641036⟩), (false, ⟨false, 57685082956204676⟩), (false, ⟨false, 57669803328986496⟩), (false, ⟨false, 57662163515377406⟩), (false, ⟨false, 57658343608572861⟩), (false, ⟨false, 57656433655170589⟩), (false, ⟨false, 57643060250976942⟩), (false, ⟨false, 57636373548880119⟩), (false, ⟨false, 57634701873355913⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 3746849], [0, 0, 0, 3865142], [0, 0, 0, 3983436], [0, 0, 0, 4101730], [0, 0, 0, 4220023]⟩) (.active ⟨[0, 0, 126966, 0], [0, 0, 155387, 0], [0, 0, 183807, 0], [0, 0, 212228, 0], [0, 0, 240648, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 15882396540380533⟩), (true, ⟨false, 11911797405285399⟩), (true, ⟨false, 9926497837737832⟩), (true, ⟨false, 8933848053964049⟩), (true, ⟨false, 8809766830992326⟩), (true, ⟨false, 8747726219506464⟩), (true, ⟨false, 8739971143070731⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58748196131152456⟩), (false, ⟨false, 58682038252626383⟩), (false, ⟨false, 58648959313363346⟩), (false, ⟨false, 58632419843731828⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5954092304265078⟩), (true, ⟨false, 5755622560789575⟩), (true, ⟨false, 5730813842855137⟩)], [(false, ⟨false, 58143471772750072⟩), (false, ⟨false, 57898997737259194⟩), (false, ⟨false, 57776760719513755⟩), (false, ⟨false, 57715642210641036⟩), (false, ⟨false, 57685082956204676⟩), (false, ⟨false, 57669803328986496⟩), (false, ⟨false, 57662163515377406⟩), (false, ⟨false, 57658343608572861⟩), (false, ⟨false, 57656433655170589⟩), (false, ⟨false, 57643060250976942⟩), (false, ⟨false, 57636373548880119⟩), (false, ⟨false, 57634701873355913⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 4220023], [0, 0, 0, 4338317], [0, 0, 0, 4456611], [0, 0, 0, 4574904], [0, 0, 0, 4693198]⟩) (.active ⟨[0, 0, 240648, 0], [0, 0, 269068, 0], [0, 0, 297489, 0], [0, 0, 325909, 0], [0, 0, 354330, 0]⟩))⟩, [], [6], 4, true⟩))))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_339 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_339 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_340 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 15882396540380533⟩), (true, ⟨false, 11911797405285399⟩), (true, ⟨false, 9926497837737832⟩), (true, ⟨false, 8933848053964049⟩), (true, ⟨false, 8809766830992326⟩), (true, ⟨false, 8747726219506464⟩), (true, ⟨false, 8739971143070731⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58748196131152456⟩), (false, ⟨false, 58682038252626383⟩), (false, ⟨false, 58648959313363346⟩), (false, ⟨false, 58632419843731828⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5954092304265078⟩), (true, ⟨false, 5755622560789575⟩), (true, ⟨false, 5730813842855137⟩)], [(false, ⟨false, 58143471772750072⟩), (false, ⟨false, 57898997737259194⟩), (false, ⟨false, 57776760719513755⟩), (false, ⟨false, 57715642210641036⟩), (false, ⟨false, 57685082956204676⟩), (false, ⟨false, 57669803328986496⟩), (false, ⟨false, 57662163515377406⟩), (false, ⟨false, 57658343608572861⟩), (false, ⟨false, 57656433655170589⟩), (false, ⟨false, 57643060250976942⟩), (false, ⟨false, 57636373548880119⟩), (false, ⟨false, 57634701873355913⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 4693198], [0, 0, 0, 4811492], [0, 0, 0, 4929785], [0, 0, 0, 5048079], [0, 0, 0, 5166373]⟩) (.active ⟨[0, 0, 354330, 0], [0, 0, 382750, 0], [0, 0, 411171, 0], [0, 0, 439591, 0], [0, 0, 468011, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 15882396540380533⟩), (true, ⟨false, 11911797405285399⟩), (true, ⟨false, 9926497837737832⟩), (true, ⟨false, 8933848053964049⟩), (true, ⟨false, 8809766830992326⟩), (true, ⟨false, 8747726219506464⟩), (true, ⟨false, 8739971143070731⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58748196131152456⟩), (false, ⟨false, 58682038252626383⟩), (false, ⟨false, 58648959313363346⟩), (false, ⟨false, 58632419843731828⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5954092304265078⟩), (true, ⟨false, 5755622560789575⟩), (true, ⟨false, 5730813842855137⟩)], [(false, ⟨false, 58143471772750072⟩), (false, ⟨false, 57898997737259194⟩), (false, ⟨false, 57776760719513755⟩), (false, ⟨false, 57715642210641036⟩), (false, ⟨false, 57685082956204676⟩), (false, ⟨false, 57669803328986496⟩), (false, ⟨false, 57662163515377406⟩), (false, ⟨false, 57658343608572861⟩), (false, ⟨false, 57656433655170589⟩), (false, ⟨false, 57643060250976942⟩), (false, ⟨false, 57636373548880119⟩), (false, ⟨false, 57634701873355913⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 5166373], [0, 0, 0, 5284667], [0, 0, 0, 5402960], [0, 0, 0, 5521254], [0, 0, 0, 5639548]⟩) (.active ⟨[0, 0, 468011, 0], [0, 0, 496432, 0], [0, 0, 524852, 0], [0, 0, 553273, 0], [0, 0, 581693, 0]⟩))⟩, [], [6], 4, true⟩)))) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 15882396540380533⟩), (true, ⟨false, 11911797405285399⟩), (true, ⟨false, 9926497837737832⟩), (true, ⟨false, 8933848053964049⟩), (true, ⟨false, 8809766830992326⟩), (true, ⟨false, 8747726219506464⟩), (true, ⟨false, 8739971143070731⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58748196131152456⟩), (false, ⟨false, 58682038252626383⟩), (false, ⟨false, 58648959313363346⟩), (false, ⟨false, 58632419843731828⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5954092304265078⟩), (true, ⟨false, 5755622560789575⟩), (true, ⟨false, 5730813842855137⟩)], [(false, ⟨false, 58143471772750072⟩), (false, ⟨false, 57898997737259194⟩), (false, ⟨false, 57776760719513755⟩), (false, ⟨false, 57715642210641036⟩), (false, ⟨false, 57685082956204676⟩), (false, ⟨false, 57669803328986496⟩), (false, ⟨false, 57662163515377406⟩), (false, ⟨false, 57658343608572861⟩), (false, ⟨false, 57656433655170589⟩), (false, ⟨false, 57643060250976942⟩), (false, ⟨false, 57636373548880119⟩), (false, ⟨false, 57634701873355913⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 5639548], [0, 0, 0, 5757841], [0, 0, 0, 5876135], [0, 0, 0, 5994429], [0, 0, 0, 6112722]⟩) (.active ⟨[0, 0, 581693, 0], [0, 0, 610113, 0], [0, 0, 638534, 0], [0, 0, 666954, 0], [0, 0, 695375, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 15882396540380533⟩), (true, ⟨false, 11911797405285399⟩), (true, ⟨false, 9926497837737832⟩), (true, ⟨false, 8933848053964049⟩), (true, ⟨false, 8809766830992326⟩), (true, ⟨false, 8747726219506464⟩), (true, ⟨false, 8739971143070731⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58748196131152456⟩), (false, ⟨false, 58682038252626383⟩), (false, ⟨false, 58648959313363346⟩), (false, ⟨false, 58632419843731828⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5954092304265078⟩), (true, ⟨false, 5755622560789575⟩), (true, ⟨false, 5730813842855137⟩)], [(false, ⟨false, 58143471772750072⟩), (false, ⟨false, 57898997737259194⟩), (false, ⟨false, 57776760719513755⟩), (false, ⟨false, 57715642210641036⟩), (false, ⟨false, 57685082956204676⟩), (false, ⟨false, 57669803328986496⟩), (false, ⟨false, 57662163515377406⟩), (false, ⟨false, 57658343608572861⟩), (false, ⟨false, 57656433655170589⟩), (false, ⟨false, 57643060250976942⟩), (false, ⟨false, 57636373548880119⟩), (false, ⟨false, 57634701873355913⟩)], (.coupled 16 ⟨[0, 0, 303196], [0, 0, 309064], [0, 0, 314931], [0, 0, 320799], [0, 0, 326666]⟩)⟩, [], [6], 4, true⟩))))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_340 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_340 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_341 : SlimCountTreeJ := .split 3 t_bn_p38_339 t_bn_p38_340

private theorem ok_bn_p38_341 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_341 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_339 ok_bn_p38_340

private def t_bn_p38_342 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_342 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_342 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_343 : SlimCountTreeJ := .split 2 t_bn_p38_341 t_bn_p38_342

private theorem ok_bn_p38_343 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_343 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_341 ok_bn_p38_342

private def t_bn_p38_344 : SlimCountTreeJ := .split 0 t_bn_p38_338 t_bn_p38_343

private theorem ok_bn_p38_344 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_344 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_338 ok_bn_p38_343

private def t_bn_p38_345 : SlimCountTreeJ := .split 1 t_bn_p38_333 t_bn_p38_344

private theorem ok_bn_p38_345 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_345 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_333 ok_bn_p38_344

private def t_bn_p38_346 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_346 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1469, 50000⟩ } t_bn_p38_346 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_347 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 5, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6526238], [0, 0, 0, 6585434], [0, 0, 0, 6644629], [0, 0, 0, 6703825], [0, 0, 0, 6763020]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6763020], [0, 0, 0, 6822216], [0, 0, 0, 6881412], [0, 0, 0, 6940607], [0, 0, 0, 6999803]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p38_347 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨40, 64⟩, uShiftU := ⟨41, 64⟩, a0L := ⟨1469, 50000⟩, a0U := ⟨2938, 50000⟩ } t_bn_p38_347 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_348 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 4453814], [0, 0, 0, 4489694], [0, 0, 0, 4525575], [0, 0, 0, 4561455], [0, 0, 0, 4597336]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6999803], [0, 0, 0, 7058998], [0, 0, 0, 7118194], [0, 0, 0, 7177389], [0, 0, 0, 7236585]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 18 (.active ⟨[0, 0, 0, 3489865], [0, 0, 0, 3518412], [0, 0, 0, 3546960], [0, 0, 0, 3575507], [0, 0, 0, 3604054]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p38_348 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨41, 64⟩, uShiftU := ⟨42, 64⟩, a0L := ⟨1469, 50000⟩, a0U := ⟨2938, 50000⟩ } t_bn_p38_348 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_349 : SlimCountTreeJ := .split 3 t_bn_p38_347 t_bn_p38_348

private theorem ok_bn_p38_349 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨1469, 50000⟩, a0U := ⟨2938, 50000⟩ } t_bn_p38_349 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨40, 64⟩, uShiftU := ⟨41, 64⟩, a0L := ⟨1469, 50000⟩, a0U := ⟨2938, 50000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨41, 64⟩, uShiftU := ⟨42, 64⟩, a0L := ⟨1469, 50000⟩, a0U := ⟨2938, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_347 ok_bn_p38_348

private def t_bn_p38_350 : SlimCountTreeJ := .split 4 t_bn_p38_346 t_bn_p38_349

private theorem ok_bn_p38_350 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ } t_bn_p38_350 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1469, 50000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨1469, 50000⟩, a0U := ⟨2938, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_346 ok_bn_p38_349

private def t_bn_p38_351 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 4529869], [0, 0, 0, 4673391], [0, 0, 0, 4816913], [0, 0, 0, 4960435], [0, 0, 0, 5103956]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))

private theorem ok_bn_p38_351 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨21, 32⟩, uShiftU := ⟨22, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ } t_bn_p38_351 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_352 : SlimCountTreeJ := .split 3 t_bn_p38_350 t_bn_p38_351

private theorem ok_bn_p38_352 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ } t_bn_p38_352 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨21, 32⟩, uShiftU := ⟨22, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_350 ok_bn_p38_351

private def t_bn_p38_353 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 542813], [0, 0, 582885], [0, 0, 622956], [0, 0, 663028], [0, 0, 703099]⟩)⟩, [], [4], 4, true⟩))

private theorem ok_bn_p38_353 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨1469, 25000⟩, a0U := ⟨2938, 25000⟩ } t_bn_p38_353 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_354 : SlimCountTreeJ := .split 4 t_bn_p38_352 t_bn_p38_353

private theorem ok_bn_p38_354 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_354 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨1469, 25000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨1469, 25000⟩, a0U := ⟨2938, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_352 ok_bn_p38_353

private def t_bn_p38_355 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_355 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_355 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_356 : SlimCountTreeJ := .split 2 t_bn_p38_354 t_bn_p38_355

private theorem ok_bn_p38_356 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_356 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_354 ok_bn_p38_355

private def t_bn_p38_357 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) .leafJointInward)

private theorem ok_bn_p38_357 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_357 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_358 : SlimCountTreeJ := .split 3 t_bn_p38_356 t_bn_p38_357

private theorem ok_bn_p38_358 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_358 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_356 ok_bn_p38_357

private def t_bn_p38_359 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4954060], [0, 0, 0, 5319576], [0, 0, 0, 5685093], [0, 0, 0, 6050609], [0, 0, 0, 6416125]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 4 (.split 4 (.split 0 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6729920], [0, 0, 0, 7204334], [0, 0, 0, 7678749], [0, 0, 0, 8153163], [0, 0, 0, 8627578]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 5186277], [0, 0, 0, 5552540], [0, 0, 0, 5918804], [0, 0, 0, 6285068], [0, 0, 0, 6651332]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 50809250708023746⟩), (false, ⟨false, 49750724651606584⟩), (false, ⟨false, 49221461623398003⟩), (false, ⟨false, 49204922153766484⟩), (true, ⟨false, 33256388563600442⟩), (true, ⟨false, 31062349137543527⟩), (true, ⟨false, 29965329424515069⟩), (true, ⟨false, 29931047558482929⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5120726], [0, 0, 0, 5487200], [0, 0, 0, 5853674], [0, 0, 0, 6220148], [0, 0, 0, 6586622]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50809250708023746⟩), (false, ⟨false, 50279987679815165⟩), (false, ⟨false, 50015356165710874⟩), (false, ⟨false, 49998816696079355⟩), (false, ⟨false, 49990546961263596⟩), (true, ⟨false, 33151756443311666⟩), (true, ⟨false, 30944638002218654⟩), (true, ⟨false, 30668748197082027⟩), (true, ⟨false, 30530803294513714⟩), (true, ⟨false, 30461830843229557⟩), (true, ⟨false, 30444587730408518⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5104351], [0, 0, 0, 5470615], [0, 0, 0, 5836879], [0, 0, 0, 6203143], [0, 0, 0, 6569406]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 6473246], [0, 0, 0, 6838762], [0, 0, 0, 7204278], [0, 0, 0, 7569795], [0, 0, 0, 7935311]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p38_359 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_359 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_360 : SlimCountTreeJ := .split 0 t_bn_p38_358 t_bn_p38_359

private theorem ok_bn_p38_360 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_360 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_358 ok_bn_p38_359

private def t_bn_p38_361 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.coupledZero 16)⟩, [], [6], 4, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 9128711544727969⟩), (true, ⟨false, 8875136224041081⟩), (true, ⟨false, 8748348563697637⟩), (true, ⟨false, 8716651648611776⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58218933102943875⟩), (false, ⟨false, 58086617345891729⟩), (false, ⟨false, 58020459467365656⟩), (false, ⟨false, 57987380528102620⟩), (false, ⟨false, 57970841058471102⟩), (false, ⟨false, 57966706191063222⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5557152817314073⟩), (true, ⟨false, 5358683073838570⟩), (true, ⟨false, 5259448202100819⟩), (true, ⟨false, 5234639484166381⟩), (true, ⟨false, 5228437304682771⟩)], [(false, ⟨false, 57519365223373254⟩), (false, ⟨false, 57295694739528270⟩), (false, ⟨false, 57183859497605778⟩), (false, ⟨false, 57127941876644532⟩), (false, ⟨false, 57099983066163909⟩), (false, ⟨false, 57086003660923598⟩), (false, ⟨false, 57079013958303442⟩), (false, ⟨false, 57075519106993364⟩), (false, ⟨false, 57073771681338325⟩), (false, ⟨false, 57024830111234304⟩), (false, ⟨false, 57000359326182294⟩), (false, ⟨false, 56988123933656289⟩), (false, ⟨false, 56982006237393286⟩), (false, ⟨false, 56978947389261785⟩), (false, ⟨false, 56977417965196034⟩)], (.coupledZero 16)⟩, [], [4], 4, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 61748184914265351⟩), (false, ⟨false, 58749443566048862⟩), (false, ⟨false, 57999758228994739⟩), (false, ⟨false, 57976330562211797⟩), (false, ⟨false, 57970473645516061⟩), (true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 10016225167132077⟩), (true, ⟨false, 9952831336960355⟩), (true, ⟨false, 9944907108188889⟩)], [(false, ⟨false, 57526263119873884⟩), (false, ⟨false, 57304157857052796⟩), (false, ⟨false, 57193105225642252⟩), (false, ⟨false, 57137578909936980⟩), (false, ⟨false, 57109815752084344⟩), (false, ⟨false, 57095934173158026⟩), (false, ⟨false, 57088993383694867⟩), (false, ⟨false, 57085522988963287⟩), (false, ⟨false, 57033453511760174⟩), (false, ⟨false, 57007418773158617⟩), (false, ⟨false, 56994401403857839⟩), (false, ⟨false, 56987892719207450⟩), (false, ⟨false, 56984638376882255⟩)], (.normalized 17 (.active ⟨[0, 0, 0, 4586643], [0, 0, 0, 4730165], [0, 0, 0, 4873687], [0, 0, 0, 5017209], [0, 0, 0, 5160731]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 59984557348927251⟩), (false, ⟨false, 58970256066179698⟩), (false, ⟨false, 58463105424805922⟩), (false, ⟨false, 58209530104119034⟩), (false, ⟨false, 58082742443775590⟩), (false, ⟨false, 58019348613603868⟩), (false, ⟨false, 57987651698518007⟩), (false, ⟨false, 57971803240975076⟩), (true, ⟨false, 16228820523960834⟩), (true, ⟨false, 12171615392970625⟩), (true, ⟨false, 10143012827475521⟩), (true, ⟨false, 10016225167132077⟩), (true, ⟨false, 9952831336960355⟩), (true, ⟨false, 9944907108188889⟩)], [(false, ⟨false, 57527551165474805⟩), (false, ⟨false, 57305425127724669⟩), (false, ⟨false, 57194362108849601⟩), (false, ⟨false, 57138830599412067⟩), (false, ⟨false, 57111064844693300⟩), (false, ⟨false, 57097181967333917⟩), (false, ⟨false, 57090240528654225⟩), (false, ⟨false, 57086769809314379⟩), (false, ⟨false, 57034695461719269⟩), (false, ⟨false, 57008658287921714⟩), (false, ⟨false, 56995639701022937⟩), (false, ⟨false, 56989130407573548⟩), (false, ⟨false, 56985875760848854⟩)], (.coupledZero 18)⟩, [], [6], 4, true⟩))) .leafJointInward)

private theorem ok_bn_p38_361 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_361 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_362 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 15882396540380533⟩), (true, ⟨false, 11911797405285399⟩), (true, ⟨false, 9926497837737832⟩), (true, ⟨false, 8933848053964049⟩), (true, ⟨false, 8809766830992326⟩), (true, ⟨false, 8747726219506464⟩), (true, ⟨false, 8739971143070731⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58748196131152456⟩), (false, ⟨false, 58682038252626383⟩), (false, ⟨false, 58648959313363346⟩), (false, ⟨false, 58632419843731828⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5954092304265078⟩), (true, ⟨false, 5755622560789575⟩), (true, ⟨false, 5730813842855137⟩)], [(false, ⟨false, 58143471772750072⟩), (false, ⟨false, 57898997737259194⟩), (false, ⟨false, 57776760719513755⟩), (false, ⟨false, 57715642210641036⟩), (false, ⟨false, 57685082956204676⟩), (false, ⟨false, 57669803328986496⟩), (false, ⟨false, 57662163515377406⟩), (false, ⟨false, 57658343608572861⟩), (false, ⟨false, 57656433655170589⟩), (false, ⟨false, 57643060250976942⟩), (false, ⟨false, 57636373548880119⟩), (false, ⟨false, 57634701873355913⟩)], (.coupledZero 16)⟩, [], [6], 4, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 15882396540380533⟩), (true, ⟨false, 11911797405285399⟩), (true, ⟨false, 9926497837737832⟩), (true, ⟨false, 8933848053964049⟩), (true, ⟨false, 8809766830992326⟩), (true, ⟨false, 8747726219506464⟩), (true, ⟨false, 8739971143070731⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58748196131152456⟩), (false, ⟨false, 58682038252626383⟩), (false, ⟨false, 58648959313363346⟩), (false, ⟨false, 58632419843731828⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5954092304265078⟩), (true, ⟨false, 5755622560789575⟩), (true, ⟨false, 5730813842855137⟩)], [(false, ⟨false, 58143471772750072⟩), (false, ⟨false, 57898997737259194⟩), (false, ⟨false, 57776760719513755⟩), (false, ⟨false, 57715642210641036⟩), (false, ⟨false, 57685082956204676⟩), (false, ⟨false, 57669803328986496⟩), (false, ⟨false, 57662163515377406⟩), (false, ⟨false, 57658343608572861⟩), (false, ⟨false, 57656433655170589⟩), (false, ⟨false, 57643060250976942⟩), (false, ⟨false, 57636373548880119⟩), (false, ⟨false, 57634701873355913⟩)], (.coupledZero 16)⟩, [], [4], 4, true⟩)))) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 15882396540380533⟩), (true, ⟨false, 11911797405285399⟩), (true, ⟨false, 9926497837737832⟩), (true, ⟨false, 8933848053964049⟩), (true, ⟨false, 8809766830992326⟩), (true, ⟨false, 8747726219506464⟩), (true, ⟨false, 8739971143070731⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59277459159361037⟩), (false, ⟨false, 58748196131152456⟩), (false, ⟨false, 58682038252626383⟩), (false, ⟨false, 58648959313363346⟩), (false, ⟨false, 58632419843731828⟩), (true, ⟨false, 12702063582432169⟩), (true, ⟨false, 6351031791216084⟩), (true, ⟨false, 5954092304265078⟩), (true, ⟨false, 5755622560789575⟩), (true, ⟨false, 5730813842855137⟩)], [(false, ⟨false, 58143471772750072⟩), (false, ⟨false, 57898997737259194⟩), (false, ⟨false, 57776760719513755⟩), (false, ⟨false, 57715642210641036⟩), (false, ⟨false, 57685082956204676⟩), (false, ⟨false, 57669803328986496⟩), (false, ⟨false, 57662163515377406⟩), (false, ⟨false, 57658343608572861⟩), (false, ⟨false, 57656433655170589⟩), (false, ⟨false, 57643060250976942⟩), (false, ⟨false, 57636373548880119⟩), (false, ⟨false, 57634701873355913⟩)], (.coupledZero 16)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 61921396906055501⟩), (false, ⟨false, 59009261553734087⟩), (false, ⟨false, 58645244634693910⟩), (false, ⟨false, 58633869105973904⟩), (true, ⟨false, 15882396540380533⟩), (true, ⟨false, 11911797405285399⟩), (true, ⟨false, 10919147621511615⟩), (true, ⟨false, 10422822729624723⟩), (true, ⟨false, 10174660283681277⟩), (true, ⟨false, 10050579060709554⟩), (true, ⟨false, 10019558754966623⟩), (true, ⟨false, 10004048602095158⟩)], [(false, ⟨false, 58190578971166188⟩), (false, ⟨false, 57968933903762330⟩), (false, ⟨false, 57858111370060401⟩), (false, ⟨false, 57802700103209437⟩), (false, ⟨false, 57774994469783955⟩), (false, ⟨false, 57761141653071214⟩), (false, ⟨false, 57754215244714843⟩), (false, ⟨false, 57750752040536658⟩), (false, ⟨false, 57698790449722557⟩), (false, ⟨false, 57672809654315507⟩), (false, ⟨false, 57659819256611982⟩), (false, ⟨false, 57653324057760219⟩), (false, ⟨false, 57650076458334338⟩)], (.normalized 18 (.active ⟨[0, 0, 0, 3860591], [0, 0, 0, 3917638], [0, 0, 0, 3974686], [0, 0, 0, 4031733], [0, 0, 0, 4088781]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 60330981332507552⟩), (false, ⟨false, 59338331548733768⟩), (false, ⟨false, 58842006656846876⟩), (false, ⟨false, 58717925433875153⟩), (false, ⟨false, 58686905128132222⟩), (true, ⟨false, 15882396540380533⟩), (true, ⟨false, 11911797405285399⟩), (true, ⟨false, 10919147621511615⟩), (true, ⟨false, 10422822729624723⟩), (true, ⟨false, 10174660283681277⟩), (true, ⟨false, 10050579060709554⟩), (true, ⟨false, 10042823984273821⟩)], [(false, ⟨false, 58241957617632059⟩), (false, ⟨false, 58019483862381977⟩), (false, ⟨false, 57908246984756936⟩), (false, ⟨false, 57852628545944416⟩), (false, ⟨false, 57824819326538156⟩), (false, ⟨false, 57810914716835026⟩), (false, ⟨false, 57803962411983461⟩), (false, ⟨false, 57800486259557678⟩), (false, ⟨false, 57696174529343375⟩), (false, ⟨false, 57670096596789799⟩), (false, ⟨false, 57657057630513011⟩), (false, ⟨false, 57650538147374617⟩), (false, ⟨false, 57647278405805420⟩)], (.coupledZero 18)⟩, [], [4], 5, true⟩))) .leafJointInward)

private theorem ok_bn_p38_362 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_362 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_363 : SlimCountTreeJ := .split 0 t_bn_p38_361 t_bn_p38_362

private theorem ok_bn_p38_363 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_363 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_361 ok_bn_p38_362

private def t_bn_p38_364 : SlimCountTreeJ := .split 1 t_bn_p38_360 t_bn_p38_363

private theorem ok_bn_p38_364 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_364 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1274346, 8000000⟩, lamU := ⟨1486737, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1486737, 8000000⟩, lamU := ⟨1699128, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_360 ok_bn_p38_363

private def t_bn_p38_365 : SlimCountTreeJ := .split 3 t_bn_p38_345 t_bn_p38_364

private theorem ok_bn_p38_365 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_365 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_345 ok_bn_p38_364

private def t_bn_p38_366 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_366 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_366 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_367 : SlimCountTreeJ := .split 2 t_bn_p38_365 t_bn_p38_366

private theorem ok_bn_p38_367 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_367 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_365 ok_bn_p38_366

private def t_bn_p38_368 : SlimCountTreeJ := .split 1 t_bn_p38_304 t_bn_p38_367

private theorem ok_bn_p38_368 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_368 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_304 ok_bn_p38_367

private def t_bn_p38_369 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, false⟩))))))

private theorem ok_bn_p38_369 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_369 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_370 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.slim (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p38_370 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_370 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_371 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)) (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 24)⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p38_371 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_371 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_372 : SlimCountTreeJ := .split 3 t_bn_p38_370 t_bn_p38_371

private theorem ok_bn_p38_372 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_372 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_370 ok_bn_p38_371

private def t_bn_p38_373 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_373 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_373 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_374 : SlimCountTreeJ := .split 2 t_bn_p38_372 t_bn_p38_373

private theorem ok_bn_p38_374 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_374 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_372 ok_bn_p38_373

private def t_bn_p38_375 : SlimCountTreeJ := .split 1 t_bn_p38_369 t_bn_p38_374

private theorem ok_bn_p38_375 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_375 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_369 ok_bn_p38_374

private def t_bn_p38_376 : SlimCountTreeJ := .split 3 t_bn_p38_368 t_bn_p38_375

private theorem ok_bn_p38_376 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_376 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_368 ok_bn_p38_375

private def t_bn_p38_377 : SlimCountTreeJ := .split 1 t_bn_p38_255 t_bn_p38_376

private theorem ok_bn_p38_377 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_377 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_255 ok_bn_p38_376

private def t_bn_p38_378 : SlimCountTreeJ := .split 3 t_bn_p38_246 t_bn_p38_377

private theorem ok_bn_p38_378 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_378 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_246 ok_bn_p38_377

private def t_bn_p38_379 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_379 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 1000000⟩, lamU := ⟨424782, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_379 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_380 : SlimCountTreeJ := .split 1 t_bn_p38_378 t_bn_p38_379

private theorem ok_bn_p38_380 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      spec_bn_p38.rootBoxShift t_bn_p38_380 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 1000000⟩, lamU := ⟨424782, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_378 ok_bn_p38_379

private def t_bn_p38_381 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))))))

private theorem ok_bn_p38_381 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_381 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_382 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 2, true⟩)))

private theorem ok_bn_p38_382 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨212391, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_382 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_383 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩))))))

private theorem ok_bn_p38_383 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_383 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_384 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p38_384 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_384 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_385 : SlimCountTreeJ := .split 3 t_bn_p38_383 t_bn_p38_384

private theorem ok_bn_p38_385 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_385 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_383 ok_bn_p38_384

private def t_bn_p38_386 : SlimCountTreeJ := .split 1 t_bn_p38_382 t_bn_p38_385

private theorem ok_bn_p38_386 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_386 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨212391, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 4000000⟩, lamU := ⟨424782, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_382 ok_bn_p38_385

private def t_bn_p38_387 : SlimCountTreeJ := .split 3 t_bn_p38_381 t_bn_p38_386

private theorem ok_bn_p38_387 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_387 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_381 ok_bn_p38_386

private def t_bn_p38_388 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_bn_p38_388 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_388 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_389 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 4 (.split 4 (.split 2 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 33150589138309656⟩), (false, ⟨false, 32789466804789902⟩), (false, ⟨false, 32699186221409963⟩), (true, ⟨false, 58057582837320224⟩), (true, ⟨false, 52779177951394477⟩), (true, ⟨false, 50139975508431604⟩), (true, ⟨false, 48820374286950167⟩), (true, ⟨false, 48490473981579808⟩), (true, ⟨false, 48325523828894628⟩)], [], .fast⟩, [], [6], 3, true⟩) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 57949144318670996⟩), (true, ⟨false, 52629923272568646⟩), (true, ⟨false, 49970312749517471⟩), (true, ⟨false, 49305410118754677⟩), (true, ⟨false, 48972958803373280⟩), (true, ⟨false, 48889845974527931⟩), (true, ⟨false, 48869067767316593⟩), (true, ⟨false, 48858678663710924⟩)], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 33806675926823092⟩), (false, ⟨false, 33773596987560055⟩), (false, ⟨false, 33765327252744296⟩), (false, ⟨false, 33761192385336416⟩), (true, ⟨false, 44266079018762622⟩), (true, ⟨false, 43696320863240568⟩), (true, ⟨false, 43687418392060535⟩)], [], .fast⟩, [], [6], 5, true⟩)))) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 43636886330717596⟩), (false, ⟨false, 38754860068033380⟩), (false, ⟨false, 36313846936691272⟩), (false, ⟨false, 35093340371020218⟩), (false, ⟨false, 34483087088184691⟩), (false, ⟨false, 34330523767475809⟩), (false, ⟨false, 34292382937298588⟩), (false, ⟨false, 34282847729754283⟩), (true, ⟨false, 35797870567425331⟩), (true, ⟨false, 30915844304741115⟩), (true, ⟨false, 28474831173399007⟩), (true, ⟨false, 27254324607727953⟩), (true, ⟨false, 26644071324892426⟩), (true, ⟨false, 26567789664537985⟩), (true, ⟨false, 26529648834360764⟩), (true, ⟨false, 26510578419272154⟩), (true, ⟨false, 26501043211727849⟩)], [(false, ⟨false, 34077840767551723⟩), (false, ⟨false, 33975337286450443⟩), (false, ⟨false, 33924085545899803⟩), (false, ⟨false, 33898459675624483⟩), (false, ⟨false, 33885646740486823⟩), (false, ⟨false, 33879240272917993⟩), (false, ⟨false, 33876037039133578⟩), (false, ⟨false, 33874435422241371⟩), (false, ⟨false, 33873634613795267⟩), (false, ⟨false, 33873234209572215⟩), (false, ⟨false, 33873034007460689⟩), (false, ⟨false, 33872933906404926⟩), (true, ⟨false, 26267430626892374⟩), (true, ⟨false, 26150624334474636⟩), (true, ⟨false, 26092221188265767⟩), (true, ⟨false, 26063019615161333⟩), (true, ⟨false, 26048418828609116⟩), (true, ⟨false, 26041118435333007⟩), (true, ⟨false, 26037468238694953⟩), (true, ⟨false, 26035643140375926⟩), (true, ⟨false, 26034730591216412⟩), (true, ⟨false, 26034274316636655⟩), (true, ⟨false, 26034046179346777⟩), (true, ⟨false, 26033932110701838⟩), (false, ⟨false, 33872883855877045⟩), (false, ⟨false, 33872858830613104⟩), (false, ⟨false, 33872846317981134⟩), (false, ⟨false, 33872840061665149⟩), (false, ⟨false, 33872836933507156⟩), (false, ⟨false, 33872835369428160⟩), (false, ⟨false, 33872834587388662⟩), (false, ⟨false, 33872834196368913⟩), (false, ⟨false, 33872834000859038⟩), (false, ⟨false, 33872833903104101⟩), (false, ⟨false, 33872833854226632⟩), (false, ⟨false, 33872833829787898⟩), (true, ⟨false, 26033875076379368⟩), (true, ⟨false, 26033846559218133⟩), (true, ⟨false, 26033832300637516⟩), (true, ⟨false, 26033825171347207⟩), (true, ⟨false, 26033821606702053⟩), (true, ⟨false, 26033819824379476⟩), (true, ⟨false, 26033818933218187⟩), (true, ⟨false, 26033818487637543⟩), (true, ⟨false, 26033818264847221⟩), (true, ⟨false, 26033818153452060⟩), (true, ⟨false, 26033818097754479⟩), (true, ⟨false, 26033818069905689⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p38_389 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_389 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_390 : SlimCountTreeJ := .split 1 t_bn_p38_388 t_bn_p38_389

private theorem ok_bn_p38_390 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_390 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_388 ok_bn_p38_389

private def t_bn_p38_391 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_391 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 6
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_391 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_392 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))))

private theorem ok_bn_p38_392 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 6
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_392 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_393 : SlimCountTreeJ := .split 0 t_bn_p38_391 t_bn_p38_392

private theorem ok_bn_p38_393 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_393 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_391 ok_bn_p38_392

private def t_bn_p38_394 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p38_394 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 6
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_394 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_395 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_395 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 6
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_395 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_396 : SlimCountTreeJ := .split 2 t_bn_p38_394 t_bn_p38_395

private theorem ok_bn_p38_396 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 6
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_396 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_394 ok_bn_p38_395

private def t_bn_p38_397 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_397 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 6
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_397 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_398 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_398 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 6
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_398 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_399 : SlimCountTreeJ := .split 3 t_bn_p38_397 t_bn_p38_398

private theorem ok_bn_p38_399 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 6
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_399 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_397 ok_bn_p38_398

private def t_bn_p38_400 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.split 0 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(true, ⟨false, 42834811038143364⟩), (true, ⟨false, 34434314540100131⟩), (true, ⟨false, 30234066291078515⟩), (true, ⟨false, 29184004228823111⟩), (true, ⟨false, 29052746471041185⟩), (true, ⟨false, 28987117592150222⟩), (true, ⟨false, 28954303152704741⟩), (true, ⟨false, 28937895932982000⟩), (true, ⟨false, 28929692323120630⟩)], [(true, ⟨false, 28839196251837388⟩), (true, ⟨false, 28816572234016577⟩), (true, ⟨false, 28813744231788975⟩), (true, ⟨false, 28812330230675174⟩), (true, ⟨false, 28811623230118274⟩), (true, ⟨false, 28810266879928790⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 25404625354011873⟩), (false, ⟨false, 21170521128343227⟩), (false, ⟨false, 20111995071926065⟩), (false, ⟨false, 19979679314873919⟩), (false, ⟨false, 19913521436347846⟩), (false, ⟨false, 19880442497084810⟩), (false, ⟨false, 19863903027453292⟩), (false, ⟨false, 19855633292637533⟩), (false, ⟨false, 19851498425229653⟩), (true, ⟨false, 42501980452256496⟩), (true, ⟨false, 34267899247156697⟩), (true, ⟨false, 30150858644606798⟩), (true, ⟨false, 29121598493969323⟩), (true, ⟨false, 28864283456309954⟩), (true, ⟨false, 28735625937480269⟩), (true, ⟨false, 28671297178065427⟩)], [(false, ⟨false, 19828724350834691⟩), (false, ⟨false, 19817337313637210⟩), (false, ⟨false, 19811643795038470⟩), (false, ⟨false, 19808797035739100⟩), (false, ⟨false, 19807373656089415⟩), (false, ⟨false, 19806661966264572⟩), (false, ⟨false, 19801056018874747⟩), (false, ⟨false, 19798253045179835⟩), (false, ⟨false, 19796851558332379⟩), (false, ⟨false, 19796150814908651⟩)], (.ownSingle 8)⟩, [], [4], 1, true⟩)) .leafJointInward))) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_400 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 6
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_400 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_401 : SlimCountTreeJ := .split 2 t_bn_p38_399 t_bn_p38_400

private theorem ok_bn_p38_401 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 6
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_401 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_399 ok_bn_p38_400

private def t_bn_p38_402 : SlimCountTreeJ := .split 0 t_bn_p38_396 t_bn_p38_401

private theorem ok_bn_p38_402 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_402 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_396 ok_bn_p38_401

private def t_bn_p38_403 : SlimCountTreeJ := .split 1 t_bn_p38_393 t_bn_p38_402

private theorem ok_bn_p38_403 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_403 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_393 ok_bn_p38_402

private def t_bn_p38_404 : SlimCountTreeJ := .split 3 t_bn_p38_390 t_bn_p38_403

private theorem ok_bn_p38_404 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_404 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_390 ok_bn_p38_403

private def t_bn_p38_405 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)) (.slim (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p38_405 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_405 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_406 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.ownSingle 10)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.slim (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 38784679270237473⟩), (false, ⟨false, 32183977069818235⟩), (false, ⟨false, 31771433182292032⟩), (false, ⟨false, 31668297210410481⟩), (true, ⟨false, 28696213315406047⟩), (true, ⟨false, 22095511114986809⟩), (true, ⟨false, 21270423339934404⟩), (true, ⟨false, 20857879452408201⟩), (true, ⟨false, 20651607508645100⟩), (true, ⟨false, 20625823515674712⟩), (true, ⟨false, 20612931519189518⟩), (true, ⟨false, 20606485520946921⟩)], [(false, ⟨false, 31573218736332176⟩), (false, ⟨false, 31525679499293024⟩), (false, ⟨false, 31501909880773448⟩), (false, ⟨false, 31490025071513660⟩), (false, ⟨false, 31484082666883766⟩), (false, ⟨false, 31481111464568819⟩), (false, ⟨false, 31479625863411345⟩), (false, ⟨false, 31468109552876164⟩), (false, ⟨false, 31465230475242369⟩), (false, ⟨false, 31463790936425471⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p38_406 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_406 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_407 : SlimCountTreeJ := .split 3 t_bn_p38_405 t_bn_p38_406

private theorem ok_bn_p38_407 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_407 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_405 ok_bn_p38_406

private def t_bn_p38_408 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_408 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_408 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_409 : SlimCountTreeJ := .split 2 t_bn_p38_407 t_bn_p38_408

private theorem ok_bn_p38_409 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_409 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_407 ok_bn_p38_408

private def t_bn_p38_410 : SlimCountTreeJ := .split 1 t_bn_p38_404 t_bn_p38_409

private theorem ok_bn_p38_410 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_410 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_404 ok_bn_p38_409

private def t_bn_p38_411 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_411 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 6
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_411 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_412 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p38_412 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 6
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_412 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_413 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_413 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 6
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_413 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_414 : SlimCountTreeJ := .split 2 t_bn_p38_412 t_bn_p38_413

private theorem ok_bn_p38_414 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 6
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_414 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_412 ok_bn_p38_413

private def t_bn_p38_415 : SlimCountTreeJ := .split 0 t_bn_p38_411 t_bn_p38_414

private theorem ok_bn_p38_415 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_415 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_411 ok_bn_p38_414

private def t_bn_p38_416 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.ownSingle 8)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩))) .leafJointInward)

private theorem ok_bn_p38_416 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_18 spec_bn_p38 6
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_416 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_417 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.ownSingle 9)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))) (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 14878714], [0, 0, 0, 13633590], [0, 0, 0, 12388466], [0, 0, 0, 11143342], [0, 0, 0, 9898218]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p38_417 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_19 spec_bn_p38 6
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_417 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_418 : SlimCountTreeJ := .split 0 t_bn_p38_416 t_bn_p38_417

private theorem ok_bn_p38_418 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_418 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_18_eq pc_bn_p38_19_eq ok_bn_p38_416 ok_bn_p38_417

private def t_bn_p38_419 : SlimCountTreeJ := .split 1 t_bn_p38_415 t_bn_p38_418

private theorem ok_bn_p38_419 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_419 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨849564, 8000000⟩, lamU := ⟨1061955, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1061955, 8000000⟩, lamU := ⟨1274346, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_415 ok_bn_p38_418

private def t_bn_p38_420 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_420 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_420 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_421 : SlimCountTreeJ := .split 3 t_bn_p38_419 t_bn_p38_420

private theorem ok_bn_p38_421 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_421 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_419 ok_bn_p38_420

private def t_bn_p38_422 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p38_422 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_422 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_423 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p38_423 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_423 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_424 : SlimCountTreeJ := .split 3 t_bn_p38_422 t_bn_p38_423

private theorem ok_bn_p38_424 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_424 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_422 ok_bn_p38_423

private def t_bn_p38_425 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_425 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_425 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_426 : SlimCountTreeJ := .split 2 t_bn_p38_424 t_bn_p38_425

private theorem ok_bn_p38_426 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_426 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_424 ok_bn_p38_425

private def t_bn_p38_427 : SlimCountTreeJ := .split 1 t_bn_p38_421 t_bn_p38_426

private theorem ok_bn_p38_427 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_427 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨424782, 4000000⟩, lamU := ⟨637173, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨637173, 4000000⟩, lamU := ⟨849564, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_421 ok_bn_p38_426

private def t_bn_p38_428 : SlimCountTreeJ := .split 3 t_bn_p38_410 t_bn_p38_427

private theorem ok_bn_p38_428 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_428 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_410 ok_bn_p38_427

private def t_bn_p38_429 : SlimCountTreeJ := .split 1 t_bn_p38_387 t_bn_p38_428

private theorem ok_bn_p38_429 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_429 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨212391, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 2000000⟩, lamU := ⟨424782, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_387 ok_bn_p38_428

private def t_bn_p38_430 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 3 (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))

private theorem ok_bn_p38_430 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_430 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_431 : SlimCountTreeJ := .split 3 t_bn_p38_429 t_bn_p38_430

private theorem ok_bn_p38_431 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_431 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_429 ok_bn_p38_430

private def t_bn_p38_432 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_432 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 1000000⟩, lamU := ⟨424782, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ } t_bn_p38_432 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_433 : SlimCountTreeJ := .split 1 t_bn_p38_431 t_bn_p38_432

private theorem ok_bn_p38_433 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      spec_bn_p38.rootBoxShift t_bn_p38_433 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨212391, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨212391, 1000000⟩, lamU := ⟨424782, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 12500⟩, a0U := ⟨1469, 12500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_431 ok_bn_p38_432

private def t_bn_p38_434 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_434 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 7
      spec_bn_p38.rootBoxShift t_bn_p38_434 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_435 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_435 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 8
      spec_bn_p38.rootBoxShift t_bn_p38_435 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_436 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_436 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 9
      spec_bn_p38.rootBoxShift t_bn_p38_436 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_437 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_437 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 10
      spec_bn_p38.rootBoxShift t_bn_p38_437 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_438 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_438 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 11
      spec_bn_p38.rootBoxShift t_bn_p38_438 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_439 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_439 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 12
      spec_bn_p38.rootBoxShift t_bn_p38_439 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_440 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_440 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 13
      spec_bn_p38.rootBoxShift t_bn_p38_440 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_441 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_441 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 14
      spec_bn_p38.rootBoxShift t_bn_p38_441 = true := by
  prawitz_kernel_rfl

private def roots_bn_p38 : List SlimCountTreeJ :=
  [t_bn_p38_1, t_bn_p38_2, t_bn_p38_3, t_bn_p38_4, t_bn_p38_15, t_bn_p38_380, t_bn_p38_433, t_bn_p38_434, t_bn_p38_435, t_bn_p38_436, t_bn_p38_437, t_bn_p38_438, t_bn_p38_439, t_bn_p38_440, t_bn_p38_441]

private theorem roots_bn_p38_ok :
    checkJointCountForestFast spec_bn_p38 roots_bn_p38 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p38_eq rc0_bn_p38_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p38_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p38_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p38_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p38_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p38_15
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p38_380
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p38_433
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p38_434
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p38_435
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p38_436
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p38_437
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p38_438
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p38_439
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p38_440
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_bn_p38_441
    (by decide))))))))))))))))

theorem bn_p38_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p38 P H) :
    Real.sqrt (spec_bn_p38.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p38.n H - gaussianCDF (H / Real.sqrt (spec_bn_p38.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p38_ok

end BerryEsseen.Data.Finite12To14.N14

end
