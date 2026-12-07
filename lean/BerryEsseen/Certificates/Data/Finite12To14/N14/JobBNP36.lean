module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p36 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨36, 100⟩, pU := ⟨37, 100⟩,
    lamMax := ⟨120469, 250000⟩, d0 := ⟨3613, 25000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨12, 5⟩,
    outer0 := ⟨446879, 1000000⟩, outer1 := ⟨290159, 500000⟩,
    hMinus := ⟨383479, 200000⟩, hPlus := ⟨867119, 500000⟩,
    dCap := ⟨1172829, 1000000⟩,
    bCharge := ⟨26739, 500000⟩, gCharge := ⟨7745321, 1000000⟩, hCharge := ⟨464581, 200000⟩,
    gapA := ⟨27961, 62500⟩, gapB := ⟨961009, 1000000⟩,
    quads := [
    { a := ⟨false, 3162, 3125⟩, fPlus := ⟨false, 83419, 200000⟩, fMinus := ⟨false, 818861, 1000000⟩, qBudget := ⟨57379, 125000⟩ },
    { a := ⟨false, 1063897, 1000000⟩, fPlus := ⟨false, 83419, 200000⟩, fMinus := ⟨false, 818861, 1000000⟩, qBudget := ⟨129811, 250000⟩ },
    { a := ⟨false, 1012251, 1000000⟩, fPlus := ⟨false, 416999, 1000000⟩, fMinus := ⟨false, 163837, 200000⟩, qBudget := ⟨14353, 31250⟩ },
    { a := ⟨false, 532169, 500000⟩, fPlus := ⟨false, 416999, 1000000⟩, fMinus := ⟨false, 163837, 200000⟩, qBudget := ⟨3247, 6250⟩ },
    { a := ⟨false, 937509, 1000000⟩, fPlus := ⟨false, 414803, 1000000⟩, fMinus := ⟨false, 826563, 1000000⟩, qBudget := ⟨232651, 500000⟩ },
    { a := ⟨false, 246617, 250000⟩, fPlus := ⟨false, 414803, 1000000⟩, fMinus := ⟨false, 826563, 1000000⟩, qBudget := ⟨525799, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 484, 3125⟩, ⟨false, 307221, 1000000⟩)),
    useAlloc := false }

private def sqN_bn_p36 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_bn_p36_eq :
    sqN_bn_p36 = sqrtCheckedF (DInterval.ofNat spec_bn_p36.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p36 : ProbSlabCache :=
  { n := 14, pL := ⟨36, 100⟩, pU := ⟨37, 100⟩,
    massTbl := [(⟨false, 1788823255187203⟩, ⟨false, 2230074519853063⟩), (⟨false, 14708102320428118⟩, ⟨false, 17561836843842872⟩), (⟨false, 56147596953380296⟩, ⟨false, 64210465960300569⟩), (⟨false, 131902291255559916⟩, ⟨false, 144473548410676212⟩), (⟨false, 213032668813543579⟩, ⟨false, 223482520197764828⟩), (⟨false, 250228849082574362⟩, ⟨false, 251417835222485932⟩), (⟨false, 212133798468971379⟩, ⟨false, 220439700382271370⟩), (⟨false, 136371727587195672⟩, ⟨false, 147959526787194408⟩), (⟨false, 67120459671821556⟩, ⟨false, 76034756821197174⟩), (⟨false, 25170172376933584⟩, ⟨false, 29770222247453688⟩), (⟨false, 7079110981012070⟩, ⟨false, 8742049390125051⟩), (⟨false, 1447999973388696⟩, ⟨false, 1866988902941708⟩), (⟨false, 203624996257774⟩, ⟨false, 274121386543095⟩), (⟨false, 17621393906914⟩, ⟨false, 24767988527702⟩), (⟨false, 708002433760⟩, ⟨false, 1039019926899⟩)],
    cumHiTbl := [⟨false, 2230074519853063⟩, ⟨false, 19791911363695935⟩, ⟨false, 84002377323996504⟩, ⟨false, 228475925734672716⟩, ⟨false, 451958445932437544⟩, ⟨false, 703376281154923476⟩, ⟨false, 915510079623897858⟩, ⟨false, 1051881807211096962⟩, ⟨false, 1119002266882921521⟩, ⟨false, 1144172439259857107⟩, ⟨false, 1151251550240870178⟩, ⟨false, 1152699550214259238⟩, ⟨false, 1152903175210517103⟩, ⟨false, 1152920796604424045⟩, ⟨false, 1152921504606857806⟩],
    cdfMidTbl := [⟨⟨false, 1998167513762301⟩, ⟨false, 1998167513762302⟩⟩, ⟨⟨false, 18077909238684113⟩, ⟨false, 18077909238684142⟩⟩, ⟨⟨false, 78155369462899911⟩, ⟨false, 78155369462900031⟩⟩, ⟨⟨false, 216286222891805339⟩, ⟨false, 216286222891805823⟩⟩, ⟨⟨false, 434630859315842462⟩, ⟨false, 434630859315843947⟩⟩, ⟨⟨false, 685641228748198996⟩, ⟨false, 685641228748202483⟩⟩, ⟨⟨false, 902063555148539056⟩, ⟨false, 902063555148545546⟩⟩, ⟨⟨false, 1044235252131438640⟩, ⟨false, 1044235252131448562⟩⟩, ⟨⟨false, 1115740898940750355⟩, ⟨false, 1115740898940763280⟩⟩, ⟨⟨false, 1143142012941168513⟩, ⟨false, 1143142012941183440⟩⟩, ⟨⟨false, 1151017136256248534⟩, ⟨false, 1151017136256265463⟩⟩, ⟨⟨false, 1152663189232628710⟩, ⟨false, 1152663189232646367⟩⟩, ⟨⟨false, 1152899728341439260⟩, ⟨false, 1152899728341457008⟩⟩, ⟨⟨false, 1152920645791400696⟩, ⟨false, 1152920645791418472⟩⟩, ⟨⟨false, 1152921504606837808⟩, ⟨false, 1152921504606855585⟩⟩] }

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
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_4 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 3
      spec_bn_p36.rootBoxShift t_bn_p36_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_5 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_6 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p36_6 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨120469, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_7 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_8 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p36_8 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_9 : SlimCountTreeJ := .split 3 t_bn_p36_7 t_bn_p36_8

private theorem ok_bn_p36_9 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_9 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_7 ok_bn_p36_8

private def t_bn_p36_10 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_10 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_10 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_11 : SlimCountTreeJ := .split 3 t_bn_p36_9 t_bn_p36_10

private theorem ok_bn_p36_11 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_9 ok_bn_p36_10

private def t_bn_p36_12 : SlimCountTreeJ := .split 1 t_bn_p36_6 t_bn_p36_11

private theorem ok_bn_p36_12 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨120469, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_6 ok_bn_p36_11

private def t_bn_p36_13 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 24)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p36_13 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_14 : SlimCountTreeJ := .split 3 t_bn_p36_12 t_bn_p36_13

private theorem ok_bn_p36_14 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_12 ok_bn_p36_13

private def t_bn_p36_15 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_15 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_16 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_16 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨36, 64⟩, uShiftU := ⟨37, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ } t_bn_p36_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_17 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9115458], [0, 0, 0, 9312036], [0, 0, 0, 9508613], [0, 0, 0, 9705191], [0, 0, 0, 9901768]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.split 0 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12242255], [0, 0, 0, 12513013], [0, 0, 0, 12783772], [0, 0, 0, 13054531], [0, 0, 0, 13325289]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(true, ⟨false, 70839074613217063⟩), (true, ⟨false, 64016723194013148⟩), (true, ⟨false, 62311135339212169⟩), (true, ⟨false, 61884738375511924⟩), (true, ⟨false, 61778139134586862⟩)], [(true, ⟨false, 61529129970238476⟩), (true, ⟨false, 61404625388064283⟩), (true, ⟨false, 61342373096977187⟩), (true, ⟨false, 61326810024205413⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 6809562], [0, 0, 0, 6955711], [0, 0, 0, 7101859], [0, 0, 0, 7248008], [0, 0, 0, 7394157]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 2 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 7057458], [0, 0, 0, 7132061], [0, 0, 0, 7206664], [0, 0, 0, 7281266], [0, 0, 0, 7355869]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 31241290471084036⟩), (false, ⟨false, 28637849598493699⟩), (false, ⟨false, 27986989380346115⟩), (false, ⟨false, 27824274325809219⟩), (false, ⟨false, 27742916798540771⟩), (false, ⟨false, 27702238034906547⟩), (false, ⟨false, 27681898653089435⟩), (false, ⟨false, 27676813807635157⟩), (true, ⟨false, 46780608284447888⟩), (true, ⟨false, 38342787191220730⟩), (true, ⟨false, 38079105282057381⟩), (true, ⟨false, 38046145043411962⟩)], [(true, ⟨false, 37537321359323312⟩), (true, ⟨false, 37282909517278987⟩), (true, ⟨false, 37155703596256825⟩), (true, ⟨false, 37092100635745744⟩), (true, ⟨false, 37060299155490203⟩), (true, ⟨false, 37044398415362433⟩), (true, ⟨false, 37036448045298548⟩), (true, ⟨false, 37032472860266605⟩), (true, ⟨false, 37030485267750634⟩), (true, ⟨false, 37027006010343526⟩), (true, ⟨false, 37025266381639972⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 9084466], [0, 0, 0, 9281044], [0, 0, 0, 9477621], [0, 0, 0, 9674199], [0, 0, 0, 9870777]⟩) (.active ⟨[0, 0, 1375806, 0], [0, 0, 1423034, 0], [0, 0, 1470263, 0], [0, 0, 1517491, 0], [0, 0, 1564720, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p36_17 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨37, 64⟩, uShiftU := ⟨38, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ } t_bn_p36_17 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_18 : SlimCountTreeJ := .split 3 t_bn_p36_16 t_bn_p36_17

private theorem ok_bn_p36_18 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ } t_bn_p36_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨36, 64⟩, uShiftU := ⟨37, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨37, 64⟩, uShiftU := ⟨38, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_16 ok_bn_p36_17

private def t_bn_p36_19 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_19 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨36, 64⟩, uShiftU := ⟨37, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ } t_bn_p36_19 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_20 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 2 (.split 0 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupled 15 ⟨[0, 0, 305512], [0, 0, 312633], [0, 0, 319754], [0, 0, 326875], [0, 0, 333996]⟩)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.ownSingle 8)⟩, [], [4], 5, true⟩))))

private theorem ok_bn_p36_20 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨37, 64⟩, uShiftU := ⟨38, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ } t_bn_p36_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_21 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 2 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6868323], [0, 0, 0, 6942925], [0, 0, 0, 7017528], [0, 0, 0, 7092131], [0, 0, 0, 7166734]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5224540], [0, 0, 0, 5281151], [0, 0, 0, 5337762], [0, 0, 0, 5394373], [0, 0, 0, 5450985]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.split 2 (.split 0 (.leaf ⟨⟨[], [], (.coupled 12 ⟨[0, 0, 762998], [0, 0, 780748], [0, 0, 798497], [0, 0, 816246], [0, 0, 833995]⟩)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p36_21 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨37, 64⟩, uShiftU := ⟨38, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ } t_bn_p36_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_22 : SlimCountTreeJ := .split 1 t_bn_p36_20 t_bn_p36_21

private theorem ok_bn_p36_22 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨37, 64⟩, uShiftU := ⟨38, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ } t_bn_p36_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨37, 64⟩, uShiftU := ⟨38, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨37, 64⟩, uShiftU := ⟨38, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_20 ok_bn_p36_21

private def t_bn_p36_23 : SlimCountTreeJ := .split 3 t_bn_p36_19 t_bn_p36_22

private theorem ok_bn_p36_23 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ } t_bn_p36_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨36, 64⟩, uShiftU := ⟨37, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨37, 64⟩, uShiftU := ⟨38, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_19 ok_bn_p36_22

private def t_bn_p36_24 : SlimCountTreeJ := .split 4 t_bn_p36_18 t_bn_p36_23

private theorem ok_bn_p36_24 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ } t_bn_p36_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_18 ok_bn_p36_23

private def t_bn_p36_25 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 7361631], [0, 0, 0, 7507780], [0, 0, 0, 7653929], [0, 0, 0, 7800077], [0, 0, 0, 7946226]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 2 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 6, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9674493], [0, 0, 0, 9871071], [0, 0, 0, 10067648], [0, 0, 0, 10264226], [0, 0, 0, 10460804]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p36_25 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨38, 64⟩, uShiftU := ⟨39, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ } t_bn_p36_25 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_26 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(true, ⟨false, 74311808793973525⟩), (true, ⟨false, 66910668344643533⟩), (true, ⟨false, 65985525788477284⟩), (true, ⟨false, 65522954510394159⟩), (true, ⟨false, 65508499157954061⟩)], [(true, ⟨false, 65230346555923119⟩), (true, ⟨false, 65195577480669251⟩), (true, ⟨false, 65186885211855784⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 7394157], [0, 0, 0, 7540306], [0, 0, 0, 7686455], [0, 0, 0, 7832603], [0, 0, 0, 7978752]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 2 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5581888], [0, 0, 0, 5638499], [0, 0, 0, 5695110], [0, 0, 0, 5751721], [0, 0, 0, 5808332]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5808332], [0, 0, 0, 5864944], [0, 0, 0, 5921555], [0, 0, 0, 5978166], [0, 0, 0, 6034777]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 36448172216264709⟩), (false, ⟨false, 33844731343674372⟩), (false, ⟨false, 32543010907379204⟩), (false, ⟨false, 31892150689231620⟩), (false, ⟨false, 31566720580157828⟩), (false, ⟨false, 31404005525620932⟩), (false, ⟨false, 31322647998352484⟩), (false, ⟨false, 31281969234718260⟩), (false, ⟨false, 31261629852901148⟩), (true, ⟨false, 49095764404952196⟩), (true, ⟨false, 44298064828212540⟩), (true, ⟨false, 43098639934027626⟩), (true, ⟨false, 42498927486935169⟩), (true, ⟨false, 42199071263388940⟩), (true, ⟨false, 42124107207502383⟩), (true, ⟨false, 42114736700516563⟩)], [(true, ⟨false, 41351626037858876⟩), (true, ⟨false, 41160848372194454⟩), (true, ⟨false, 41113153955778348⟩), (true, ⟨false, 41089306747570295⟩), (true, ⟨false, 41086325846544288⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 7309506], [0, 0, 0, 7455655], [0, 0, 0, 7601804], [0, 0, 0, 7747953], [0, 0, 0, 7894101]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))))

private theorem ok_bn_p36_26 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨38, 64⟩, uShiftU := ⟨39, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ } t_bn_p36_26 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_27 : SlimCountTreeJ := .split 1 t_bn_p36_25 t_bn_p36_26

private theorem ok_bn_p36_27 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨38, 64⟩, uShiftU := ⟨39, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ } t_bn_p36_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨38, 64⟩, uShiftU := ⟨39, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨38, 64⟩, uShiftU := ⟨39, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_25 ok_bn_p36_26

private def t_bn_p36_28 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10688079], [0, 0, 0, 10884656], [0, 0, 0, 11081234], [0, 0, 0, 11277811], [0, 0, 0, 11474389]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩)) (.split 2 (.leaf ⟨⟨[(true, ⟨false, 61532208338788557⟩), (true, ⟨false, 56404524310556177⟩), (true, ⟨false, 53840682296439987⟩), (true, ⟨false, 52558761289381892⟩), (true, ⟨false, 52398521163499630⟩), (true, ⟨false, 52358461132029064⟩)], [], (.normalized 17 (.active ⟨[0, 0, 0, 3577196], [0, 0, 0, 3644418], [0, 0, 0, 3711640], [0, 0, 0, 3778862], [0, 0, 0, 3846084]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 7, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10460804], [0, 0, 0, 10657381], [0, 0, 0, 10853959], [0, 0, 0, 11050536], [0, 0, 0, 11247114]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(true, ⟨false, 77675171466971434⟩), (true, ⟨false, 69713470572141790⟩), (true, ⟨false, 69215864266214937⟩), (true, ⟨false, 69153663477974080⟩), (true, ⟨false, 69122563083853651⟩)], [(true, ⟨false, 68969369345627635⟩), (true, ⟨false, 68950220128349383⟩), (true, ⟨false, 68940645519710257⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 7978752], [0, 0, 0, 8124901], [0, 0, 0, 8271050], [0, 0, 0, 8417198], [0, 0, 0, 8563347]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 2 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6034777], [0, 0, 0, 6091388], [0, 0, 0, 6148000], [0, 0, 0, 6204611], [0, 0, 0, 6261222]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [6], 5, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 36448172216264709⟩), (false, ⟨false, 35146451779969540⟩), (false, ⟨false, 34821021670895748⟩), (false, ⟨false, 34780342907261524⟩), (false, ⟨false, 34760003525444412⟩), (true, ⟨false, 51338006186950802⟩), (true, ⟨false, 48658876175831148⟩), (true, ⟨false, 47319311170271321⟩), (true, ⟨false, 46649528667491407⟩), (true, ⟨false, 46314637416101450⟩), (true, ⟨false, 46147191790406472⟩), (true, ⟨false, 46063468977558983⟩), (true, ⟨false, 46021607571135238⟩), (true, ⟨false, 46011142219529302⟩)], [(true, ⟨false, 45507824215731310⟩), (true, ⟨false, 45256165213832314⟩), (true, ⟨false, 45130335712882816⟩), (true, ⟨false, 45067420962408067⟩), (true, ⟨false, 45035963587170692⟩), (true, ⟨false, 45020234899552005⟩), (true, ⟨false, 45012370555742661⟩), (true, ⟨false, 45008438383837989⟩), (true, ⟨false, 44978939414529699⟩), (true, ⟨false, 44964189929875554⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 7865719], [0, 0, 0, 8011868], [0, 0, 0, 8158017], [0, 0, 0, 8304166], [0, 0, 0, 8450315]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩)))))

private theorem ok_bn_p36_28 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨39, 64⟩, uShiftU := ⟨40, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ } t_bn_p36_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_29 : SlimCountTreeJ := .split 3 t_bn_p36_27 t_bn_p36_28

private theorem ok_bn_p36_29 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ } t_bn_p36_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨38, 64⟩, uShiftU := ⟨39, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨39, 64⟩, uShiftU := ⟨40, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_27 ok_bn_p36_28

private def t_bn_p36_30 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 2 (.split 0 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5425718], [0, 0, 0, 5538940], [0, 0, 0, 5652163], [0, 0, 0, 5765385], [0, 0, 0, 5878607]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 6, true⟩)) (.split 2 (.split 0 (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 448031], [0, 0, 457612], [0, 0, 467192], [0, 0, 476773], [0, 0, 486354]⟩)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.ownSingle 7)⟩, [], [4, 6], 5, true⟩))))

private theorem ok_bn_p36_30 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨38, 64⟩, uShiftU := ⟨39, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ } t_bn_p36_30 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_31 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 2 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 6, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5450985], [0, 0, 0, 5507596], [0, 0, 0, 5564207], [0, 0, 0, 5620818], [0, 0, 0, 5677429]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5677429], [0, 0, 0, 5734041], [0, 0, 0, 5790652], [0, 0, 0, 5847263], [0, 0, 0, 5903874]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.split 2 (.split 0 (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 450170], [0, 0, 459750], [0, 0, 469331], [0, 0, 478911], [0, 0, 488492]⟩)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p36_31 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨38, 64⟩, uShiftU := ⟨39, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ } t_bn_p36_31 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_32 : SlimCountTreeJ := .split 1 t_bn_p36_30 t_bn_p36_31

private theorem ok_bn_p36_32 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨38, 64⟩, uShiftU := ⟨39, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ } t_bn_p36_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨38, 64⟩, uShiftU := ⟨39, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨38, 64⟩, uShiftU := ⟨39, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_30 ok_bn_p36_31

private def t_bn_p36_33 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 2 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10233528], [0, 0, 0, 10430106], [0, 0, 0, 10626684], [0, 0, 0, 10823261], [0, 0, 0, 11019839]⟩) (.active ⟨[0, 0, 1641173, 0], [0, 0, 1688401, 0], [0, 0, 1735629, 0], [0, 0, 1782858, 0], [0, 0, 1830086, 0]⟩))⟩, [], [4], 6, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 80706667050300426⟩), (false, ⟨false, 80381236941226634⟩), (false, ⟨false, 80340558177592410⟩), (false, ⟨false, 80335473332138132⟩), (true, ⟨false, 20193945245136347⟩), (true, ⟨false, 17669702089494303⟩), (true, ⟨false, 16407580511673281⟩), (true, ⟨false, 15776519722762770⟩), (true, ⟨false, 15756799073109316⟩)], [], (.normalized 17 (.active ⟨[0, 0, 0, 3432857], [0, 0, 0, 3500079], [0, 0, 0, 3567301], [0, 0, 0, 3634523], [0, 0, 0, 3701745]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.ownSingle 5)⟩, [], [4, 6], 6, true⟩))))

private theorem ok_bn_p36_33 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨39, 64⟩, uShiftU := ⟨40, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ } t_bn_p36_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_34 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 2 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4560602], [0, 0, 0, 4604333], [0, 0, 0, 4648064], [0, 0, 0, 4691795], [0, 0, 0, 4735525]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4735525], [0, 0, 0, 4779256], [0, 0, 0, 4822987], [0, 0, 0, 4866718], [0, 0, 0, 4910448]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.split 2 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 72896344432529417⟩), (false, ⟨false, 70292903559939080⟩), (false, ⟨false, 70130188505402184⟩), (false, ⟨false, 70109849123585072⟩), (true, ⟨false, 14086986225266444⟩), (true, ⟨false, 7043493112633222⟩), (true, ⟨false, 6603274793093645⟩), (true, ⟨false, 6548247503151198⟩), (true, ⟨false, 6534490680665586⟩)], [], (.coupled 15 ⟨[0, 0, 376012], [0, 0, 379647], [0, 0, 383282], [0, 0, 386917], [0, 0, 390552]⟩)⟩, [], [4], 5, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 682819], [0, 0, 689262], [0, 0, 695705], [0, 0, 702148], [0, 0, 708592]⟩)⟩, [], [4], 5, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.ownSingle 7)⟩, [], [6], 5, true⟩))))

private theorem ok_bn_p36_34 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨39, 64⟩, uShiftU := ⟨40, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ } t_bn_p36_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_35 : SlimCountTreeJ := .split 1 t_bn_p36_33 t_bn_p36_34

private theorem ok_bn_p36_35 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨39, 64⟩, uShiftU := ⟨40, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ } t_bn_p36_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨39, 64⟩, uShiftU := ⟨40, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨39, 64⟩, uShiftU := ⟨40, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_33 ok_bn_p36_34

private def t_bn_p36_36 : SlimCountTreeJ := .split 3 t_bn_p36_32 t_bn_p36_35

private theorem ok_bn_p36_36 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ } t_bn_p36_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨38, 64⟩, uShiftU := ⟨39, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨39, 64⟩, uShiftU := ⟨40, 64⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_32 ok_bn_p36_35

private def t_bn_p36_37 : SlimCountTreeJ := .split 4 t_bn_p36_29 t_bn_p36_36

private theorem ok_bn_p36_37 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ } t_bn_p36_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_29 ok_bn_p36_36

private def t_bn_p36_38 : SlimCountTreeJ := .split 3 t_bn_p36_24 t_bn_p36_37

private theorem ok_bn_p36_38 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ } t_bn_p36_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_24 ok_bn_p36_37

private def t_bn_p36_39 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_39 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨3613, 50000⟩, a0U := ⟨7226, 50000⟩ } t_bn_p36_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_40 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p36_40 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨7226, 100000⟩, a0U := ⟨10839, 100000⟩ } t_bn_p36_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_41 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_41 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨10839, 100000⟩, a0U := ⟨14452, 100000⟩ } t_bn_p36_41 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_42 : SlimCountTreeJ := .split 4 t_bn_p36_40 t_bn_p36_41

private theorem ok_bn_p36_42 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨3613, 50000⟩, a0U := ⟨7226, 50000⟩ } t_bn_p36_42 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨7226, 100000⟩, a0U := ⟨10839, 100000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨10839, 100000⟩, a0U := ⟨14452, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_40 ok_bn_p36_41

private def t_bn_p36_43 : SlimCountTreeJ := .split 3 t_bn_p36_39 t_bn_p36_42

private theorem ok_bn_p36_43 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨3613, 50000⟩, a0U := ⟨7226, 50000⟩ } t_bn_p36_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨3613, 50000⟩, a0U := ⟨7226, 50000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨3613, 50000⟩, a0U := ⟨7226, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_39 ok_bn_p36_42

private def t_bn_p36_44 : SlimCountTreeJ := .split 4 t_bn_p36_38 t_bn_p36_43

private theorem ok_bn_p36_44 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨3613, 50000⟩, a0U := ⟨7226, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_38 ok_bn_p36_43

private def t_bn_p36_45 : SlimCountTreeJ := .split 3 t_bn_p36_15 t_bn_p36_44

private theorem ok_bn_p36_45 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_15 ok_bn_p36_44

private def t_bn_p36_46 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 3693729], [0, 0, 0, 3968241], [0, 0, 0, 4242753], [0, 0, 0, 4517265], [0, 0, 0, 4791778]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 18 (.active ⟨[0, 0, 0, 2918420], [0, 0, 0, 3133198], [0, 0, 0, 3347977], [0, 0, 0, 3562755], [0, 0, 0, 3777533]⟩) (.active ⟨[0, 0, 0, 439558], [0, 0, 0, 224780], [0, 0, 0, 10001], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_46 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_46 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_47 : SlimCountTreeJ := .split 3 t_bn_p36_45 t_bn_p36_46

private theorem ok_bn_p36_47 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_45 ok_bn_p36_46

private def t_bn_p36_48 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_48 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_48 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_49 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[(true, ⟨false, 26477373934414692⟩), (true, ⟨false, 22064478278678910⟩), (true, ⟨false, 19858030450811019⟩), (true, ⟨false, 18754806536877073⟩), (true, ⟨false, 18203194579910100⟩), (true, ⟨false, 18065291590668357⟩), (true, ⟨false, 17996340096047485⟩), (true, ⟨false, 17979102222392267⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.split 4 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward)))

private theorem ok_bn_p36_49 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ } t_bn_p36_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_50 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[(true, ⟨false, 29863923275233537⟩), (true, ⟨false, 24886602729361281⟩), (true, ⟨false, 22397942456425153⟩), (true, ⟨false, 21775777388191121⟩), (true, ⟨false, 21464694854074105⟩), (true, ⟨false, 21386924220544851⟩), (true, ⟨false, 21367481562162537⟩), (true, ⟨false, 21357760232971380⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 676172], [0, 0, 0, 616555], [0, 0, 0, 556939], [0, 0, 0, 497322], [0, 0, 0, 437705]⟩) (.active ⟨[0, 0, 0, 2595601], [0, 0, 0, 2655218], [0, 0, 0, 2714834], [0, 0, 0, 2774451], [0, 0, 0, 2834068]⟩))⟩, [], [4], 5, true⟩))) (.split 1 (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) .leafJointInward))

private theorem ok_bn_p36_50 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ } t_bn_p36_50 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_51 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 4 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 70818436901101923⟩), (false, ⟨false, 66650508921634997⟩), (false, ⟨false, 64566544931901534⟩), (false, ⟨false, 63524562937034802⟩), (false, ⟨false, 63003571939601436⟩), (false, ⟨false, 62743076440884753⟩), (false, ⟨false, 62612828691526412⟩), (false, ⟨false, 62580266754186826⟩), (false, ⟨false, 62563985785517033⟩), (false, ⟨false, 62559915543349585⟩), (true, ⟨false, 8335855958933852⟩), (true, ⟨false, 4167927979466926⟩), (true, ⟨false, 2083963989733463⟩), (true, ⟨false, 1041981994866731⟩), (true, ⟨false, 520990997433365⟩), (true, ⟨false, 260495498716682⟩), (true, ⟨false, 130247749358341⟩), (true, ⟨false, 65123874679170⟩)], [(false, ⟨false, 62540581893054206⟩), (false, ⟨false, 62538165186767283⟩), (false, ⟨false, 62537863098481417⟩), (false, ⟨false, 62537712054338484⟩), (false, ⟨false, 62537636532267018⟩), (false, ⟨false, 62537598771231285⟩), (false, ⟨false, 62537579890713418⟩), (true, ⟨false, 56983390344273⟩), (true, ⟨false, 52913148176825⟩), (true, ⟨false, 51895587634963⟩), (true, ⟨false, 51863788868029⟩), (true, ⟨false, 51847889484562⟩), (false, ⟨false, 62537566463235745⟩), (true, ⟨false, 51835231308418⟩)], (.coupled 14 ⟨[0, 0, 463346], [0, 0, 472927], [0, 0, 482507], [0, 0, 492088], [0, 0, 501668]⟩)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 1 (.split 4 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) .leafJointInward))

private theorem ok_bn_p36_51 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ } t_bn_p36_51 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_52 : SlimCountTreeJ := .split 4 t_bn_p36_50 t_bn_p36_51

private theorem ok_bn_p36_52 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ } t_bn_p36_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_50 ok_bn_p36_51

private def t_bn_p36_53 : SlimCountTreeJ := .split 3 t_bn_p36_49 t_bn_p36_52

private theorem ok_bn_p36_53 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ } t_bn_p36_53 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_49 ok_bn_p36_52

private def t_bn_p36_54 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_54 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨3613, 50000⟩, a0U := ⟨7226, 50000⟩ } t_bn_p36_54 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_55 : SlimCountTreeJ := .split 4 t_bn_p36_53 t_bn_p36_54

private theorem ok_bn_p36_55 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_55 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨3613, 50000⟩, a0U := ⟨7226, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_53 ok_bn_p36_54

private def t_bn_p36_56 : SlimCountTreeJ := .split 3 t_bn_p36_48 t_bn_p36_55

private theorem ok_bn_p36_56 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_48 ok_bn_p36_55

private def pc_bn_p36_57 : ProbSlabCache :=
  { n := 14, pL := ⟨72, 200⟩, pU := ⟨73, 200⟩,
    massTbl := [(⟨false, 1998167513762301⟩, ⟨false, 2230074519853063⟩), (⟨false, 16079741724921812⟩, ⟨false, 17561836843842872⟩), (⟨false, 60077460224215798⟩, ⟨false, 64210465960300569⟩), (⟨false, 138130853428905428⟩, ⟨false, 144473548410676212⟩), (⟨false, 218344636424037123⟩, ⟨false, 223482520197764828⟩), (⟨false, 251010369432356534⟩, ⟨false, 251417835222485932⟩), (⟨false, 212133798468971379⟩, ⟨false, 216422326400343063⟩), (⟨false, 136371727587195672⟩, ⟨false, 142171696982903016⟩), (⟨false, 67120459671821556⟩, ⟨false, 71505646809314718⟩), (⟨false, 25170172376933584⟩, ⟨false, 27401114000420160⟩), (⟨false, 7079110981012070⟩, ⟨false, 7875123315082023⟩), (⟨false, 1447999973388696⟩, ⟨false, 1646052976380904⟩), (⟨false, 203624996257774⟩, ⟨false, 236539108810641⟩), (⟨false, 17621393906914⟩, ⟨false, 20917449961464⟩), (⟨false, 708002433760⟩, ⟨false, 858815437113⟩)],
    cumHiTbl := [⟨false, 2230074519853063⟩, ⟨false, 19791911363695935⟩, ⟨false, 84002377323996504⟩, ⟨false, 228475925734672716⟩, ⟨false, 451958445932437544⟩, ⟨false, 703376281154923476⟩, ⟨false, 915510079623897858⟩, ⟨false, 1051881807211096962⟩, ⟨false, 1119002266882921521⟩, ⟨false, 1144172439259857107⟩, ⟨false, 1151251550240870178⟩, ⟨false, 1152699550214259238⟩, ⟨false, 1152903175210517103⟩, ⟨false, 1152920796604424045⟩, ⟨false, 1152921504606857806⟩],
    cdfMidTbl := [⟨⟨false, 2111166020900595⟩, ⟨false, 2111166020900596⟩⟩, ⟨⟨false, 18917703363756303⟩, ⟨false, 18917703363756332⟩⟩, ⟨⟨false, 81035983542742607⟩, ⟨false, 81035983542742727⟩⟩, ⟨⟨false, 222324620812593587⟩, ⟨false, 222324620812594071⟩⟩, ⟨⟨false, 443261264386526874⟩, ⟨false, 443261264386528359⟩⟩, ⟨⟨false, 694522545313745436⟩, ⟨false, 694522545313748923⟩⟩, ⟨⟨false, 908833637869312443⟩, ⟨false, 908833637869318933⟩⟩, ⟨⟨false, 1048105832471250555⟩, ⟨false, 1048105832471260477⟩⟩, ⟨⟨false, 1117400576354077017⟩, ⟨false, 1117400576354089942⟩⟩, ⟨⟨false, 1143669172074363937⟩, ⟨false, 1143669172074378864⟩⟩, ⟨⟨false, 1151137694386994316⟩, ⟨false, 1151137694387010244⟩⟩, ⟨⟨false, 1152681987770711036⟩, ⟨false, 1152681987770727328⟩⟩, ⟨⟨false, 1152901519673298215⟩, ⟨false, 1152901519673314598⟩⟩, ⟨⟨false, 1152920724575786973⟩, ⟨false, 1152920724575803384⟩⟩, ⟨⟨false, 1152921504606840438⟩, ⟨false, 1152921504606856850⟩⟩] }

private theorem pc_bn_p36_57_eq :
    pc_bn_p36_57 = buildProbSlabCache spec_bn_p36.n ⟨72, 200⟩ ⟨73, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p36_58 : ProbSlabCache :=
  { n := 14, pL := ⟨73, 200⟩, pU := ⟨74, 200⟩,
    massTbl := [(⟨false, 1788823255187203⟩, ⟨false, 1998167513762302⟩), (⟨false, 14708102320428118⟩, ⟨false, 16079741724921840⟩), (⟨false, 56147596953380296⟩, ⟨false, 60077460224215889⟩), (⟨false, 131902291255559916⟩, ⟨false, 138130853428905792⟩), (⟨false, 213032668813543579⟩, ⟨false, 218344636424038124⟩), (⟨false, 250228849082574362⟩, ⟨false, 251010369432358536⟩), (⟨false, 216422326400340060⟩, ⟨false, 220439700382271370⟩), (⟨false, 142171696982899584⟩, ⟨false, 147959526787194408⟩), (⟨false, 71505646809311715⟩, ⟨false, 76034756821197174⟩), (⟨false, 27401114000418158⟩, ⟨false, 29770222247453688⟩), (⟨false, 7875123315080021⟩, ⟨false, 8742049390125051⟩), (⟨false, 1646052976380176⟩, ⟨false, 1866988902941708⟩), (⟨false, 236539108810550⟩, ⟨false, 274121386543095⟩), (⟨false, 20917449961436⟩, ⟨false, 24767988527702⟩), (⟨false, 858815437112⟩, ⟨false, 1039019926899⟩)],
    cumHiTbl := [⟨false, 1998167513762302⟩, ⟨false, 18077909238684142⟩, ⟨false, 78155369462900031⟩, ⟨false, 216286222891805823⟩, ⟨false, 434630859315843947⟩, ⟨false, 685641228748202483⟩, ⟨false, 902063555148545546⟩, ⟨false, 1044235252131448562⟩, ⟨false, 1115740898940763280⟩, ⟨false, 1143142012941183440⟩, ⟨false, 1151017136256265463⟩, ⟨false, 1152663189232646367⟩, ⟨false, 1152899728341457008⟩, ⟨false, 1152920645791418472⟩, ⟨false, 1152921504606855585⟩],
    cdfMidTbl := [⟨⟨false, 1890806809582160⟩, ⟨false, 1890806809582161⟩⟩, ⟨⟨false, 17271361806104232⟩, ⟨false, 17271361806104247⟩⟩, ⟨⟨false, 75358793818660906⟩, ⟨false, 75358793818661012⟩⟩, ⟨⟨false, 210360414464444798⟩, ⟨false, 210360414464445268⟩⟩, ⟨⟨false, 426069525713686408⟩, ⟨false, 426069525713687879⟩⟩, ⟨⟨false, 676735449457864350⟩, ⟨false, 676735449457867823⟩⟩, ⟨⟨false, 895201205132136456⟩, ⟨false, 895201205132142932⟩⟩, ⟨⟨false, 1040269374907936584⟩, ⟨false, 1040269374907946492⟩⟩, ⟨⟨false, 1114021917743557233⟩, ⟨false, 1114021917743570144⟩⟩, ⟨⟨false, 1142590096391346013⟩, ⟨false, 1142590096391362928⟩⟩, ⟨⟨false, 1150889547500486204⟩, ⟨false, 1150889547500504120⟩⟩, ⟨⟨false, 1152643078672665172⟩, ⟨false, 1152643078672683452⟩⟩, ⟨⟨false, 1152897791204592298⟩, ⟨false, 1152897791204610760⟩⟩, ⟨⟨false, 1152920559670504910⟩, ⟨false, 1152920559670523386⟩⟩, ⟨⟨false, 1152921504606837251⟩, ⟨false, 1152921504606855728⟩⟩] }

private theorem pc_bn_p36_58_eq :
    pc_bn_p36_58 = buildProbSlabCache spec_bn_p36.n ⟨73, 200⟩ ⟨74, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p36_59 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_59 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_59 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_60 : SlimCountTreeJ :=
  (.slim (.split 4 (.leaf ⟨⟨[(true, ⟨false, 34451534864355468⟩), (true, ⟨false, 28709612386962890⟩), (true, ⟨false, 25838651148266601⟩), (true, ⟨false, 24403170528918456⟩), (true, ⟨false, 24313452990209197⟩), (true, ⟨false, 24302238297870539⟩)], [], (.coupledZero 16)⟩, [], [4], 5, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 57275699196987399⟩), (false, ⟨false, 54672258324397062⟩), (false, ⟨false, 54509543269860166⟩), (false, ⟨false, 54489203888043054⟩), (false, ⟨false, 54479034197134498⟩), (true, ⟨false, 13097116326640566⟩), (true, ⟨false, 11459976785810495⟩), (true, ⟨false, 10641407015395459⟩), (true, ⟨false, 10539085794093579⟩), (true, ⟨false, 10513505488768109⟩)], [(false, ⟨false, 54078284814769213⟩), (false, ⟨false, 53978097469177891⟩), (false, ⟨false, 53953050632780060⟩), (false, ⟨false, 53940527214581145⟩), (false, ⟨false, 53937396360031416⟩)], (.coupledZero 19)⟩, [], [4], 6, true⟩))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p36_60 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ } t_bn_p36_60 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_61 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(true, ⟨false, 36205729024105513⟩), (true, ⟨false, 30171440853421261⟩), (true, ⟨false, 27154296768079135⟩), (true, ⟨false, 26400010746743603⟩), (true, ⟨false, 26211439241409720⟩), (true, ⟨false, 26117153488742778⟩), (true, ⟨false, 26070010612409307⟩), (true, ⟨false, 26046439174242572⟩), (true, ⟨false, 26034653455159204⟩)], [], (.coupledZero 17)⟩, [], [4], 5, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(true, ⟨false, 32332612870664731⟩), (true, ⟨false, 26943844058887276⟩), (true, ⟨false, 24249459652998548⟩), (true, ⟨false, 22902267450054184⟩), (true, ⟨false, 22228671348582002⟩), (true, ⟨false, 21891873297845911⟩), (true, ⟨false, 21723474272477866⟩), (true, ⟨false, 21639274759793843⟩), (true, ⟨false, 21618224881622837⟩), (true, ⟨false, 21607699942537334⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)))) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(true, ⟨false, 34032595335220752⟩), (true, ⟨false, 28360496112683960⟩), (true, ⟨false, 25524446501415564⟩), (true, ⟨false, 24106421695781366⟩), (true, ⟨false, 23397409292964267⟩), (true, ⟨false, 23308782742612129⟩), (true, ⟨false, 23286626105024094⟩), (true, ⟨false, 23275547786230077⟩)], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 7, true⟩) (.leaf ⟨⟨[(true, ⟨false, 35705471952179761⟩), (true, ⟨false, 29754559960149801⟩), (true, ⟨false, 26779103964134821⟩), (true, ⟨false, 25291375966127331⟩), (true, ⟨false, 24919443966625458⟩)], [], (.coupledZero 16)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p36_61 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨21, 32⟩, uShiftU := ⟨22, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ } t_bn_p36_61 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_62 : SlimCountTreeJ :=
  (.split 3 (.split 4 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4, 6], 7, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 5, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.coupled 15 ⟨[0, 0, 452820], [0, 0, 459969], [0, 0, 467118], [0, 0, 474267], [0, 0, 481417]⟩)⟩, [], [4], 4, true⟩))) (.split 4 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 5, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 4, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[(false, ⟨false, 72338798582799690⟩), (false, ⟨false, 67410689762483880⟩), (false, ⟨false, 66794676159944403⟩), (false, ⟨false, 66717674459626968⟩), (false, ⟨false, 66698424034547609⟩), (false, ⟨false, 66688798822007930⟩), (false, ⟨false, 66683986215738090⟩), (true, ⟨false, 9856217640631619⟩), (true, ⟨false, 4928108820315809⟩), (true, ⟨false, 3696081615236856⟩), (true, ⟨false, 3542078214601987⟩), (true, ⟨false, 3537265608332147⟩)], [], (.coupled 17 ⟨[0, 0, 294453], [0, 0, 298786], [0, 0, 303120], [0, 0, 307453], [0, 0, 311786]⟩)⟩, [], [4], 5, true⟩))))

private theorem ok_bn_p36_62 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨21, 32⟩, uShiftU := ⟨22, 32⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ } t_bn_p36_62 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_63 : SlimCountTreeJ := .split 4 t_bn_p36_61 t_bn_p36_62

private theorem ok_bn_p36_63 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨21, 32⟩, uShiftU := ⟨22, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ } t_bn_p36_63 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨21, 32⟩, uShiftU := ⟨22, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨3613, 100000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨21, 32⟩, uShiftU := ⟨22, 32⟩, a0L := ⟨3613, 100000⟩, a0U := ⟨7226, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_61 ok_bn_p36_62

private def t_bn_p36_64 : SlimCountTreeJ := .split 3 t_bn_p36_60 t_bn_p36_63

private theorem ok_bn_p36_64 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ } t_bn_p36_64 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨21, 32⟩, uShiftU := ⟨22, 32⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_60 ok_bn_p36_63

private def t_bn_p36_65 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_65 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨3613, 50000⟩, a0U := ⟨7226, 50000⟩ } t_bn_p36_65 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_66 : SlimCountTreeJ := .split 4 t_bn_p36_64 t_bn_p36_65

private theorem ok_bn_p36_66 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_66 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨3613, 50000⟩, a0U := ⟨7226, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_64 ok_bn_p36_65

private def t_bn_p36_67 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 18 (.active ⟨[0, 0, 0, 3767752], [0, 0, 0, 3982530], [0, 0, 0, 4197308], [0, 0, 0, 4412087], [0, 0, 0, 4626865]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)

private theorem ok_bn_p36_67 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_67 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_68 : SlimCountTreeJ := .split 3 t_bn_p36_66 t_bn_p36_67

private theorem ok_bn_p36_68 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_68 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_66 ok_bn_p36_67

private def t_bn_p36_69 : SlimCountTreeJ := .split 0 t_bn_p36_59 t_bn_p36_68

private theorem ok_bn_p36_69 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_69 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_59 ok_bn_p36_68

private def t_bn_p36_70 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_70 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨843283, 4000000⟩, lamU := ⟨963752, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_70 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_71 : SlimCountTreeJ := .split 1 t_bn_p36_69 t_bn_p36_70

private theorem ok_bn_p36_71 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_71 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨722814, 4000000⟩, lamU := ⟨843283, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨843283, 4000000⟩, lamU := ⟨963752, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_69 ok_bn_p36_70

private def t_bn_p36_72 : SlimCountTreeJ := .split 3 t_bn_p36_56 t_bn_p36_71

private theorem ok_bn_p36_72 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_56 ok_bn_p36_71

private def t_bn_p36_73 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_73 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_73 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_74 : SlimCountTreeJ := .split 2 t_bn_p36_72 t_bn_p36_73

private theorem ok_bn_p36_74 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_72 ok_bn_p36_73

private def t_bn_p36_75 : SlimCountTreeJ := .split 1 t_bn_p36_47 t_bn_p36_74

private theorem ok_bn_p36_75 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_75 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_47 ok_bn_p36_74

private def t_bn_p36_76 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 28)⟩, [], [4], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4], 4, true⟩)) .leafJointInward))))

private theorem ok_bn_p36_76 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_76 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_77 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 22 (.active ⟨[0, 0, 0, 2836183], [0, 0, 0, 2932431], [0, 0, 0, 3028679], [0, 0, 0, 3124926], [0, 0, 0, 3221174]⟩) (.active ⟨[0, 0, 0, 478225], [0, 0, 0, 381977], [0, 0, 0, 285730], [0, 0, 0, 189482], [0, 0, 0, 93235]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p36_77 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_77 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_78 : SlimCountTreeJ := .split 1 t_bn_p36_76 t_bn_p36_77

private theorem ok_bn_p36_78 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_78 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_76 ok_bn_p36_77

private def t_bn_p36_79 : SlimCountTreeJ := .split 3 t_bn_p36_75 t_bn_p36_78

private theorem ok_bn_p36_79 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_75 ok_bn_p36_78

private def t_bn_p36_80 : SlimCountTreeJ := .split 1 t_bn_p36_14 t_bn_p36_79

private theorem ok_bn_p36_80 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_80 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_14 ok_bn_p36_79

private def t_bn_p36_81 : SlimCountTreeJ := .split 3 t_bn_p36_5 t_bn_p36_80

private theorem ok_bn_p36_81 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_81 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_5 ok_bn_p36_80

private def t_bn_p36_82 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_82 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 500000⟩, lamU := ⟨240938, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_82 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_83 : SlimCountTreeJ := .split 1 t_bn_p36_81 t_bn_p36_82

private theorem ok_bn_p36_83 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      spec_bn_p36.rootBoxShift t_bn_p36_83 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 500000⟩, lamU := ⟨240938, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_81 ok_bn_p36_82

private def t_bn_p36_84 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))))

private theorem ok_bn_p36_84 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_84 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_85 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_85 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨120469, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_85 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_86 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p36_86 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_86 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_87 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18551541], [0, 0, 0, 17387542], [0, 0, 0, 16223543], [0, 0, 0, 15059544], [0, 0, 0, 13895545]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12653020], [0, 0, 0, 11862456], [0, 0, 0, 11071892], [0, 0, 0, 10281328], [0, 0, 0, 9490764]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩)))))

private theorem ok_bn_p36_87 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨120469, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_87 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_88 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12888016], [0, 0, 0, 12092989], [0, 0, 0, 11297962], [0, 0, 0, 10502935], [0, 0, 0, 9707908]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12892452], [0, 0, 0, 12103678], [0, 0, 0, 11314904], [0, 0, 0, 10526129], [0, 0, 0, 9737355]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩))))

private theorem ok_bn_p36_88 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120469, 8000000⟩, lamU := ⟨240938, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_88 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_89 : SlimCountTreeJ := .split 1 t_bn_p36_87 t_bn_p36_88

private theorem ok_bn_p36_89 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_89 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨120469, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120469, 8000000⟩, lamU := ⟨240938, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_87 ok_bn_p36_88

private def t_bn_p36_90 : SlimCountTreeJ := .split 3 t_bn_p36_86 t_bn_p36_89

private theorem ok_bn_p36_90 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_90 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_86 ok_bn_p36_89

private def t_bn_p36_91 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p36_91 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_91 = true := by
  prawitz_kernel_rfl

private def pc_bn_p36_92 : ProbSlabCache :=
  { n := 14, pL := ⟨146, 400⟩, pU := ⟨147, 400⟩,
    massTbl := [(⟨false, 1890806809582160⟩, ⟨false, 1998167513762302⟩), (⟨false, 15380554996522072⟩, ⟨false, 16079741724921840⟩), (⟨false, 58087432012556674⟩, ⟨false, 60077460224215889⟩), (⟨false, 135001620645783892⟩, ⟨false, 138130853428905792⟩), (⟨false, 215709111249241610⟩, ⟨false, 218344636424038124⟩), (⟨false, 250665923744177942⟩, ⟨false, 251010369432358536⟩), (⟨false, 216422326400340060⟩, ⟨false, 218465755674275109⟩), (⟨false, 142171696982899584⟩, ⟨false, 145068169775803560⟩), (⟨false, 71505646809311715⟩, ⟨false, 73752542835623652⟩), (⟨false, 27401114000418158⟩, ⟨false, 28568178647792784⟩), (⟨false, 7875123315080021⟩, ⟨false, 8299451109141192⟩), (⟨false, 1646052976380176⟩, ⟨false, 1753531172179332⟩), (⟨false, 236539108810550⟩, ⟨false, 254712531927308⟩), (⟨false, 20917449961436⟩, ⟨false, 22768465912626⟩), (⟨false, 858815437112⟩, ⟨false, 944936332342⟩)],
    cumHiTbl := [⟨false, 1998167513762302⟩, ⟨false, 18077909238684142⟩, ⟨false, 78155369462900031⟩, ⟨false, 216286222891805823⟩, ⟨false, 434630859315843947⟩, ⟨false, 685641228748202483⟩, ⟨false, 902063555148545546⟩, ⟨false, 1044235252131448562⟩, ⟨false, 1115740898940763280⟩, ⟨false, 1143142012941183440⟩, ⟨false, 1151017136256265463⟩, ⟨false, 1152663189232646367⟩, ⟨false, 1152899728341457008⟩, ⟨false, 1152920645791418472⟩, ⟨false, 1152921504606855585⟩],
    cdfMidTbl := [⟨⟨false, 1943798992187355⟩, ⟨false, 1943798992187356⟩⟩, ⟨⟨false, 17670551390515809⟩, ⟨false, 17670551390515838⟩⟩, ⟨⟨false, 76746685399621386⟩, ⟨false, 76746685399621506⟩⟩, ⟨⟨false, 213309267369388066⟩, ⟨false, 213309267369388550⟩⟩, ⟨⟨false, 430341418103390670⟩, ⟨false, 430341418103392155⟩⟩, ⟨⟨false, 681191201792000776⟩, ⟨false, 681191201792004263⟩⟩, ⟨⟨false, 898643824930352377⟩, ⟨false, 898643824930358867⟩⟩, ⟨⟨false, 1042264266924236089⟩, ⟨false, 1042264266924246011⟩⟩, ⟨⟨false, 1114888903642541761⟩, ⟨false, 1114888903642554686⟩⟩, ⟨⟨false, 1142869204179640671⟩, ⟨false, 1142869204179655598⟩⟩, ⟨⟨false, 1150954241711563022⟩, ⟨false, 1150954241711578950⟩⟩, ⟨⟨false, 1152653302853290062⟩, ⟨false, 1152653302853306718⟩⟩, ⟨⟨false, 1152898778649407432⟩, ⟨false, 1152898778649424179⟩⟩, ⟨⟨false, 1152920603686052060⟩, ⟨false, 1152920603686068835⟩⟩, ⟨⟨false, 1152921504606837757⟩, ⟨false, 1152921504606854533⟩⟩] }

private theorem pc_bn_p36_92_eq :
    pc_bn_p36_92 = buildProbSlabCache spec_bn_p36.n ⟨146, 400⟩ ⟨147, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p36_93 : ProbSlabCache :=
  { n := 14, pL := ⟨147, 400⟩, pU := ⟨148, 400⟩,
    massTbl := [(⟨false, 1788823255187203⟩, ⟨false, 1890806809582161⟩), (⟨false, 14708102320428118⟩, ⟨false, 15380554996522086⟩), (⟨false, 56147596953380296⟩, ⟨false, 58087432012556765⟩), (⟨false, 131902291255559916⟩, ⟨false, 135001620645784256⟩), (⟨false, 213032668813543579⟩, ⟨false, 215709111249242611⟩), (⟨false, 250228849082574362⟩, ⟨false, 250665923744179944⟩), (⟨false, 218465755674272106⟩, ⟨false, 220439700382271370⟩), (⟨false, 145068169775800128⟩, ⟨false, 147959526787194408⟩), (⟨false, 73752542835620649⟩, ⟨false, 76034756821197174⟩), (⟨false, 28568178647788780⟩, ⟨false, 29770222247453688⟩), (⟨false, 8299451109140191⟩, ⟨false, 8742049390125051⟩), (⟨false, 1753531172178968⟩, ⟨false, 1866988902941708⟩), (⟨false, 254712531927126⟩, ⟨false, 274121386543095⟩), (⟨false, 22768465912612⟩, ⟨false, 24767988527702⟩), (⟨false, 944936332341⟩, ⟨false, 1039019926899⟩)],
    cumHiTbl := [⟨false, 1890806809582161⟩, ⟨false, 17271361806104247⟩, ⟨false, 75358793818661012⟩, ⟨false, 210360414464445268⟩, ⟨false, 426069525713687879⟩, ⟨false, 676735449457867823⟩, ⟨false, 895201205132142932⟩, ⟨false, 1040269374907946492⟩, ⟨false, 1114021917743570144⟩, ⟨false, 1142590096391362928⟩, ⟨false, 1150889547500504120⟩, ⟨false, 1152643078672683452⟩, ⟨false, 1152897791204610760⟩, ⟨false, 1152920559670523386⟩, ⟨false, 1152921504606855728⟩],
    cdfMidTbl := [⟨⟨false, 1839158741180195⟩, ⟨false, 1839158741180197⟩⟩, ⟨⟨false, 16880199535386531⟩, ⟨false, 16880199535386561⟩⟩, ⟨⟨false, 73991478194575922⟩, ⟨false, 73991478194576043⟩⟩, ⟨⟨false, 207439614467533246⟩, ⟨false, 207439614467533731⟩⟩, ⟨⟨false, 421815457143645363⟩, ⟨false, 421815457143646849⟩⟩, ⟨⟨false, 672274362448409519⟩, ⟨false, 672274362448413007⟩⟩, ⟨⟨false, 891735878482782131⟩, ⟨false, 891735878482788622⟩⟩, ⟨⟨false, 1038250497391158707⟩, ⟨false, 1038250497391168630⟩⟩, ⟨⟨false, 1113139776610414208⟩, ⟨false, 1113139776610427134⟩⟩, ⟨⟨false, 1142304578418572224⟩, ⟨false, 1142304578418589154⟩⟩, ⟨⟨false, 1150823010629866229⟩, ⟨false, 1150823010629884160⟩⟩, ⟨⟨false, 1152632506581140149⟩, ⟨false, 1152632506581158444⟩⟩, ⟨⟨false, 1152896764653232072⟩, ⟨false, 1152896764653250549⟩⟩, ⟨⟨false, 1152920513665042302⟩, ⟨false, 1152920513665060807⟩⟩, ⟨⟨false, 1152921504606836364⟩, ⟨false, 1152921504606854870⟩⟩] }

private theorem pc_bn_p36_93_eq :
    pc_bn_p36_93 = buildProbSlabCache spec_bn_p36.n ⟨147, 400⟩ ⟨148, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p36_94 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [10], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11094107], [0, 0, 0, 10703616], [0, 0, 0, 10313125], [0, 0, 0, 9922633], [0, 0, 0, 9532142]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18693119], [0, 0, 0, 17547731], [0, 0, 0, 16402344], [0, 0, 0, 15256956], [0, 0, 0, 14111568]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_bn_p36_94 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_92 spec_bn_p36 5
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨120469, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_94 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_95 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7836496], [0, 0, 0, 7561946], [0, 0, 0, 7287396], [0, 0, 0, 7012846], [0, 0, 0, 6738297]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18684043], [0, 0, 0, 17548404], [0, 0, 0, 16412766], [0, 0, 0, 15277127], [0, 0, 0, 14141488]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 6, true⟩))))

private theorem ok_bn_p36_95 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_93 spec_bn_p36 5
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨120469, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_95 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_96 : SlimCountTreeJ := .split 0 t_bn_p36_94 t_bn_p36_95

private theorem ok_bn_p36_96 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨120469, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_96 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨120469, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨120469, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_92_eq pc_bn_p36_93_eq ok_bn_p36_94 ok_bn_p36_95

private def t_bn_p36_97 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 23406356], [0, 0, 0, 22260969], [0, 0, 0, 21115581], [0, 0, 0, 19970193], [0, 0, 0, 18824806]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9101886], [0, 0, 0, 8549519], [0, 0, 0, 7997152], [0, 0, 0, 7444786], [0, 0, 0, 6892419]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)))

private theorem ok_bn_p36_97 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_92 spec_bn_p36 5
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨120469, 8000000⟩, lamU := ⟨240938, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_97 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_98 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))

private theorem ok_bn_p36_98 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_93 spec_bn_p36 5
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨120469, 8000000⟩, lamU := ⟨240938, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_98 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_99 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3310114], [0, 0, 0, 3728204], [0, 0, 0, 4146294], [0, 0, 0, 4564385], [0, 0, 0, 4982475]⟩) (.active ⟨[0, 0, 0, 280777], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [8], 3, true⟩))) (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 119758280139155471⟩), (false, ⟨false, 117154839266565134⟩), (false, ⟨false, 116829409157491342⟩), (false, ⟨false, 116788730393857118⟩), (true, ⟨false, 28637645649298978⟩), (true, ⟨false, 14318822824649489⟩), (true, ⟨false, 12528969971568302⟩), (true, ⟨false, 11634043545027709⟩), (true, ⟨false, 11410311938392560⟩), (true, ⟨false, 11382345487563166⟩), (true, ⟨false, 11368362262148469⟩)], [(true, ⟨false, 11365586783080561⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 3358338], [0, 0, 0, 3646269], [0, 0, 0, 3934200], [0, 0, 0, 4222131], [0, 0, 0, 4510062]⟩) (.active ⟨[0, 0, 0, 232553], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))))

private theorem ok_bn_p36_99 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_93 spec_bn_p36 5
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨120469, 8000000⟩, lamU := ⟨240938, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_99 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_100 : SlimCountTreeJ := .split 3 t_bn_p36_98 t_bn_p36_99

private theorem ok_bn_p36_100 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_93 spec_bn_p36 5
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨120469, 8000000⟩, lamU := ⟨240938, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_100 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨120469, 8000000⟩, lamU := ⟨240938, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨120469, 8000000⟩, lamU := ⟨240938, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_98 ok_bn_p36_99

private def t_bn_p36_101 : SlimCountTreeJ := .split 0 t_bn_p36_97 t_bn_p36_100

private theorem ok_bn_p36_101 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120469, 8000000⟩, lamU := ⟨240938, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_101 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨120469, 8000000⟩, lamU := ⟨240938, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨120469, 8000000⟩, lamU := ⟨240938, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_92_eq pc_bn_p36_93_eq ok_bn_p36_97 ok_bn_p36_100

private def t_bn_p36_102 : SlimCountTreeJ := .split 1 t_bn_p36_96 t_bn_p36_101

private theorem ok_bn_p36_102 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_102 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨120469, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120469, 8000000⟩, lamU := ⟨240938, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_96 ok_bn_p36_101

private def t_bn_p36_103 : SlimCountTreeJ := .split 3 t_bn_p36_91 t_bn_p36_102

private theorem ok_bn_p36_103 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_103 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_91 ok_bn_p36_102

private def t_bn_p36_104 : SlimCountTreeJ := .split 0 t_bn_p36_90 t_bn_p36_103

private theorem ok_bn_p36_104 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_104 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_90 ok_bn_p36_103

private def t_bn_p36_105 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22793807], [0, 0, 0, 21203753], [0, 0, 0, 19613699], [0, 0, 0, 18023645], [0, 0, 0, 16433592]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22720143], [0, 0, 0, 21142595], [0, 0, 0, 19565046], [0, 0, 0, 17987497], [0, 0, 0, 16409949]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p36_105 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_105 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_106 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16250935], [0, 0, 0, 14660881], [0, 0, 0, 13070827], [0, 0, 0, 11480773], [0, 0, 0, 9890720]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 117154538998548067⟩), (false, ⟨false, 115934179217313191⟩), (false, ⟨false, 115857906730986011⟩), (true, ⟨false, 117154538998548067⟩), (true, ⟨false, 115934179217313191⟩), (true, ⟨false, 115857906730986011⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12082329], [0, 0, 0, 10968474], [0, 0, 0, 9854620], [0, 0, 0, 8740765], [0, 0, 0, 7626911]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 132124280569677175⟩), (false, ⟨false, 122686831957557377⟩), (false, ⟨false, 117968107651497478⟩), (false, ⟨false, 117378267113239990⟩), (false, ⟨false, 117230806978675618⟩), (true, ⟨false, 132124280569677175⟩), (true, ⟨false, 122686831957557377⟩), (true, ⟨false, 117968107651497478⟩), (true, ⟨false, 117378267113239990⟩), (true, ⟨false, 117230806978675618⟩)], [(false, ⟨false, 117202186176190589⟩), (true, ⟨false, 117202186176190589⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 12150702], [0, 0, 0, 11033006], [0, 0, 0, 9915311], [0, 0, 0, 8797615], [0, 0, 0, 7679920]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))

private theorem ok_bn_p36_106 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_106 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_107 : SlimCountTreeJ := .split 3 t_bn_p36_105 t_bn_p36_106

private theorem ok_bn_p36_107 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_107 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_105 ok_bn_p36_106

private def t_bn_p36_108 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134402288033991627⟩), (false, ⟨false, 124802124602992225⟩), (false, ⟨false, 120002042887492524⟩), (false, ⟨false, 117602002029742673⟩), (false, ⟨false, 117001991815305210⟩), (false, ⟨false, 116851989261695844⟩), (false, ⟨false, 116814488623293502⟩), (true, ⟨false, 134402288033991627⟩), (true, ⟨false, 124802124602992225⟩), (true, ⟨false, 120002042887492524⟩), (true, ⟨false, 117602002029742673⟩), (true, ⟨false, 117001991815305210⟩), (true, ⟨false, 116851989261695844⟩), (true, ⟨false, 116814488623293502⟩)], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 136680295498306078⟩), (false, ⟨false, 126917417248427072⟩), (false, ⟨false, 122035978123487569⟩), (false, ⟨false, 119595258561017818⟩), (false, ⟨false, 118374898779782942⟩), (false, ⟨false, 117764718889165504⟩), (false, ⟨false, 117459628943856785⟩), (false, ⟨false, 117307083971202426⟩), (false, ⟨false, 117268947728038836⟩), (true, ⟨false, 136680295498306078⟩), (true, ⟨false, 126917417248427072⟩), (true, ⟨false, 122035978123487569⟩), (true, ⟨false, 119595258561017818⟩), (true, ⟨false, 118374898779782942⟩), (true, ⟨false, 117764718889165504⟩), (true, ⟨false, 117459628943856785⟩), (true, ⟨false, 117307083971202426⟩), (true, ⟨false, 117268947728038836⟩)], [], (.coupledZero 10)⟩, [], [8], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134402288033991627⟩), (false, ⟨false, 124802124602992225⟩), (false, ⟨false, 120002042887492524⟩), (false, ⟨false, 118802022458617598⟩), (false, ⟨false, 118202012244180135⟩), (false, ⟨false, 117902007136961404⟩), (false, ⟨false, 117752004583352038⟩), (true, ⟨false, 134402288033991627⟩), (true, ⟨false, 124802124602992225⟩), (true, ⟨false, 120002042887492524⟩), (true, ⟨false, 118802022458617598⟩), (true, ⟨false, 118202012244180135⟩), (true, ⟨false, 117902007136961404⟩), (true, ⟨false, 117752004583352038⟩)], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15983936], [0, 0, 0, 14879203], [0, 0, 0, 13774469], [0, 0, 0, 12669736], [0, 0, 0, 11565002]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 106258743898885739⟩), (false, ⟨false, 97403848573978594⟩), (false, ⟨false, 95190124742751807⟩), (false, ⟨false, 94083262827138414⟩), (false, ⟨false, 93944905087686739⟩), (false, ⟨false, 93910315652823820⟩), (true, ⟨false, 115579596494288192⟩), (true, ⟨false, 111152148831834619⟩), (true, ⟨false, 108938425000607833⟩), (true, ⟨false, 107831563084994440⟩), (true, ⟨false, 107278132127187743⟩), (true, ⟨false, 107001416648284395⟩), (true, ⟨false, 106863058908832721⟩), (true, ⟨false, 106828469473969802⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 23498452], [0, 0, 0, 21947139], [0, 0, 0, 20395826], [0, 0, 0, 18844513], [0, 0, 0, 17293200]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))))

private theorem ok_bn_p36_108 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_108 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_109 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p36_109 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨240938, 8000000⟩, lamU := ⟨361407, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_109 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_110 : SlimCountTreeJ :=
  (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 132124280569677175⟩), (false, ⟨false, 122686831957557377⟩), (false, ⟨false, 117968107651497478⟩), (false, ⟨false, 117820647516933106⟩), (false, ⟨false, 117783782483292013⟩), (true, ⟨false, 132124280569677175⟩), (true, ⟨false, 122686831957557377⟩), (true, ⟨false, 117968107651497478⟩), (true, ⟨false, 117820647516933106⟩), (true, ⟨false, 117783782483292013⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1127930], [0, 0, 0, 2277114], [0, 0, 0, 3426299], [0, 0, 0, 4575483], [0, 0, 0, 5724667]⟩) (.active ⟨[0, 0, 0, 2429002], [0, 0, 0, 1279817], [0, 0, 0, 130633], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 132124280569677175⟩), (true, ⟨false, 122686831957557377⟩), (true, ⟨false, 120327469804527427⟩), (true, ⟨false, 119147788728012452⟩), (true, ⟨false, 118852868458883708⟩), (true, ⟨false, 118705408324319336⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1655228], [0, 0, 0, 2806952], [0, 0, 0, 3958676], [0, 0, 0, 5110400], [0, 0, 0, 6262124]⟩) (.active ⟨[0, 0, 0, 1886965], [0, 0, 0, 735241], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩) (.split 3 (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 119758280139155471⟩), (false, ⟨false, 119107419921007886⟩), (false, ⟨false, 118781989811934094⟩), (false, ⟨false, 118700632284665646⟩), (true, ⟨false, 23430771445151659⟩), (true, ⟨false, 17573078583863744⟩), (true, ⟨false, 14644232153219786⟩), (true, ⟨false, 13179808937897807⟩), (true, ⟨false, 13088282486940183⟩), (true, ⟨false, 13076841680570480⟩)], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 6, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p36_110 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨361407, 8000000⟩, lamU := ⟨481876, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_110 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_111 : SlimCountTreeJ := .split 1 t_bn_p36_109 t_bn_p36_110

private theorem ok_bn_p36_111 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_111 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨240938, 8000000⟩, lamU := ⟨361407, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨361407, 8000000⟩, lamU := ⟨481876, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_109 ok_bn_p36_110

private def t_bn_p36_112 : SlimCountTreeJ := .split 3 t_bn_p36_108 t_bn_p36_111

private theorem ok_bn_p36_112 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_112 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_108 ok_bn_p36_111

private def t_bn_p36_113 : SlimCountTreeJ := .split 0 t_bn_p36_107 t_bn_p36_112

private theorem ok_bn_p36_113 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_113 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_107 ok_bn_p36_112

private def t_bn_p36_114 : SlimCountTreeJ := .split 1 t_bn_p36_104 t_bn_p36_113

private theorem ok_bn_p36_114 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨120469, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_114 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_104 ok_bn_p36_113

private def t_bn_p36_115 : SlimCountTreeJ := .split 3 t_bn_p36_85 t_bn_p36_114

private theorem ok_bn_p36_115 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨120469, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_115 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨120469, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨120469, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_85 ok_bn_p36_114

private def t_bn_p36_116 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 93563077745193368⟩), (false, ⟨false, 77969231454327806⟩), (false, ⟨false, 77725577606033031⟩), (false, ⟨false, 77603750681885644⟩), (true, ⟨false, 109397736803891011⟩), (true, ⟨false, 101600813658458230⟩), (true, ⟨false, 99651582872100034⟩), (true, ⟨false, 98676967478920936⟩), (true, ⟨false, 98433313630626161⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13922745], [0, 0, 0, 13518402], [0, 0, 0, 13114058], [0, 0, 0, 12709715], [0, 0, 0, 12305372]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))))

private theorem ok_bn_p36_116 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_116 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_117 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_117 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_117 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_118 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_118 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 8000000⟩, lamU := ⟨602345, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_118 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_119 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 93734270460332343⟩), (false, ⟨false, 85923081255304647⟩), (false, ⟨false, 82017486652790799⟩), (false, ⟨false, 80064689351533875⟩), (false, ⟨false, 79088290700905413⟩), (false, ⟨false, 78966240869576855⟩), (false, ⟨false, 78905215953912576⟩), (false, ⟨false, 78874703496080436⟩), (true, ⟨false, 109340672565511352⟩), (true, ⟨false, 101529483360483656⟩), (true, ⟨false, 99576686059226732⟩), (true, ⟨false, 99546173601394592⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13849514], [0, 0, 0, 13448482], [0, 0, 0, 13047450], [0, 0, 0, 12646418], [0, 0, 0, 12245386]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18401222], [0, 0, 0, 17853557], [0, 0, 0, 17305891], [0, 0, 0, 16758226], [0, 0, 0, 16210561]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))))

private theorem ok_bn_p36_119 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 8000000⟩, lamU := ⟨722814, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_119 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_120 : SlimCountTreeJ := .split 1 t_bn_p36_118 t_bn_p36_119

private theorem ok_bn_p36_120 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_120 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 8000000⟩, lamU := ⟨602345, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 8000000⟩, lamU := ⟨722814, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_118 ok_bn_p36_119

private def t_bn_p36_121 : SlimCountTreeJ := .split 3 t_bn_p36_117 t_bn_p36_120

private theorem ok_bn_p36_121 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_121 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_117 ok_bn_p36_120

private def t_bn_p36_122 : SlimCountTreeJ := .split 0 t_bn_p36_116 t_bn_p36_121

private theorem ok_bn_p36_122 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_122 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_116 ok_bn_p36_121

private def t_bn_p36_123 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18668033], [0, 0, 0, 17859347], [0, 0, 0, 17050660], [0, 0, 0, 16241974], [0, 0, 0, 15433288]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p36_123 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_123 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_124 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 104981011042732989⟩), (false, ⟨false, 101181318025390260⟩), (false, ⟨false, 99281471516718896⟩), (false, ⟨false, 98806509889551055⟩), (false, ⟨false, 98776824787853064⟩), (true, ⟨false, 91192632416225478⟩), (true, ⟨false, 83593246381540021⟩), (true, ⟨false, 79793553364197293⟩), (true, ⟨false, 77893706855525929⟩), (true, ⟨false, 77418745228358088⟩), (true, ⟨false, 77181264414774167⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21877671], [0, 0, 0, 20754987], [0, 0, 0, 19632303], [0, 0, 0, 18509619], [0, 0, 0, 17386934]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 105005936350746836⟩), (false, ⟨false, 101209358996905838⟩), (false, ⟨false, 100260214658445588⟩), (false, ⟨false, 99785642489215463⟩), (false, ⟨false, 99726320968061697⟩), (false, ⟨false, 99696660207484814⟩), (true, ⟨false, 91117856492183939⟩), (true, ⟨false, 83524701784501944⟩), (true, ⟨false, 79728124430660946⟩), (true, ⟨false, 78778980092200696⟩), (true, ⟨false, 78304407922970571⟩), (true, ⟨false, 78067121838355509⟩), (true, ⟨false, 77948478796047978⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21768110], [0, 0, 0, 20654255], [0, 0, 0, 19540401], [0, 0, 0, 18426546], [0, 0, 0, 17312691]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_124 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_124 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_125 : SlimCountTreeJ := .split 3 t_bn_p36_123 t_bn_p36_124

private theorem ok_bn_p36_125 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_125 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_123 ok_bn_p36_124

private def t_bn_p36_126 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_126 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_126 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_127 : SlimCountTreeJ := .split 2 t_bn_p36_125 t_bn_p36_126

private theorem ok_bn_p36_127 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_127 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_125 ok_bn_p36_126

private def t_bn_p36_128 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 93577781269993123⟩), (false, ⟨false, 80690335937573729⟩), (false, ⟨false, 74246613271364032⟩), (false, ⟨false, 71024751938259183⟩), (false, ⟨false, 69413821271706759⟩), (false, ⟨false, 69011088605068653⟩), (false, ⟨false, 68809722271749600⟩), (false, ⟨false, 68709039105090073⟩), (false, ⟨false, 68658697521760310⟩), (true, ⟨false, 62368790372173162⟩), (true, ⟨false, 59146929039068313⟩), (true, ⟨false, 59096587455738549⟩), (true, ⟨false, 59071416664073667⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 26417885], [0, 0, 0, 25313152], [0, 0, 0, 24208418], [0, 0, 0, 23103685], [0, 0, 0, 21998951]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 93722729913744278⟩), (false, ⟨false, 80831121518572058⟩), (false, ⟨false, 74385317320985948⟩), (false, ⟨false, 71162415222192893⟩), (false, ⟨false, 70356689697494629⟩), (false, ⟨false, 69953826935145497⟩), (false, ⟨false, 69752395553970931⟩), (false, ⟨false, 69702037708677289⟩), (false, ⟨false, 69676858786030468⟩), (true, ⟨false, 62232167853927659⟩), (true, ⟨false, 60620716804531131⟩), (true, ⟨false, 60217854042181999⟩), (true, ⟨false, 60016422661007433⟩), (true, ⟨false, 59915706970420150⟩), (true, ⟨false, 59865349125126508⟩), (true, ⟨false, 59840170202479687⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 26253248], [0, 0, 0, 25157918], [0, 0, 0, 24062587], [0, 0, 0, 22967257], [0, 0, 0, 21871926]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_128 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_128 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_129 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18787556], [0, 0, 0, 18235190], [0, 0, 0, 17682823], [0, 0, 0, 17130456], [0, 0, 0, 16578089]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 105057163249599374⟩), (false, ⟨false, 103162076253857158⟩), (false, ⟨false, 102214532755986050⟩), (false, ⟨false, 101740761007050496⟩), (false, ⟨false, 101503875132582719⟩), (false, ⟨false, 101385432195348831⟩), (true, ⟨false, 90964175795626326⟩), (true, ⟨false, 83383827812657465⟩), (true, ⟨false, 79593653821173035⟩), (true, ⟨false, 79475210883939146⟩), (true, ⟨false, 79415989415322202⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21158076], [0, 0, 0, 20053342], [0, 0, 0, 18948609], [0, 0, 0, 17843875], [0, 0, 0, 16739142]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21051717], [0, 0, 0, 19956386], [0, 0, 0, 18861056], [0, 0, 0, 17765725], [0, 0, 0, 16670394]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p36_129 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_129 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_130 : SlimCountTreeJ := .split 3 t_bn_p36_128 t_bn_p36_129

private theorem ok_bn_p36_130 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_130 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_128 ok_bn_p36_129

private def t_bn_p36_131 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[(false, ⟨false, 87754973811626171⟩), (false, ⟨false, 80442059327323990⟩), (false, ⟨false, 76785602085172899⟩), (false, ⟨false, 74957373464097354⟩), (false, ⟨false, 74043259153559581⟩), (false, ⟨false, 73586201998290695⟩), (false, ⟨false, 73471937709473473⟩), (false, ⟨false, 73414805565064862⟩), (false, ⟨false, 73386239492860557⟩), (true, ⟨false, 106126897244266092⟩), (true, ⟨false, 98813982759963911⟩), (true, ⟨false, 97899868449426138⟩), (true, ⟨false, 97442811294157251⟩), (true, ⟨false, 97414245221952945⟩)], [(true, ⟨false, 97394947780109851⟩)], .fast⟩, [], [6], 4, true⟩))) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20784735], [0, 0, 0, 20237069], [0, 0, 0, 19689404], [0, 0, 0, 19141739], [0, 0, 0, 18594074]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18594074], [0, 0, 0, 18046408], [0, 0, 0, 17498743], [0, 0, 0, 16951078], [0, 0, 0, 16403412]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward))) .leafJointInward))

private theorem ok_bn_p36_131 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_131 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_132 : SlimCountTreeJ := .split 2 t_bn_p36_130 t_bn_p36_131

private theorem ok_bn_p36_132 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_132 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_130 ok_bn_p36_131

private def t_bn_p36_133 : SlimCountTreeJ := .split 0 t_bn_p36_127 t_bn_p36_132

private theorem ok_bn_p36_133 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_133 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_127 ok_bn_p36_132

private def t_bn_p36_134 : SlimCountTreeJ := .split 1 t_bn_p36_122 t_bn_p36_133

private theorem ok_bn_p36_134 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_134 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_122 ok_bn_p36_133

private def t_bn_p36_135 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22976308], [0, 0, 0, 21386254], [0, 0, 0, 19796201], [0, 0, 0, 18206147], [0, 0, 0, 16616093]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16169714], [0, 0, 0, 15055860], [0, 0, 0, 13942005], [0, 0, 0, 12828151], [0, 0, 0, 11714296]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16297384], [0, 0, 0, 15183529], [0, 0, 0, 14069675], [0, 0, 0, 12955820], [0, 0, 0, 11841965]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p36_135 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_135 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_136 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 127568265641048271⟩), (false, ⟨false, 118456246666687680⟩), (false, ⟨false, 117317244294892606⟩), (false, ⟨false, 117032493701943837⟩), (false, ⟨false, 116890118405469453⟩), (false, ⟨false, 116818930757232261⟩), (false, ⟨false, 116783336933113665⟩), (true, ⟨false, 127568265641048271⟩), (true, ⟨false, 118456246666687680⟩), (true, ⟨false, 117317244294892606⟩), (true, ⟨false, 117032493701943837⟩), (true, ⟨false, 116890118405469453⟩), (true, ⟨false, 116818930757232261⟩), (true, ⟨false, 116783336933113665⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12184040], [0, 0, 0, 11061356], [0, 0, 0, 9938672], [0, 0, 0, 8815988], [0, 0, 0, 7693304]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p36_136 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_136 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_137 : SlimCountTreeJ := .split 3 t_bn_p36_135 t_bn_p36_136

private theorem ok_bn_p36_137 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_137 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_135 ok_bn_p36_136

private def t_bn_p36_138 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16110600], [0, 0, 0, 15005867], [0, 0, 0, 13901133], [0, 0, 0, 12796400], [0, 0, 0, 11691666]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16045569], [0, 0, 0, 14950239], [0, 0, 0, 13854908], [0, 0, 0, 12759577], [0, 0, 0, 11664247]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16237159], [0, 0, 0, 15132425], [0, 0, 0, 14027692], [0, 0, 0, 12922958], [0, 0, 0, 11818225]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11740541], [0, 0, 0, 10945303], [0, 0, 0, 10150066], [0, 0, 0, 9354829], [0, 0, 0, 8559591]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p36_138 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_138 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_139 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p36_139 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_139 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_140 : SlimCountTreeJ := .split 3 t_bn_p36_138 t_bn_p36_139

private theorem ok_bn_p36_140 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_140 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_138 ok_bn_p36_139

private def t_bn_p36_141 : SlimCountTreeJ := .split 0 t_bn_p36_137 t_bn_p36_140

private theorem ok_bn_p36_141 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_141 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_137 ok_bn_p36_140

private def t_bn_p36_142 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16857312], [0, 0, 0, 15739616], [0, 0, 0, 14621921], [0, 0, 0, 13504225], [0, 0, 0, 12386530]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12270361], [0, 0, 0, 11152665], [0, 0, 0, 10034970], [0, 0, 0, 8917274], [0, 0, 0, 7799578]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101681739620167664⟩), (false, ⟨false, 99901118285345174⟩), (false, ⟨false, 99455962951639551⟩), (false, ⟨false, 99400318534926348⟩), (false, ⟨false, 99372496326569746⟩), (true, ⟨false, 85469824071479497⟩), (true, ⟨false, 78347338732189539⟩), (true, ⟨false, 74786096062544560⟩), (true, ⟨false, 74563518395691748⟩), (true, ⟨false, 74452229562265342⟩), (true, ⟨false, 74424407353908740⟩)], [(false, ⟨false, 99352193450403271⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 87754973811626171⟩), (false, ⟨false, 80442059327323990⟩), (false, ⟨false, 76785602085172899⟩), (false, ⟨false, 74957373464097354⟩), (false, ⟨false, 74043259153559581⟩), (false, ⟨false, 73928994864742359⟩), (false, ⟨false, 73871862720333748⟩), (false, ⟨false, 73843296648129443⟩), (true, ⟨false, 106126897244266092⟩), (true, ⟨false, 98813982759963911⟩), (true, ⟨false, 97899868449426138⟩)], [(true, ⟨false, 97880452447224774⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 12287007], [0, 0, 0, 11489064], [0, 0, 0, 10691122], [0, 0, 0, 9893180], [0, 0, 0, 9095238]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11955505], [0, 0, 0, 10856449], [0, 0, 0, 9757393], [0, 0, 0, 8658337], [0, 0, 0, 7559281]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [85240, 0, 0, 0], [1234687, 0, 0, 0], [2384135, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward))))

private theorem ok_bn_p36_142 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_142 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_143 : SlimCountTreeJ := .split 1 t_bn_p36_141 t_bn_p36_142

private theorem ok_bn_p36_143 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_143 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 4000000⟩, lamU := ⟨361407, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 4000000⟩, lamU := ⟨481876, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_141 ok_bn_p36_142

private def t_bn_p36_144 : SlimCountTreeJ := .split 3 t_bn_p36_134 t_bn_p36_143

private theorem ok_bn_p36_144 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_144 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_134 ok_bn_p36_143

private def t_bn_p36_145 : SlimCountTreeJ := .split 1 t_bn_p36_115 t_bn_p36_144

private theorem ok_bn_p36_145 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_145 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨120469, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_115 ok_bn_p36_144

private def t_bn_p36_146 : SlimCountTreeJ := .split 3 t_bn_p36_84 t_bn_p36_145

private theorem ok_bn_p36_146 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_146 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_84 ok_bn_p36_145

private def t_bn_p36_147 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward))

private theorem ok_bn_p36_147 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_147 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_148 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 .leafJointInward .leafJointInward))) .leafJointInward)

private theorem ok_bn_p36_148 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_148 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_149 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 73514820109544404⟩), (false, ⟨false, 64557479096745949⟩), (false, ⟨false, 62318143843546335⟩), (false, ⟨false, 62038226936896383⟩), (false, ⟨false, 61898268483571407⟩), (false, ⟨false, 61828289256908919⟩), (true, ⟨false, 35829364051193818⟩), (true, ⟨false, 17914682025596909⟩), (true, ⟨false, 17354848212297005⟩)], [(false, ⟨false, 61816500764136185⟩)], .fast⟩, [], [4, 6], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p36_149 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_149 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_150 : SlimCountTreeJ := .split 0 t_bn_p36_148 t_bn_p36_149

private theorem ok_bn_p36_150 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_150 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_148 ok_bn_p36_149

private def t_bn_p36_151 : SlimCountTreeJ := .split 1 t_bn_p36_147 t_bn_p36_150

private theorem ok_bn_p36_151 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_151 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_147 ok_bn_p36_150

private def t_bn_p36_152 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 30635476], [0, 0, 0, 29512792], [0, 0, 0, 28390108], [0, 0, 0, 27267424], [0, 0, 0, 26144740]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 30471815], [0, 0, 0, 29357961], [0, 0, 0, 28244106], [0, 0, 0, 27130251], [0, 0, 0, 26016397]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 75199493054226275⟩), (false, ⟨false, 73807041819388569⟩), (false, ⟨false, 73110816201969716⟩), (false, ⟨false, 72762703393260289⟩), (false, ⟨false, 72588646988905576⟩), (false, ⟨false, 72566889938361236⟩), (true, ⟨false, 44558439514806585⟩), (true, ⟨false, 33418829636104938⟩), (true, ⟨false, 32722604018686085⟩), (true, ⟨false, 32374491209976658⟩), (true, ⟨false, 32330977108887979⟩), (true, ⟨false, 32309220058343640⟩)], [(false, ⟨false, 72556654138459150⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 75309915632828837⟩), (false, ⟨false, 73920915103572461⟩), (false, ⟨false, 73573664971258367⟩), (false, ⟨false, 73400039905101320⟩), (false, ⟨false, 73378336771831689⟩), (true, ⟨false, 44448016936204022⟩), (true, ⟨false, 33336012702153016⟩), (true, ⟨false, 32988762569838922⟩), (true, ⟨false, 32901950036760398⟩), (true, ⟨false, 32858543770221136⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p36_152 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_152 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_153 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 21997399], [0, 0, 0, 21195335], [0, 0, 0, 20393271], [0, 0, 0, 19591207], [0, 0, 0, 18789142]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65578702612424842⟩), (false, ⟨false, 62636157245324230⟩), (false, ⟨false, 61900520903549077⟩), (false, ⟨false, 61716611818105288⟩), (true, ⟨false, 59386104160755337⟩), (true, ⟨false, 53501013426554114⟩), (true, ⟨false, 52029740743003808⟩), (true, ⟨false, 51661922572116231⟩), (true, ⟨false, 51478013486672443⟩), (true, ⟨false, 51432036215311496⟩)], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 21864585], [0, 0, 0, 21069347], [0, 0, 0, 20274110], [0, 0, 0, 19478873], [0, 0, 0, 18683635]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65733803908392033⟩), (false, ⟨false, 62790088566732834⟩), (true, ⟨false, 59231002864788145⟩), (true, ⟨false, 53343572181469747⟩), (true, ⟨false, 52607643346054947⟩), (true, ⟨false, 52239678928347547⟩), (true, ⟨false, 52193683376134122⟩), (true, ⟨false, 52170685600027409⟩)], [], .fast⟩, [], [4], 4, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 75422339811999831⟩), (false, ⟨false, 74729596175171189⟩), (false, ⟨false, 74383224356756868⟩), (false, ⟨false, 74210038447549708⟩), (false, ⟨false, 74166741970247918⟩), (true, ⟨false, 44335592757033028⟩), (true, ⟨false, 38793643662403899⟩), (true, ⟨false, 36022669115089335⟩), (true, ⟨false, 34637181841432053⟩), (true, ⟨false, 33944438204603412⟩), (true, ⟨false, 33598066386189091⟩), (true, ⟨false, 33424880476981931⟩), (true, ⟨false, 33381583999680141⟩)], [(false, ⟨false, 74156224393364304⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 75536805443783673⟩), (false, ⟨false, 75191327888117663⟩), (false, ⟨false, 75018589110284658⟩), (false, ⟨false, 74932219721368156⟩), (false, ⟨false, 74889035026909905⟩), (true, ⟨false, 44221127125249186⟩), (true, ⟨false, 38693486234593037⟩), (true, ⟨false, 35929665789264963⟩), (true, ⟨false, 34547755566600926⟩), (true, ⟨false, 33856800455268907⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p36_153 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_153 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_154 : SlimCountTreeJ := .split 0 t_bn_p36_152 t_bn_p36_153

private theorem ok_bn_p36_154 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_154 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_152 ok_bn_p36_153

private def t_bn_p36_155 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 74228918776452032⟩), (false, ⟨false, 69188651327897843⟩), (false, ⟨false, 67928584465759295⟩), (false, ⟨false, 67298551034690021⟩), (false, ⟨false, 66983534319155384⟩), (false, ⟨false, 66826025961388066⟩), (false, ⟨false, 66747271782504407⟩), (false, ⟨false, 66707894693062577⟩), (false, ⟨false, 66688206148341662⟩), (true, ⟨false, 40322139588433509⟩), (true, ⟨false, 30241604691325131⟩), (true, ⟨false, 25201337242770942⟩), (true, ⟨false, 24571303811701668⟩), (true, ⟨false, 24413795453934349⟩), (true, ⟨false, 24335041275050690⟩), (true, ⟨false, 24295664185608860⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 26400348], [0, 0, 0, 25585251], [0, 0, 0, 24770155], [0, 0, 0, 23955058], [0, 0, 0, 23139961]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p36_155 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_155 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_156 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 74228918776452032⟩), (false, ⟨false, 69188651327897843⟩), (false, ⟨false, 67928584465759295⟩), (false, ⟨false, 67298551034690021⟩), (false, ⟨false, 66983534319155384⟩), (false, ⟨false, 66826025961388066⟩), (false, ⟨false, 66747271782504407⟩), (false, ⟨false, 66707894693062577⟩), (false, ⟨false, 66688206148341662⟩), (true, ⟨false, 40322139588433509⟩), (true, ⟨false, 30241604691325131⟩), (true, ⟨false, 25201337242770942⟩), (true, ⟨false, 24571303811701668⟩), (true, ⟨false, 24413795453934349⟩), (true, ⟨false, 24335041275050690⟩), (true, ⟨false, 24295664185608860⟩)], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 74350980255685522⟩), (false, ⟨false, 69325970492035519⟩), (false, ⟨false, 68069718051123018⟩), (false, ⟨false, 67755654940894893⟩), (false, ⟨false, 67598623385780830⟩), (false, ⟨false, 67520107608223799⟩), (true, ⟨false, 40200078109200019⟩), (true, ⟨false, 30150058581900014⟩), (true, ⟨false, 25125048818250011⟩), (true, ⟨false, 24810985708021885⟩)], [(false, ⟨false, 67511960829546616⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p36_156 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_156 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_157 : SlimCountTreeJ := .split 3 t_bn_p36_155 t_bn_p36_156

private theorem ok_bn_p36_157 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_157 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_155 ok_bn_p36_156

private def t_bn_p36_158 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_158 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_158 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_159 : SlimCountTreeJ := .split 2 t_bn_p36_157 t_bn_p36_158

private theorem ok_bn_p36_159 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_159 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_157 ok_bn_p36_158

private def t_bn_p36_160 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73514820109544404⟩), (false, ⟨false, 64557479096745949⟩), (false, ⟨false, 62318143843546335⟩), (false, ⟨false, 62038226936896383⟩), (false, ⟨false, 61898268483571407⟩), (false, ⟨false, 61828289256908919⟩), (true, ⟨false, 35829364051193818⟩), (true, ⟨false, 17914682025596909⟩), (true, ⟨false, 17354848212297005⟩)], [(false, ⟨false, 61816500764136185⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 24591126], [0, 0, 0, 24190094], [0, 0, 0, 23789062], [0, 0, 0, 23388030], [0, 0, 0, 22986998]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73653265677796508⟩), (false, ⟨false, 64730536057061079⟩), (false, ⟨false, 63615194854469150⟩), (false, ⟨false, 63057524253173185⟩), (false, ⟨false, 62778688952525203⟩), (false, ⟨false, 62639271302201212⟩), (false, ⟨false, 62569562477039216⟩), (false, ⟨false, 62552135270748717⟩), (true, ⟨false, 35690918482941715⟩), (true, ⟨false, 17845459241470857⟩), (true, ⟨false, 17775750416308861⟩), (true, ⟨false, 17758323210018362⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 24429391], [0, 0, 0, 24031772], [0, 0, 0, 23634154], [0, 0, 0, 23236535], [0, 0, 0, 22838916]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_160 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_160 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_161 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 74475248069859149⟩), (false, ⟨false, 69465771782980849⟩), (false, ⟨false, 68839587247121061⟩), (false, ⟨false, 68526494979191167⟩), (false, ⟨false, 68369948845226220⟩), (false, ⟨false, 68291675778243747⟩), (true, ⟨false, 40075810295026393⟩), (true, ⟨false, 30056857721269794⟩), (true, ⟨false, 27552119577830644⟩), (true, ⟨false, 26299750506111069⟩), (true, ⟨false, 25673565970251282⟩), (true, ⟨false, 25360473702321388⟩), (true, ⟨false, 25282200635338914⟩)], [(false, ⟨false, 68283401306074945⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 74601766070333500⟩), (false, ⟨false, 69608104533514494⟩), (false, ⟨false, 69296000687463306⟩), (false, ⟨false, 69139948764437712⟩), (false, ⟨false, 69061922802924915⟩), (false, ⟨false, 69022909822168516⟩), (true, ⟨false, 39949292294552041⟩), (true, ⟨false, 29961969220914030⟩), (true, ⟨false, 27465138452504527⟩), (true, ⟨false, 26216723068299776⟩), (true, ⟨false, 25904619222248588⟩), (true, ⟨false, 25748567299222994⟩), (true, ⟨false, 25729060808844794⟩)], [(false, ⟨false, 69014518602430628⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 73514820109544404⟩), (false, ⟨false, 64557479096745949⟩), (false, ⟨false, 62318143843546335⟩), (false, ⟨false, 62038226936896383⟩), (false, ⟨false, 61898268483571407⟩), (false, ⟨false, 61828289256908919⟩), (true, ⟨false, 35829364051193818⟩), (true, ⟨false, 17914682025596909⟩), (true, ⟨false, 17354848212297005⟩)], [(false, ⟨false, 61816500764136185⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 73653265677796508⟩), (false, ⟨false, 64730536057061079⟩), (false, ⟨false, 63615194854469150⟩), (false, ⟨false, 63057524253173185⟩), (false, ⟨false, 62778688952525203⟩), (false, ⟨false, 62639271302201212⟩), (false, ⟨false, 62569562477039216⟩), (false, ⟨false, 62552135270748717⟩), (true, ⟨false, 35690918482941715⟩), (true, ⟨false, 17845459241470857⟩), (true, ⟨false, 17775750416308861⟩), (true, ⟨false, 17758323210018362⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_161 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_161 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_162 : SlimCountTreeJ := .split 3 t_bn_p36_160 t_bn_p36_161

private theorem ok_bn_p36_162 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_162 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_160 ok_bn_p36_161

private def t_bn_p36_163 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_163 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_163 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_164 : SlimCountTreeJ := .split 2 t_bn_p36_162 t_bn_p36_163

private theorem ok_bn_p36_164 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_164 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_162 ok_bn_p36_163

private def t_bn_p36_165 : SlimCountTreeJ := .split 0 t_bn_p36_159 t_bn_p36_164

private theorem ok_bn_p36_165 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_165 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_159 ok_bn_p36_164

private def t_bn_p36_166 : SlimCountTreeJ := .split 1 t_bn_p36_154 t_bn_p36_165

private theorem ok_bn_p36_166 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_166 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_154 ok_bn_p36_165

private def t_bn_p36_167 : SlimCountTreeJ := .split 3 t_bn_p36_151 t_bn_p36_166

private theorem ok_bn_p36_167 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_167 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_151 ok_bn_p36_166

private def t_bn_p36_168 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p36_168 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_168 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_169 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 72490979246530937⟩), (false, ⟨false, 64579396569015945⟩), (false, ⟨false, 60623605230258449⟩), (false, ⟨false, 58645709560879701⟩), (false, ⟨false, 57656761726190327⟩), (false, ⟨false, 57162287808845640⟩), (false, ⟨false, 56915050850173296⟩), (false, ⟨false, 56791432370837124⟩), (false, ⟨false, 56729623131169038⟩), (false, ⟨false, 56698718511334995⟩), (true, ⟨false, 31646330710059967⟩), (true, ⟨false, 15823165355029983⟩), (true, ⟨false, 11867374016272487⟩), (true, ⟨false, 11372900098927800⟩), (true, ⟨false, 11125663140255456⟩), (true, ⟨false, 11063853900587370⟩), (true, ⟨false, 11032949280753327⟩), (true, ⟨false, 11017496970836305⟩)], [(false, ⟨false, 56574858589656369⟩), (false, ⟨false, 56512928628817056⟩), (false, ⟨false, 56481963648397400⟩), (false, ⟨false, 56466481158187572⟩), (false, ⟨false, 56458739913082658⟩), (false, ⟨false, 56454869290530201⟩), (false, ⟨false, 56424380578119929⟩), (false, ⟨false, 56409136221914793⟩), (false, ⟨false, 56401514043812225⟩), (false, ⟨false, 56397702954760941⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 72490979246530937⟩), (false, ⟨false, 64579396569015945⟩), (false, ⟨false, 60623605230258449⟩), (false, ⟨false, 58645709560879701⟩), (false, ⟨false, 57656761726190327⟩), (false, ⟨false, 57162287808845640⟩), (false, ⟨false, 56915050850173296⟩), (false, ⟨false, 56791432370837124⟩), (false, ⟨false, 56729623131169038⟩), (false, ⟨false, 56698718511334995⟩), (true, ⟨false, 31646330710059967⟩), (true, ⟨false, 15823165355029983⟩), (true, ⟨false, 11867374016272487⟩), (true, ⟨false, 11372900098927800⟩), (true, ⟨false, 11125663140255456⟩), (true, ⟨false, 11063853900587370⟩), (true, ⟨false, 11032949280753327⟩), (true, ⟨false, 11017496970836305⟩)], [(false, ⟨false, 56574858589656369⟩), (false, ⟨false, 56512928628817056⟩), (false, ⟨false, 56481963648397400⟩), (false, ⟨false, 56466481158187572⟩), (false, ⟨false, 56458739913082658⟩), (false, ⟨false, 56454869290530201⟩), (false, ⟨false, 56424380578119929⟩), (false, ⟨false, 56409136221914793⟩), (false, ⟨false, 56401514043812225⟩), (false, ⟨false, 56397702954760941⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p36_169 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_169 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_170 : SlimCountTreeJ := .split 3 t_bn_p36_168 t_bn_p36_169

private theorem ok_bn_p36_170 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_170 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_168 ok_bn_p36_169

private def t_bn_p36_171 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_171 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_171 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_172 : SlimCountTreeJ := .split 2 t_bn_p36_170 t_bn_p36_171

private theorem ok_bn_p36_172 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_172 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_170 ok_bn_p36_171

private def t_bn_p36_173 : SlimCountTreeJ := .split 1 t_bn_p36_167 t_bn_p36_172

private theorem ok_bn_p36_173 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_173 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_167 ok_bn_p36_172

private def t_bn_p36_174 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_174 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_174 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_175 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_175 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_175 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_176 : SlimCountTreeJ := .split 3 t_bn_p36_174 t_bn_p36_175

private theorem ok_bn_p36_176 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_176 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_174 ok_bn_p36_175

private def t_bn_p36_177 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_177 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_177 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_178 : SlimCountTreeJ := .split 2 t_bn_p36_176 t_bn_p36_177

private theorem ok_bn_p36_178 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_178 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_176 ok_bn_p36_177

private def t_bn_p36_179 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65578702612424842⟩), (false, ⟨false, 62636157245324230⟩), (false, ⟨false, 61900520903549077⟩), (false, ⟨false, 61716611818105288⟩), (true, ⟨false, 59386104160755337⟩), (true, ⟨false, 53501013426554114⟩), (true, ⟨false, 52029740743003808⟩), (true, ⟨false, 51661922572116231⟩), (true, ⟨false, 51478013486672443⟩), (true, ⟨false, 51432036215311496⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 19298779], [0, 0, 0, 18496714], [0, 0, 0, 17694650], [0, 0, 0, 16892586], [0, 0, 0, 16090522]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65733803908392033⟩), (false, ⟨false, 62790088566732834⟩), (true, ⟨false, 59231002864788145⟩), (true, ⟨false, 53343572181469747⟩), (true, ⟨false, 52607643346054947⟩), (true, ⟨false, 52239678928347547⟩), (true, ⟨false, 52193683376134122⟩), (true, ⟨false, 52170685600027409⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 19178524], [0, 0, 0, 18383287], [0, 0, 0, 17588050], [0, 0, 0, 16792812], [0, 0, 0, 15997575]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_179 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_179 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_180 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21318738], [0, 0, 0, 20214004], [0, 0, 0, 19109270], [0, 0, 0, 18004537], [0, 0, 0, 16899803]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21211198], [0, 0, 0, 20115868], [0, 0, 0, 19020537], [0, 0, 0, 17925207], [0, 0, 0, 16829876]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 5, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_180 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_180 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_181 : SlimCountTreeJ := .split 3 t_bn_p36_179 t_bn_p36_180

private theorem ok_bn_p36_181 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_181 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_179 ok_bn_p36_180

private def t_bn_p36_182 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_182 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_182 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_183 : SlimCountTreeJ := .split 2 t_bn_p36_181 t_bn_p36_182

private theorem ok_bn_p36_183 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_183 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_181 ok_bn_p36_182

private def t_bn_p36_184 : SlimCountTreeJ := .split 0 t_bn_p36_178 t_bn_p36_183

private theorem ok_bn_p36_184 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_184 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_178 ok_bn_p36_183

private def t_bn_p36_185 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 19242174], [0, 0, 0, 18427077], [0, 0, 0, 17611980], [0, 0, 0, 16796883], [0, 0, 0, 15981787]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 19147375], [0, 0, 0, 18338688], [0, 0, 0, 17530002], [0, 0, 0, 16721316], [0, 0, 0, 15912630]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)))

private theorem ok_bn_p36_185 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_185 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_186 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_186 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_186 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_187 : SlimCountTreeJ := .split 2 t_bn_p36_185 t_bn_p36_186

private theorem ok_bn_p36_187 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_187 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_185 ok_bn_p36_186

private def t_bn_p36_188 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 19046281], [0, 0, 0, 18244217], [0, 0, 0, 17442153], [0, 0, 0, 16640088], [0, 0, 0, 15838024]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18939030], [0, 0, 0, 18143793], [0, 0, 0, 17348556], [0, 0, 0, 16553318], [0, 0, 0, 15758081]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 73514820109544404⟩), (false, ⟨false, 64557479096745949⟩), (false, ⟨false, 62318143843546335⟩), (false, ⟨false, 62038226936896383⟩), (false, ⟨false, 61898268483571407⟩), (false, ⟨false, 61828289256908919⟩), (true, ⟨false, 35829364051193818⟩), (true, ⟨false, 17914682025596909⟩), (true, ⟨false, 17354848212297005⟩)], [(false, ⟨false, 61816500764136185⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 73653265677796508⟩), (false, ⟨false, 64730536057061079⟩), (false, ⟨false, 63615194854469150⟩), (false, ⟨false, 63057524253173185⟩), (false, ⟨false, 62778688952525203⟩), (false, ⟨false, 62639271302201212⟩), (false, ⟨false, 62569562477039216⟩), (false, ⟨false, 62552135270748717⟩), (true, ⟨false, 35690918482941715⟩), (true, ⟨false, 17845459241470857⟩), (true, ⟨false, 17775750416308861⟩), (true, ⟨false, 17758323210018362⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_188 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_188 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_189 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15966035], [0, 0, 0, 15163971], [0, 0, 0, 14361907], [0, 0, 0, 13559842], [0, 0, 0, 12757778]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15885221], [0, 0, 0, 15089983], [0, 0, 0, 14294746], [0, 0, 0, 13499509], [0, 0, 0, 12704271]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_189 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_189 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_190 : SlimCountTreeJ := .split 3 t_bn_p36_188 t_bn_p36_189

private theorem ok_bn_p36_190 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_190 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_188 ok_bn_p36_189

private def t_bn_p36_191 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_191 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_191 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_192 : SlimCountTreeJ := .split 2 t_bn_p36_190 t_bn_p36_191

private theorem ok_bn_p36_192 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_192 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_190 ok_bn_p36_191

private def t_bn_p36_193 : SlimCountTreeJ := .split 0 t_bn_p36_187 t_bn_p36_192

private theorem ok_bn_p36_193 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_193 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_187 ok_bn_p36_192

private def t_bn_p36_194 : SlimCountTreeJ := .split 1 t_bn_p36_184 t_bn_p36_193

private theorem ok_bn_p36_194 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_194 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_184 ok_bn_p36_193

private def t_bn_p36_195 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 98269855914256664⟩), (false, ⟨false, 96601421485573944⟩), (false, ⟨false, 95767204271232584⟩), (false, ⟨false, 95350095664061904⟩), (false, ⟨false, 95141541360476564⟩), (false, ⟨false, 95089402784580229⟩), (false, ⟨false, 95063333496632061⟩), (true, ⟨false, 80084852576770544⟩), (true, ⟨false, 73411114862039665⟩), (true, ⟨false, 70074246004674225⟩), (true, ⟨false, 68405811575991505⟩), (true, ⟨false, 67571594361650145⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 12798011], [0, 0, 0, 11986536], [0, 0, 0, 11175061], [0, 0, 0, 10363586], [0, 0, 0, 9552111]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12548561], [0, 0, 0, 11430865], [0, 0, 0, 10313170], [0, 0, 0, 9195474], [0, 0, 0, 8077779]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9227930], [0, 0, 0, 8416455], [0, 0, 0, 7604980], [0, 0, 0, 6793505], [0, 0, 0, 5982030]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_195 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_195 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_196 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 98348099264588900⟩), (false, ⟨false, 96684555045301945⟩), (false, ⟨false, 95852782935658467⟩), (false, ⟨false, 95436896880836728⟩), (false, ⟨false, 95332925367131293⟩), (false, ⟨false, 95280939610278576⟩), (false, ⟨false, 95254946731852217⟩), (true, ⟨false, 79850122525773835⟩), (true, ⟨false, 73195945648626015⟩), (true, ⟨false, 69868857210052105⟩), (true, ⟨false, 68205312990765150⟩), (true, ⟨false, 67789426935943411⟩), (true, ⟨false, 67581483908532542⟩), (true, ⟨false, 67529498151679824⟩), (true, ⟨false, 67503505273253465⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 12703375], [0, 0, 0, 11901311], [0, 0, 0, 11099247], [0, 0, 0, 10297183], [0, 0, 0, 9495119]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 1194958], [0, 0, 0, 2344406], [0, 0, 0, 3493854], [0, 0, 0, 4643301], [0, 0, 0, 5792749]⟩) (.active ⟨[0, 0, 0, 2230189], [0, 0, 0, 1080741], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9177788], [0, 0, 0, 8375724], [0, 0, 0, 7573660], [0, 0, 0, 6771596], [0, 0, 0, 5969532]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 919602], [0, 0, 0, 1755782], [0, 0, 0, 2591962], [0, 0, 0, 3428142], [0, 0, 0, 4264323]⟩) (.active ⟨[0, 0, 0, 2482909], [0, 0, 0, 1646729], [0, 0, 0, 810548], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩))))) .leafJointInward)

private theorem ok_bn_p36_196 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_196 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_197 : SlimCountTreeJ := .split 0 t_bn_p36_195 t_bn_p36_196

private theorem ok_bn_p36_197 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_197 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_195 ok_bn_p36_196

private def t_bn_p36_198 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13031249], [0, 0, 0, 11908565], [0, 0, 0, 10785881], [0, 0, 0, 9663197], [0, 0, 0, 8540513]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [312766, 0, 0, 0], [1455663, 0, 0, 0], [2598560, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13006630], [0, 0, 0, 11892776], [0, 0, 0, 10778921], [0, 0, 0, 9665067], [0, 0, 0, 8551212]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [312457, 0, 0, 0], [1458699, 0, 0, 0], [2604941, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)))

private theorem ok_bn_p36_198 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_198 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_199 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_199 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_199 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_200 : SlimCountTreeJ := .split 2 t_bn_p36_198 t_bn_p36_199

private theorem ok_bn_p36_200 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_200 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_198 ok_bn_p36_199

private def t_bn_p36_201 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17572092], [0, 0, 0, 16467359], [0, 0, 0, 15362625], [0, 0, 0, 14257892], [0, 0, 0, 13153158]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12704271], [0, 0, 0, 11909034], [0, 0, 0, 11113797], [0, 0, 0, 10318559], [0, 0, 0, 9523322]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_201 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_201 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_202 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12976841], [0, 0, 0, 11872108], [0, 0, 0, 10767374], [0, 0, 0, 9662641], [0, 0, 0, 8557907]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [309941, 0, 0, 0], [1459126, 0, 0, 0], [2608310, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12941953], [0, 0, 0, 11846623], [0, 0, 0, 10751292], [0, 0, 0, 9655962], [0, 0, 0, 8560631]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9549522], [0, 0, 0, 8747458], [0, 0, 0, 7945393], [0, 0, 0, 7143329], [0, 0, 0, 6341265]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [235357, 0, 0, 0], [1069693, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9523322], [0, 0, 0, 8728084], [0, 0, 0, 7932847], [0, 0, 0, 7137610], [0, 0, 0, 6342372]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [237532, 0, 0, 0], [1073712, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_202 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_202 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_203 : SlimCountTreeJ := .split 3 t_bn_p36_201 t_bn_p36_202

private theorem ok_bn_p36_203 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_203 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_201 ok_bn_p36_202

private def t_bn_p36_204 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_204 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_204 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_205 : SlimCountTreeJ := .split 2 t_bn_p36_203 t_bn_p36_204

private theorem ok_bn_p36_205 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_205 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_203 ok_bn_p36_204

private def t_bn_p36_206 : SlimCountTreeJ := .split 0 t_bn_p36_200 t_bn_p36_205

private theorem ok_bn_p36_206 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_206 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_200 ok_bn_p36_205

private def t_bn_p36_207 : SlimCountTreeJ := .split 1 t_bn_p36_197 t_bn_p36_206

private theorem ok_bn_p36_207 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_207 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_197 ok_bn_p36_206

private def t_bn_p36_208 : SlimCountTreeJ := .split 3 t_bn_p36_194 t_bn_p36_207

private theorem ok_bn_p36_208 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_208 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_194 ok_bn_p36_207

private def t_bn_p36_209 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 72490979246530937⟩), (false, ⟨false, 64579396569015945⟩), (false, ⟨false, 60623605230258449⟩), (false, ⟨false, 58645709560879701⟩), (false, ⟨false, 57656761726190327⟩), (false, ⟨false, 57162287808845640⟩), (false, ⟨false, 56915050850173296⟩), (false, ⟨false, 56791432370837124⟩), (false, ⟨false, 56729623131169038⟩), (false, ⟨false, 56698718511334995⟩), (true, ⟨false, 31646330710059967⟩), (true, ⟨false, 15823165355029983⟩), (true, ⟨false, 11867374016272487⟩), (true, ⟨false, 11372900098927800⟩), (true, ⟨false, 11125663140255456⟩), (true, ⟨false, 11063853900587370⟩), (true, ⟨false, 11032949280753327⟩), (true, ⟨false, 11017496970836305⟩)], [(false, ⟨false, 56574858589656369⟩), (false, ⟨false, 56512928628817056⟩), (false, ⟨false, 56481963648397400⟩), (false, ⟨false, 56466481158187572⟩), (false, ⟨false, 56458739913082658⟩), (false, ⟨false, 56454869290530201⟩), (false, ⟨false, 56424380578119929⟩), (false, ⟨false, 56409136221914793⟩), (false, ⟨false, 56401514043812225⟩), (false, ⟨false, 56397702954760941⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 72490979246530937⟩), (false, ⟨false, 64579396569015945⟩), (false, ⟨false, 60623605230258449⟩), (false, ⟨false, 58645709560879701⟩), (false, ⟨false, 57656761726190327⟩), (false, ⟨false, 57162287808845640⟩), (false, ⟨false, 56915050850173296⟩), (false, ⟨false, 56791432370837124⟩), (false, ⟨false, 56729623131169038⟩), (false, ⟨false, 56698718511334995⟩), (true, ⟨false, 31646330710059967⟩), (true, ⟨false, 15823165355029983⟩), (true, ⟨false, 11867374016272487⟩), (true, ⟨false, 11372900098927800⟩), (true, ⟨false, 11125663140255456⟩), (true, ⟨false, 11063853900587370⟩), (true, ⟨false, 11032949280753327⟩), (true, ⟨false, 11017496970836305⟩)], [(false, ⟨false, 56574858589656369⟩), (false, ⟨false, 56512928628817056⟩), (false, ⟨false, 56481963648397400⟩), (false, ⟨false, 56466481158187572⟩), (false, ⟨false, 56458739913082658⟩), (false, ⟨false, 56454869290530201⟩), (false, ⟨false, 56424380578119929⟩), (false, ⟨false, 56409136221914793⟩), (false, ⟨false, 56401514043812225⟩), (false, ⟨false, 56397702954760941⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p36_209 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_209 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_210 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 72490979246530937⟩), (false, ⟨false, 64579396569015945⟩), (false, ⟨false, 60623605230258449⟩), (false, ⟨false, 58645709560879701⟩), (false, ⟨false, 57656761726190327⟩), (false, ⟨false, 57162287808845640⟩), (false, ⟨false, 56915050850173296⟩), (false, ⟨false, 56791432370837124⟩), (false, ⟨false, 56729623131169038⟩), (false, ⟨false, 56698718511334995⟩), (true, ⟨false, 31646330710059967⟩), (true, ⟨false, 15823165355029983⟩), (true, ⟨false, 11867374016272487⟩), (true, ⟨false, 11372900098927800⟩), (true, ⟨false, 11125663140255456⟩), (true, ⟨false, 11063853900587370⟩), (true, ⟨false, 11032949280753327⟩), (true, ⟨false, 11017496970836305⟩)], [(false, ⟨false, 56574858589656369⟩), (false, ⟨false, 56512928628817056⟩), (false, ⟨false, 56481963648397400⟩), (false, ⟨false, 56466481158187572⟩), (false, ⟨false, 56458739913082658⟩), (false, ⟨false, 56454869290530201⟩), (false, ⟨false, 56424380578119929⟩), (false, ⟨false, 56409136221914793⟩), (false, ⟨false, 56401514043812225⟩), (false, ⟨false, 56397702954760941⟩)], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p36_210 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_210 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_211 : SlimCountTreeJ := .split 3 t_bn_p36_209 t_bn_p36_210

private theorem ok_bn_p36_211 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_211 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_209 ok_bn_p36_210

private def t_bn_p36_212 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_212 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_212 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_213 : SlimCountTreeJ := .split 2 t_bn_p36_211 t_bn_p36_212

private theorem ok_bn_p36_213 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_213 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_211 ok_bn_p36_212

private def t_bn_p36_214 : SlimCountTreeJ := .split 1 t_bn_p36_208 t_bn_p36_213

private theorem ok_bn_p36_214 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_214 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_208 ok_bn_p36_213

private def t_bn_p36_215 : SlimCountTreeJ := .split 3 t_bn_p36_173 t_bn_p36_214

private theorem ok_bn_p36_215 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_215 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_173 ok_bn_p36_214

private def t_bn_p36_216 : SlimCountTreeJ := .split 1 t_bn_p36_146 t_bn_p36_215

private theorem ok_bn_p36_216 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_216 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_146 ok_bn_p36_215

private def t_bn_p36_217 : SlimCountTreeJ :=
  (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 5, true⟩)))

private theorem ok_bn_p36_217 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_217 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_218 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩)) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))

private theorem ok_bn_p36_218 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ } t_bn_p36_218 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_219 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))

private theorem ok_bn_p36_219 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨3613, 50000⟩, a0U := ⟨7226, 50000⟩ } t_bn_p36_219 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_220 : SlimCountTreeJ := .split 4 t_bn_p36_218 t_bn_p36_219

private theorem ok_bn_p36_220 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_220 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 50000⟩, a0U := ⟨3613, 50000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨3613, 50000⟩, a0U := ⟨7226, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_218 ok_bn_p36_219

private def t_bn_p36_221 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p36_221 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_221 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_222 : SlimCountTreeJ := .split 3 t_bn_p36_220 t_bn_p36_221

private theorem ok_bn_p36_222 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_222 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_220 ok_bn_p36_221

private def t_bn_p36_223 : SlimCountTreeJ := .split 1 t_bn_p36_217 t_bn_p36_222

private theorem ok_bn_p36_223 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨120469, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_223 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨120469, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 4000000⟩, lamU := ⟨240938, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_217 ok_bn_p36_222

private def t_bn_p36_224 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p36_224 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨120469, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_224 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_225 : SlimCountTreeJ := .split 3 t_bn_p36_223 t_bn_p36_224

private theorem ok_bn_p36_225 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨120469, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_225 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨120469, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨120469, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_223 ok_bn_p36_224

private def t_bn_p36_226 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3954582], [0, 0, 0, 4598993], [0, 0, 0, 3801051], [0, 0, 0, 3003109], [0, 0, 0, 2205167]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 491477], [0, 0, 0, 1289420]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 104957687480755263⟩), (false, ⟨false, 103056383249460291⟩), (false, ⟨false, 102105731133812805⟩), (false, ⟨false, 101630405075989062⟩), (false, ⟨false, 101392742047077190⟩), (false, ⟨false, 101273910532621254⟩), (false, ⟨false, 101244202654007270⟩), (true, ⟨false, 91262603102158657⟩), (true, ⟨false, 83657386176978769⟩), (true, ⟨false, 79854777714388825⟩), (true, ⟨false, 79735946199932889⟩), (true, ⟨false, 79676530442704921⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 3461592], [0, 0, 0, 3461056], [0, 0, 0, 4398216], [0, 0, 0, 5335376], [0, 0, 0, 6272536]⟩) (.active ⟨[0, 0, 0, 14992], [0, 0, 0, 15528], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) .leafJointInward) (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3019760], [0, 0, 0, 3640202], [0, 0, 0, 4260645], [0, 0, 0, 4881089], [0, 0, 0, 5501532]⟩) (.active ⟨[0, 0, 0, 428277], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4174752], [0, 0, 0, 4645566], [0, 0, 0, 5116380], [0, 0, 0, 5587194], [0, 0, 0, 6058008]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7605499], [0, 0, 0, 8185037], [0, 0, 0, 10483932], [0, 0, 0, 12782828], [0, 0, 0, 15081723]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p36_226 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_226 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_227 : SlimCountTreeJ := .split 1 t_bn_p36_225 t_bn_p36_226

private theorem ok_bn_p36_227 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_227 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨120469, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 2000000⟩, lamU := ⟨240938, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_225 ok_bn_p36_226

private def t_bn_p36_228 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p36_228 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_228 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_229 : SlimCountTreeJ := .split 3 t_bn_p36_227 t_bn_p36_228

private theorem ok_bn_p36_229 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_229 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_227 ok_bn_p36_228

private def t_bn_p36_230 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5864669], [0, 0, 0, 5054113], [0, 0, 0, 5884681], [0, 0, 0, 6715250], [0, 0, 0, 7545818]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4427386], [0, 0, 0, 3821389], [0, 0, 0, 4421778], [0, 0, 0, 5038685], [0, 0, 0, 5655592]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 94962099209545447⟩), (false, ⟨false, 91862620039609520⟩), (false, ⟨false, 91668902591488524⟩), (true, ⟨false, 74387500078462238⟩), (true, ⟨false, 61989583398718531⟩), (true, ⟨false, 61602148502476540⟩), (true, ⟨false, 61408431054355544⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 3603712], [0, 0, 0, 3147477], [0, 0, 0, 3537775], [0, 0, 0, 4007275], [0, 0, 0, 4476776]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 282955], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4257108], [0, 0, 0, 4725688], [0, 0, 0, 5194268], [0, 0, 0, 5662849], [0, 0, 0, 6131429]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p36_230 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_230 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_231 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4205681], [0, 0, 0, 5040208], [0, 0, 0, 5874736], [0, 0, 0, 6709263], [0, 0, 0, 7543791]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6084873], [0, 0, 0, 5282809], [0, 0, 0, 5942765], [0, 0, 0, 6777101], [0, 0, 0, 7611438]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6087722], [0, 0, 0, 5292485], [0, 0, 0, 5936683], [0, 0, 0, 6772864], [0, 0, 0, 7609044]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 3287631], [0, 0, 0, 3651324], [0, 0, 0, 4015016], [0, 0, 0, 4378709], [0, 0, 0, 4742401]⟩) (.active ⟨[0, 0, 0, 137516], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7609044], [0, 0, 0, 8445224], [0, 0, 0, 9281405], [0, 0, 0, 10117585], [0, 0, 0, 10953765]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p36_231 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_231 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_232 : SlimCountTreeJ := .split 0 t_bn_p36_230 t_bn_p36_231

private theorem ok_bn_p36_232 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_232 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_230 ok_bn_p36_231

private def t_bn_p36_233 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6200626], [0, 0, 0, 5385529], [0, 0, 0, 6030680], [0, 0, 0, 6860452], [0, 0, 0, 7690223]⟩) (.active ⟨[949055, 0, 0, 0], [1778826, 0, 0, 0], [1148351, 0, 0, 0], [333254, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6208394], [0, 0, 0, 5399707], [0, 0, 0, 6029755], [0, 0, 0, 6861956], [0, 0, 0, 7694156]⟩) (.active ⟨[957618, 0, 0, 0], [1789818, 0, 0, 0], [1183284, 0, 0, 0], [374598, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.split 0 (.slim (.leaf ⟨⟨[(false, ⟨false, 91564423638333909⟩), (false, ⟨false, 88691094297514955⟩), (false, ⟨false, 87972761962310216⟩), (true, ⟨false, 68959904179654897⟩), (true, ⟨false, 57466586816379081⟩), (true, ⟨false, 56029922145969604⟩), (true, ⟨false, 55670755978367234⟩), (true, ⟨false, 55491172894566049⟩), (true, ⟨false, 55446277123615753⟩), (true, ⟨false, 55423829238140605⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 4511246], [0, 0, 0, 4979377], [0, 0, 0, 5447507], [0, 0, 0, 5915638], [0, 0, 0, 6383768]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupled 15 ⟨[448367, 0, 0], [326433, 0, 0], [204500, 0, 0], [82566, 0, 0], [0, 0, 0]⟩)⟩, [], [4], 5, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward))) .leafJointInward)

private theorem ok_bn_p36_233 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_233 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_234 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4619345], [0, 0, 0, 4023038], [0, 0, 0, 4480367], [0, 0, 0, 5100668], [0, 0, 0, 5720969]⟩) (.active ⟨[0, 0, 0, 0], [466312, 0, 0, 0], [32977, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4620816], [0, 0, 0, 4029584], [0, 0, 0, 4475959], [0, 0, 0, 5097631], [0, 0, 0, 5719303]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6341265], [0, 0, 0, 5539201], [0, 0, 0, 6109826], [0, 0, 0, 6944163], [0, 0, 0, 7778500]⟩) (.active ⟨[1069693, 0, 0, 0], [1904030, 0, 0, 0], [1365677, 0, 0, 0], [563613, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6342372], [0, 0, 0, 5547135], [0, 0, 0, 6104052], [0, 0, 0, 6940232], [0, 0, 0, 7776412]⟩) (.active ⟨[1073712, 0, 0, 0], [1909893, 0, 0, 0], [1393919, 0, 0, 0], [598682, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_234 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_234 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_235 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7694994], [0, 0, 0, 8529331], [0, 0, 0, 9363667], [0, 0, 0, 10198004], [0, 0, 0, 11032340]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5719303], [0, 0, 0, 6340975], [0, 0, 0, 6962647], [0, 0, 0, 7584319], [0, 0, 0, 8205990]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5783052], [0, 0, 0, 6403353], [0, 0, 0, 7023654], [0, 0, 0, 7643955], [0, 0, 0, 8264256]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5781500], [0, 0, 0, 6403172], [0, 0, 0, 7024844], [0, 0, 0, 7646516], [0, 0, 0, 8268188]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_235 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_235 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_236 : SlimCountTreeJ := .split 3 t_bn_p36_234 t_bn_p36_235

private theorem ok_bn_p36_236 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_236 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_234 ok_bn_p36_235

private def t_bn_p36_237 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_237 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_237 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_238 : SlimCountTreeJ := .split 2 t_bn_p36_236 t_bn_p36_237

private theorem ok_bn_p36_238 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_238 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_236 ok_bn_p36_237

private def t_bn_p36_239 : SlimCountTreeJ := .split 0 t_bn_p36_233 t_bn_p36_238

private theorem ok_bn_p36_239 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_239 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_233 ok_bn_p36_238

private def t_bn_p36_240 : SlimCountTreeJ := .split 1 t_bn_p36_232 t_bn_p36_239

private theorem ok_bn_p36_240 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_240 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_232 ok_bn_p36_239

private def t_bn_p36_241 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 3724422], [0, 0, 0, 4292468], [0, 0, 0, 4860513], [0, 0, 0, 5428559], [0, 0, 0, 5996604]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward))

private theorem ok_bn_p36_241 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_241 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_242 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4808933], [0, 0, 0, 5170900], [0, 0, 0, 5532867], [0, 0, 0, 5894833], [0, 0, 0, 6256800]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 0 .leafJointInward .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 6, true⟩))) .leafJointInward)

private theorem ok_bn_p36_242 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_57 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_242 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_243 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 91632275572837168⟩), (false, ⟨false, 91274169591711412⟩), (false, ⟨false, 91184643096429973⟩), (false, ⟨false, 91139879848789253⟩), (false, ⟨false, 91117498224968893⟩), (true, ⟨false, 68756348376145119⟩), (true, ⟨false, 63026652678133025⟩), (true, ⟨false, 60161804829126978⟩), (true, ⟨false, 58729380904623955⟩), (true, ⟨false, 58371274923498199⟩), (true, ⟨false, 58192221932935321⟩), (true, ⟨false, 58147458685294601⟩), (true, ⟨false, 58125077061474241⟩)], [], (.normalized 17 (.active ⟨[0, 0, 0, 3871158], [0, 0, 0, 4156534], [0, 0, 0, 4441911], [0, 0, 0, 4727288], [0, 0, 0, 5012664]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 5, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 5, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_243 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_58 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_243 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_244 : SlimCountTreeJ := .split 0 t_bn_p36_242 t_bn_p36_243

private theorem ok_bn_p36_244 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_244 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_57_eq pc_bn_p36_58_eq ok_bn_p36_242 ok_bn_p36_243

private def t_bn_p36_245 : SlimCountTreeJ := .split 1 t_bn_p36_241 t_bn_p36_244

private theorem ok_bn_p36_245 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_245 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_241 ok_bn_p36_244

private def t_bn_p36_246 : SlimCountTreeJ := .split 3 t_bn_p36_240 t_bn_p36_245

private theorem ok_bn_p36_246 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_246 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_240 ok_bn_p36_245

private def t_bn_p36_247 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 72490979246530937⟩), (false, ⟨false, 64579396569015945⟩), (false, ⟨false, 60623605230258449⟩), (false, ⟨false, 58645709560879701⟩), (false, ⟨false, 57656761726190327⟩), (false, ⟨false, 57162287808845640⟩), (false, ⟨false, 56915050850173296⟩), (false, ⟨false, 56791432370837124⟩), (false, ⟨false, 56729623131169038⟩), (false, ⟨false, 56698718511334995⟩), (true, ⟨false, 31646330710059967⟩), (true, ⟨false, 15823165355029983⟩), (true, ⟨false, 11867374016272487⟩), (true, ⟨false, 11372900098927800⟩), (true, ⟨false, 11125663140255456⟩), (true, ⟨false, 11063853900587370⟩), (true, ⟨false, 11032949280753327⟩), (true, ⟨false, 11017496970836305⟩)], [(false, ⟨false, 56574858589656369⟩), (false, ⟨false, 56512928628817056⟩), (false, ⟨false, 56481963648397400⟩), (false, ⟨false, 56466481158187572⟩), (false, ⟨false, 56458739913082658⟩), (false, ⟨false, 56454869290530201⟩), (false, ⟨false, 56424380578119929⟩), (false, ⟨false, 56409136221914793⟩), (false, ⟨false, 56401514043812225⟩), (false, ⟨false, 56397702954760941⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 5253026], [0, 0, 0, 4659783], [0, 0, 0, 5027099], [0, 0, 0, 5647542], [0, 0, 0, 6267985]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4444440], [0, 0, 0, 4915254], [0, 0, 0, 5386068], [0, 0, 0, 5856882], [0, 0, 0, 6327695]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p36_247 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_247 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_248 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6327695], [0, 0, 0, 6798509], [0, 0, 0, 7269323], [0, 0, 0, 7740137], [0, 0, 0, 8210951]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 4984840], [0, 0, 0, 5270217], [0, 0, 0, 5555594], [0, 0, 0, 5840970], [0, 0, 0, 6126347]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p36_248 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_248 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_249 : SlimCountTreeJ := .split 3 t_bn_p36_247 t_bn_p36_248

private theorem ok_bn_p36_249 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_249 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_247 ok_bn_p36_248

private def t_bn_p36_250 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_250 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_250 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_251 : SlimCountTreeJ := .split 2 t_bn_p36_249 t_bn_p36_250

private theorem ok_bn_p36_251 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_251 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_249 ok_bn_p36_250

private def t_bn_p36_252 : SlimCountTreeJ := .split 1 t_bn_p36_246 t_bn_p36_251

private theorem ok_bn_p36_252 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_252 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_246 ok_bn_p36_251

private def t_bn_p36_253 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) .leafJointInward))

private theorem ok_bn_p36_253 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_253 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_254 : SlimCountTreeJ := .split 3 t_bn_p36_252 t_bn_p36_253

private theorem ok_bn_p36_254 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_254 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_252 ok_bn_p36_253

private def t_bn_p36_255 : SlimCountTreeJ := .split 1 t_bn_p36_229 t_bn_p36_254

private theorem ok_bn_p36_255 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_255 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_229 ok_bn_p36_254

private def t_bn_p36_256 : SlimCountTreeJ := .split 3 t_bn_p36_216 t_bn_p36_255

private theorem ok_bn_p36_256 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_256 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_216 ok_bn_p36_255

private def t_bn_p36_257 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_257 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 500000⟩, lamU := ⟨240938, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_257 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_258 : SlimCountTreeJ := .split 1 t_bn_p36_256 t_bn_p36_257

private theorem ok_bn_p36_258 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      spec_bn_p36.rootBoxShift t_bn_p36_258 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 500000⟩, lamU := ⟨240938, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_256 ok_bn_p36_257

private def t_bn_p36_259 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p36_259 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_259 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_260 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_260 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_260 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_261 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward))

private theorem ok_bn_p36_261 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_261 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_262 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)))) .leafJointInward))

private theorem ok_bn_p36_262 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_262 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_263 : SlimCountTreeJ := .split 1 t_bn_p36_261 t_bn_p36_262

private theorem ok_bn_p36_263 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_263 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨481876, 4000000⟩, lamU := ⟨602345, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨602345, 4000000⟩, lamU := ⟨722814, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_261 ok_bn_p36_262

private def t_bn_p36_264 : SlimCountTreeJ := .split 3 t_bn_p36_260 t_bn_p36_263

private theorem ok_bn_p36_264 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_264 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_260 ok_bn_p36_263

private def t_bn_p36_265 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 0 .leafJointInward (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 66883984715054426⟩), (false, ⟨false, 53782578107327119⟩), (false, ⟨false, 50507226455395292⟩), (false, ⟨false, 48869550629429379⟩), (false, ⟨false, 48050712716446422⟩), (false, ⟨false, 47641293759954944⟩), (false, ⟨false, 47436584281709205⟩), (false, ⟨false, 47334229542586335⟩), (false, ⟨false, 47283052173024900⟩), (true, ⟨false, 26202813215454613⟩), (true, ⟨false, 13101406607727306⟩), (true, ⟨false, 6550703303863653⟩), (true, ⟨false, 4913027477897739⟩), (true, ⟨false, 4503608521406260⟩), (true, ⟨false, 4298899043160521⟩), (true, ⟨false, 4273310358379803⟩), (true, ⟨false, 4260516015989444⟩)], [(false, ⟨false, 46457817088846764⟩), (false, ⟨false, 46045199546757696⟩), (false, ⟨false, 45838890775713162⟩), (false, ⟨false, 45735736390190895⟩), (false, ⟨false, 45684159197429761⟩), (false, ⟨false, 45658370601049194⟩), (false, ⟨false, 45645476302858911⟩), (false, ⟨false, 45639029153763769⟩), (false, ⟨false, 45635805579216198⟩), (false, ⟨false, 45634193791942413⟩), (false, ⟨false, 45479411845306706⟩), (false, ⟨false, 45402020871988853⟩), (false, ⟨false, 45363325385329926⟩), (false, ⟨false, 45343977642000463⟩), (false, ⟨false, 45334303770335731⟩), (false, ⟨false, 45329466834503365⟩), (false, ⟨false, 45327048366587182⟩), (false, ⟨false, 45325839132629091⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p36_265 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_265 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_266 : SlimCountTreeJ := .split 1 t_bn_p36_264 t_bn_p36_265

private theorem ok_bn_p36_266 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_266 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨240938, 2000000⟩, lamU := ⟨361407, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨361407, 2000000⟩, lamU := ⟨481876, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_264 ok_bn_p36_265

private def t_bn_p36_267 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩))) (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 60368163545499676⟩), (false, ⟨false, 59664682051057517⟩), (false, ⟨false, 59312941303836437⟩), (false, ⟨false, 59137070930225897⟩), (false, ⟨false, 59049135743420627⟩), (true, ⟨false, 33767111733223630⟩), (true, ⟨false, 28139259777686358⟩), (true, ⟨false, 26732296788802040⟩), (true, ⟨false, 26028815294359881⟩), (true, ⟨false, 25940880107554611⟩), (true, ⟨false, 25918896310853293⟩)], [(false, ⟨false, 58922385415564593⟩), (false, ⟨false, 58859010251636576⟩), (false, ⟨false, 58827322669672567⟩), (false, ⟨false, 58811478878690563⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 34398705442324781⟩), (false, ⟨false, 33898341061093742⟩), (false, ⟨false, 33648158870478223⟩), (false, ⟨false, 33523067775170463⟩), (false, ⟨false, 33507431388256993⟩), (false, ⟨false, 33499613194800258⟩), (true, ⟨false, 8005830099696610⟩), (true, ⟨false, 6004372574772457⟩), (true, ⟨false, 5003643812310381⟩), (true, ⟨false, 4878552717002621⟩), (true, ⟨false, 4816007169348741⟩), (true, ⟨false, 4808188975892006⟩)], [(false, ⟨false, 33277527636919880⟩), (false, ⟨false, 33166484857979691⟩), (false, ⟨false, 33110963468509596⟩), (false, ⟨false, 33083202773774549⟩), (false, ⟨false, 33069322426407025⟩), (false, ⟨false, 33062382252723263⟩), (false, ⟨false, 33058912165881382⟩), (false, ⟨false, 33057177122460442⟩), (false, ⟨false, 32953047407150562⟩), (false, ⟨false, 32900982549495622⟩), (false, ⟨false, 32887966335081887⟩), (false, ⟨false, 32881458227875019⟩), (false, ⟨false, 32878204174271585⟩), (false, ⟨false, 32876577147469868⟩)], .emptyVarId⟩, [], [], 0, false⟩))) .leafJointInward))

private theorem ok_bn_p36_267 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_267 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_268 : SlimCountTreeJ := .split 3 t_bn_p36_266 t_bn_p36_267

private theorem ok_bn_p36_268 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_268 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_266 ok_bn_p36_267

private def t_bn_p36_269 : SlimCountTreeJ := .split 1 t_bn_p36_259 t_bn_p36_268

private theorem ok_bn_p36_269 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_269 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨120469, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 1000000⟩, lamU := ⟨240938, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_259 ok_bn_p36_268

private def t_bn_p36_270 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p36_270 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_270 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_271 : SlimCountTreeJ := .split 3 t_bn_p36_269 t_bn_p36_270

private theorem ok_bn_p36_271 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_271 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_269 ok_bn_p36_270

private def t_bn_p36_272 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_272 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 500000⟩, lamU := ⟨240938, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ } t_bn_p36_272 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_273 : SlimCountTreeJ := .split 1 t_bn_p36_271 t_bn_p36_272

private theorem ok_bn_p36_273 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      spec_bn_p36.rootBoxShift t_bn_p36_273 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨120469, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨120469, 500000⟩, lamU := ⟨240938, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3613, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_271 ok_bn_p36_272

private def t_bn_p36_274 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_274 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 7
      spec_bn_p36.rootBoxShift t_bn_p36_274 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_275 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_275 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 8
      spec_bn_p36.rootBoxShift t_bn_p36_275 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_276 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_276 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 9
      spec_bn_p36.rootBoxShift t_bn_p36_276 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_277 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_277 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 10
      spec_bn_p36.rootBoxShift t_bn_p36_277 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_278 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_278 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 11
      spec_bn_p36.rootBoxShift t_bn_p36_278 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_279 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_279 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 12
      spec_bn_p36.rootBoxShift t_bn_p36_279 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_280 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_280 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 13
      spec_bn_p36.rootBoxShift t_bn_p36_280 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_281 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_281 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 14
      spec_bn_p36.rootBoxShift t_bn_p36_281 = true := by
  prawitz_kernel_rfl

private def roots_bn_p36 : List SlimCountTreeJ :=
  [t_bn_p36_1, t_bn_p36_2, t_bn_p36_3, t_bn_p36_4, t_bn_p36_83, t_bn_p36_258, t_bn_p36_273, t_bn_p36_274, t_bn_p36_275, t_bn_p36_276, t_bn_p36_277, t_bn_p36_278, t_bn_p36_279, t_bn_p36_280, t_bn_p36_281]

private theorem roots_bn_p36_ok :
    checkJointCountForestFast spec_bn_p36 roots_bn_p36 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p36_eq rc0_bn_p36_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p36_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p36_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p36_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p36_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p36_83
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p36_258
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p36_273
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p36_274
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p36_275
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p36_276
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p36_277
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p36_278
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p36_279
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p36_280
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_bn_p36_281
    (by decide))))))))))))))))

theorem bn_p36_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p36 P H) :
    Real.sqrt (spec_bn_p36.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p36.n H - gaussianCDF (H / Real.sqrt (spec_bn_p36.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p36_ok

end BerryEsseen.Data.Finite12To14.N14

end
