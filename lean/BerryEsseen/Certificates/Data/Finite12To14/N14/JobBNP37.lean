module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p37 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨37, 100⟩, pU := ⟨38, 100⟩,
    lamMax := ⟨12401, 25000⟩, d0 := ⟨18931, 125000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨12, 5⟩,
    outer0 := ⟨221111, 500000⟩, outer1 := ⟨598333, 1000000⟩,
    hMinus := ⟨95827, 50000⟩, hPlus := ⟨1732503, 1000000⟩,
    dCap := ⟨585331, 500000⟩,
    bCharge := ⟨419, 12500⟩, gCharge := ⟨3754243, 500000⟩, hCharge := ⟨57311, 25000⟩,
    gapA := ⟨27961, 62500⟩, gapB := ⟨14397, 15625⟩,
    quads := [
    { a := ⟨false, 15883, 15625⟩, fPlus := ⟨false, 108511, 250000⟩, fMinus := ⟨false, 802639, 1000000⟩, qBudget := ⟨229797, 500000⟩ },
    { a := ⟨false, 33333, 31250⟩, fPlus := ⟨false, 108511, 250000⟩, fMinus := ⟨false, 802639, 1000000⟩, qBudget := ⟨519811, 1000000⟩ },
    { a := ⟨false, 254231, 250000⟩, fPlus := ⟨false, 86793, 200000⟩, fMinus := ⟨false, 401473, 500000⟩, qBudget := ⟨229929, 500000⟩ },
    { a := ⟨false, 533549, 500000⟩, fPlus := ⟨false, 86793, 200000⟩, fMinus := ⟨false, 401473, 500000⟩, qBudget := ⟨520087, 1000000⟩ },
    { a := ⟨false, 58889, 62500⟩, fPlus := ⟨false, 432157, 1000000⟩, fMinus := ⟨false, 101243, 125000⟩, qBudget := ⟨58233, 125000⟩ },
    { a := ⟨false, 247311, 250000⟩, fPlus := ⟨false, 432157, 1000000⟩, fMinus := ⟨false, 101243, 125000⟩, qBudget := ⟨263183, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 16709, 125000⟩, ⟨false, 307221, 1000000⟩)),
    useAlloc := false }

private def sqN_bn_p37 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_bn_p37_eq :
    sqN_bn_p37 = sqrtCheckedF (DInterval.ofNat spec_bn_p37.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p37 : ProbSlabCache :=
  { n := 14, pL := ⟨37, 100⟩, pU := ⟨38, 100⟩,
    massTbl := [(⟨false, 1429826667639255⟩, ⟨false, 1788823255187205⟩), (⟨false, 12268835277162646⟩, ⟨false, 14708102320428132⟩), (⟨false, 48877456668696292⟩, ⟨false, 56147596953380387⟩), (⟨false, 119828603445836012⟩, ⟨false, 131902291255560280⟩), (⟨false, 201969178388545568⟩, ⟨false, 213032668813544580⟩), (⟨false, 247575121895637536⟩, ⟨false, 250228849082576364⟩), (⟨false, 220439700382268367⟩, ⟨false, 227609386258893639⟩), (⟨false, 147959526787190976⟩, ⟨false, 159431459499318864⟩), (⟨false, 76034756821194171⟩, ⟨false, 85501548844392681⟩), (⟨false, 29770222247451686⟩, ⟨false, 34936116732118602⟩), (⟨false, 8742049390124050⟩, ⟨false, 10706229321133346⟩), (⟨false, 1866988902941344⟩, ⟨false, 2386139086235268⟩), (⟨false, 274121386542913⟩, ⟨false, 365618085794143⟩), (⟨false, 24767988527674⟩, ⟨false, 34475154491750⟩), (⟨false, 1039019926898⟩, ⟨false, 1509280957013⟩)],
    cumHiTbl := [⟨false, 1788823255187205⟩, ⟨false, 16496925575615337⟩, ⟨false, 72644522528995724⟩, ⟨false, 204546813784556004⟩, ⟨false, 417579482598100584⟩, ⟨false, 667808331680676948⟩, ⟨false, 888248032062948318⟩, ⟨false, 1036207558850142726⟩, ⟨false, 1112242315671339900⟩, ⟨false, 1142012537918793588⟩, ⟨false, 1150754587308918639⟩, ⟨false, 1152621576211860347⟩, ⟨false, 1152895697598403442⟩, ⟨false, 1152920465586931144⟩, ⟨false, 1152921504606858043⟩],
    cdfMidTbl := [⟨⟨false, 1599999999999999⟩, ⟨false, 1600000000000001⟩⟩, ⟨⟨false, 15039999999999985⟩, ⟨false, 15040000000000015⟩⟩, ⟨⟨false, 67455999999999894⟩, ⟨false, 67456000000000106⟩⟩, ⟨⟨false, 193254399999999530⟩, ⟨false, 193254400000000470⟩⟩, ⟨⟨false, 400821759999998529⟩, ⟨false, 400821760000001471⟩⟩, ⟨⟨false, 649902591999996527⟩, ⟨false, 649902592000003473⟩⟩, ⟨⟨false, 874075340799993524⟩, ⟨false, 874075340800006476⟩⟩, ⟨⟨false, 1027793797119990092⟩, ⟨false, 1027793797120009908⟩⟩, ⟨⟨false, 1108495986687987089⟩, ⟨false, 1108495986688012911⟩⟩, ⟨⟨false, 1140776862515185087⟩, ⟨false, 1140776862515214913⟩⟩, ⟨⟨false, 1150461125263344086⟩, ⟨false, 1150461125263375914⟩⟩, ⟨⟨false, 1152574055317487722⟩, ⟨false, 1152574055317520278⟩⟩, ⟨⟨false, 1152890994825609231⟩, ⟨false, 1152890994825641969⟩⟩, ⟨⟨false, 1152920250780205057⟩, ⟨false, 1152920250780237823⟩⟩, ⟨⟨false, 1152921504606830592⟩, ⟨false, 1152921504606863360⟩⟩] }

private theorem rc0_bn_p37_eq :
    rc0_bn_p37 = buildProbSlabCache spec_bn_p37.n
      spec_bn_p37.rootBoxShift.pL spec_bn_p37.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p37_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p37_1 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 0
      spec_bn_p37.rootBoxShift t_bn_p37_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p37_2 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 1
      spec_bn_p37.rootBoxShift t_bn_p37_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p37_3 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 2
      spec_bn_p37.rootBoxShift t_bn_p37_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p37_4 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 3
      spec_bn_p37.rootBoxShift t_bn_p37_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p37_5 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_6 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 24)⟩, [], [4], 5, true⟩))))

private theorem ok_bn_p37_6 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p37_7 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_8 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p37_8 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_9 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 4 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward))))

private theorem ok_bn_p37_9 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 32⟩, uShiftU := ⟨23, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_10 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))

private theorem ok_bn_p37_10 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 32⟩, uShiftU := ⟨24, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_10 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_11 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(true, ⟨false, 36620544871308529⟩), (true, ⟨false, 30517120726090441⟩), (true, ⟨false, 27465408653481397⟩), (true, ⟨false, 25939552617176875⟩), (true, ⟨false, 25558088608100744⟩), (true, ⟨false, 25367356603562679⟩), (true, ⟨false, 25343515102995420⟩), (true, ⟨false, 25331594352711791⟩)], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 6, true⟩)) .leafJointInward))

private theorem ok_bn_p37_11 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 32⟩, uShiftU := ⟨24, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨18931, 500000⟩ } t_bn_p37_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_12 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)) .leafJointInward))

private theorem ok_bn_p37_12 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 32⟩, uShiftU := ⟨24, 32⟩, a0L := ⟨18931, 500000⟩, a0U := ⟨37862, 500000⟩ } t_bn_p37_12 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_13 : SlimCountTreeJ := .split 4 t_bn_p37_11 t_bn_p37_12

private theorem ok_bn_p37_13 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 32⟩, uShiftU := ⟨24, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 32⟩, uShiftU := ⟨24, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨18931, 500000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 32⟩, uShiftU := ⟨24, 32⟩, a0L := ⟨18931, 500000⟩, a0U := ⟨37862, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_11 ok_bn_p37_12

private def t_bn_p37_14 : SlimCountTreeJ := .split 1 t_bn_p37_10 t_bn_p37_13

private theorem ok_bn_p37_14 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 32⟩, uShiftU := ⟨24, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 32⟩, uShiftU := ⟨24, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 32⟩, uShiftU := ⟨24, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_10 ok_bn_p37_13

private def t_bn_p37_15 : SlimCountTreeJ := .split 3 t_bn_p37_9 t_bn_p37_14

private theorem ok_bn_p37_15 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 32⟩, uShiftU := ⟨23, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 32⟩, uShiftU := ⟨24, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_9 ok_bn_p37_14

private def t_bn_p37_16 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p37_16 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ } t_bn_p37_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_17 : SlimCountTreeJ := .split 4 t_bn_p37_15 t_bn_p37_16

private theorem ok_bn_p37_17 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_15 ok_bn_p37_16

private def t_bn_p37_18 : SlimCountTreeJ := .split 3 t_bn_p37_8 t_bn_p37_17

private theorem ok_bn_p37_18 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_8 ok_bn_p37_17

private def t_bn_p37_19 : SlimCountTreeJ := .split 3 t_bn_p37_7 t_bn_p37_18

private theorem ok_bn_p37_19 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_7 ok_bn_p37_18

private def t_bn_p37_20 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4], 4, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) .leafJointInward))))

private theorem ok_bn_p37_20 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_21 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 23 (.active ⟨[0, 0, 0, 2323377], [0, 0, 0, 2402505], [0, 0, 0, 2481633], [0, 0, 0, 2560761], [0, 0, 0, 2639888]⟩) (.active ⟨[0, 0, 0, 956915], [0, 0, 0, 877788], [0, 0, 0, 798660], [0, 0, 0, 719532], [0, 0, 0, 640404]⟩))⟩, [], [4, 6], 6, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 75779689838173491⟩), (false, ⟨false, 59104793411725484⟩), (false, ⟨false, 57020431358419483⟩), (false, ⟨false, 56955295044253670⟩), (true, ⟨false, 33349792852896013⟩), (true, ⟨false, 16674896426448006⟩), (true, ⟨false, 12506172319836004⟩), (true, ⟨false, 10421810266530003⟩), (true, ⟨false, 10161265009866753⟩), (true, ⟨false, 10030992381535128⟩), (true, ⟨false, 10014708302993674⟩)], [(false, ⟨false, 56501376354910664⟩), (false, ⟨false, 56274417010239161⟩), (false, ⟨false, 56160937337903409⟩), (false, ⟨false, 56104197501735533⟩), (false, ⟨false, 56075827583651595⟩), (false, ⟨false, 56061642624609626⟩), (false, ⟨false, 56054550145088642⟩), (false, ⟨false, 56051003905328150⟩), (false, ⟨false, 55944589007515254⟩), (false, ⟨false, 55891381558608806⟩), (false, ⟨false, 55878079696382194⟩), (false, ⟨false, 55871428765268888⟩), (false, ⟨false, 55868103299712235⟩)], (.coupledZero 28)⟩, [], [4], 5, true⟩)) .leafJointInward)) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 28)⟩, [], [4], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 76101837631300721⟩), (false, ⟨false, 59588015101416329⟩), (false, ⟨false, 58555901193298554⟩), (false, ⟨false, 58297872716269110⟩), (false, ⟨false, 58168858477754388⟩), (false, ⟨false, 58104351358497027⟩), (false, ⟨false, 58072097798868347⟩), (false, ⟨false, 58055971019054007⟩), (true, ⟨false, 33027645059768784⟩), (true, ⟨false, 16513822529884392⟩), (true, ⟨false, 12385366897413294⟩), (true, ⟨false, 11353252989295519⟩), (true, ⟨false, 10837196035236632⟩), (true, ⟨false, 10579167558207188⟩), (true, ⟨false, 10450153319692466⟩), (true, ⟨false, 10434026539878125⟩)], [(false, ⟨false, 57587790442568942⟩), (false, ⟨false, 57353700154326409⟩), (false, ⟨false, 57236655010205143⟩), (false, ⟨false, 57178132438144510⟩), (false, ⟨false, 57148871152114193⟩), (false, ⟨false, 57134240509099035⟩), (false, ⟨false, 57126925187591456⟩), (false, ⟨false, 57123267526837666⟩), (false, ⟨false, 57068388327793502⟩), (false, ⟨false, 57040948728271420⟩), (false, ⟨false, 57027228928510379⟩), (false, ⟨false, 57020369028629859⟩), (false, ⟨false, 57016939078689599⟩)], (.coupledZero 30)⟩, [], [4], 7, true⟩)) .leafJointInward))) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p37_21 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_22 : SlimCountTreeJ := .split 1 t_bn_p37_20 t_bn_p37_21

private theorem ok_bn_p37_22 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_20 ok_bn_p37_21

private def t_bn_p37_23 : SlimCountTreeJ := .split 3 t_bn_p37_19 t_bn_p37_22

private theorem ok_bn_p37_23 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_19 ok_bn_p37_22

private def t_bn_p37_24 : SlimCountTreeJ := .split 1 t_bn_p37_6 t_bn_p37_23

private theorem ok_bn_p37_24 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_6 ok_bn_p37_23

private def t_bn_p37_25 : SlimCountTreeJ := .split 3 t_bn_p37_5 t_bn_p37_24

private theorem ok_bn_p37_25 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_5 ok_bn_p37_24

private def t_bn_p37_26 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_26 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 50000⟩, lamU := ⟨24802, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_26 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_27 : SlimCountTreeJ := .split 1 t_bn_p37_25 t_bn_p37_26

private theorem ok_bn_p37_27 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 4
      spec_bn_p37.rootBoxShift t_bn_p37_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 50000⟩, lamU := ⟨24802, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_25 ok_bn_p37_26

private def t_bn_p37_28 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))))

private theorem ok_bn_p37_28 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_29 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p37_29 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨12401, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_29 = true := by
  prawitz_kernel_rfl

private def pc_bn_p37_30 : ProbSlabCache :=
  { n := 14, pL := ⟨74, 200⟩, pU := ⟨75, 200⟩,
    massTbl := [(⟨false, 1600000000000000⟩, ⟨false, 1788823255187205⟩), (⟨false, 13440000000000000⟩, ⟨false, 14708102320428132⟩), (⟨false, 52416000000000000⟩, ⟨false, 56147596953380387⟩), (⟨false, 125798400000000000⟩, ⟨false, 131902291255560280⟩), (⟨false, 207567360000000000⟩, ⟨false, 213032668813544580⟩), (⟨false, 249080832000000000⟩, ⟨false, 250228849082576364⟩), (⟨false, 220439700382268367⟩, ⟨false, 224172748800000000⟩), (⟨false, 147959526787190976⟩, ⟨false, 153718456320000000⟩), (⟨false, 76034756821194171⟩, ⟨false, 80702189568000000⟩), (⟨false, 29770222247451686⟩, ⟨false, 32280875827200000⟩), (⟨false, 8742049390124050⟩, ⟨false, 9684262748160000⟩), (⟨false, 1866988902941344⟩, ⟨false, 2112930054144000⟩), (⟨false, 274121386542913⟩, ⟨false, 316939508121600⟩), (⟨false, 24767988527674⟩, ⟨false, 29255954595840⟩), (⟨false, 1039019926898⟩, ⟨false, 1253826625536⟩)],
    cumHiTbl := [⟨false, 1788823255187205⟩, ⟨false, 16496925575615337⟩, ⟨false, 72644522528995724⟩, ⟨false, 204546813784556004⟩, ⟨false, 417579482598100584⟩, ⟨false, 667808331680676948⟩, ⟨false, 888248032062948318⟩, ⟨false, 1036207558850142726⟩, ⟨false, 1112242315671339900⟩, ⟨false, 1142012537918793588⟩, ⟨false, 1150754587308918639⟩, ⟨false, 1152621576211860347⟩, ⟨false, 1152895697598403442⟩, ⟨false, 1152920465586931144⟩, ⟨false, 1152921504606858043⟩],
    cdfMidTbl := [⟨⟨false, 1691967286909447⟩, ⟨false, 1691967286909448⟩⟩, ⟨⟨false, 15753496213176801⟩, ⟨false, 15753496213176816⟩⟩, ⟨⟨false, 70010829938634664⟩, ⟨false, 70010829938634770⟩⟩, ⟨⟨false, 198844976952072348⟩, ⟨false, 198844976952072818⟩⟩, ⟨⟨false, 409162872325602292⟩, ⟨false, 409162872325603763⟩⟩, ⟨⟨false, 658863003087800408⟩, ⟨false, 658863003087803881⟩⟩, ⟨⟨false, 881205549802346666⟩, ⟨false, 881205549802353142⟩⟩, ⟨⟨false, 1032049212684384506⟩, ⟨false, 1032049212684394414⟩⟩, ⟨⟨false, 1110400776621616091⟩, ⟨false, 1110400776621629002⟩⟩, ⟨⟨false, 1141408434062910625⟩, ⟨false, 1141408434062925538⟩⟩, ⟨⟨false, 1150611902108235178⟩, ⟨false, 1150611902108251092⟩⟩, ⟨⟨false, 1152598597854346254⟩, ⟨false, 1152598597854362532⟩⟩, ⟨⟨false, 1152893436167265131⟩, ⟨false, 1152893436167281500⟩⟩, ⟨⟨false, 1152920362865778713⟩, ⟨false, 1152920362865795096⟩⟩, ⟨⟨false, 1152921504606836915⟩, ⟨false, 1152921504606853299⟩⟩] }

private theorem pc_bn_p37_30_eq :
    pc_bn_p37_30 = buildProbSlabCache spec_bn_p37.n ⟨74, 200⟩ ⟨75, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p37_31 : ProbSlabCache :=
  { n := 14, pL := ⟨75, 200⟩, pU := ⟨76, 200⟩,
    massTbl := [(⟨false, 1429826667639255⟩, ⟨false, 1600000000000000⟩), (⟨false, 12268835277162646⟩, ⟨false, 13440000000000000⟩), (⟨false, 48877456668696292⟩, ⟨false, 52416000000000000⟩), (⟨false, 119828603445836012⟩, ⟨false, 125798400000000000⟩), (⟨false, 201969178388545568⟩, ⟨false, 207567360000000000⟩), (⟨false, 247575121895637536⟩, ⟨false, 249080832000000000⟩), (⟨false, 224172748800000000⟩, ⟨false, 227609386258893639⟩), (⟨false, 153718456320000000⟩, ⟨false, 159431459499318864⟩), (⟨false, 80702189568000000⟩, ⟨false, 85501548844392681⟩), (⟨false, 32280875827200000⟩, ⟨false, 34936116732118602⟩), (⟨false, 9684262748160000⟩, ⟨false, 10706229321133346⟩), (⟨false, 2112930054144000⟩, ⟨false, 2386139086235268⟩), (⟨false, 316939508121600⟩, ⟨false, 365618085794143⟩), (⟨false, 29255954595840⟩, ⟨false, 34475154491750⟩), (⟨false, 1253826625536⟩, ⟨false, 1509280957013⟩)],
    cumHiTbl := [⟨false, 1600000000000000⟩, ⟨false, 15040000000000000⟩, ⟨false, 67456000000000000⟩, ⟨false, 193254400000000000⟩, ⟨false, 400821760000000000⟩, ⟨false, 649902592000000000⟩, ⟨false, 874075340800000000⟩, ⟨false, 1027793797120000000⟩, ⟨false, 1108495986688000000⟩, ⟨false, 1140776862515200000⟩, ⟨false, 1150461125263360000⟩, ⟨false, 1152574055317504000⟩, ⟨false, 1152890994825625600⟩, ⟨false, 1152920250780221440⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 1512692733149113⟩, ⟨false, 1512692733149115⟩⟩, ⟨⟨false, 14355393286872909⟩, ⟨false, 14355393286872925⟩⟩, ⟨⟨false, 64978327397233976⟩, ⟨false, 64978327397234083⟩⟩, ⟨⟨false, 187774520982206156⟩, ⟨false, 187774520982206627⟩⟩, ⟨⟨false, 392558132974814805⟩, ⟨false, 392558132974816277⟩⟩, ⟨⟨false, 640930224628500805⟩, ⟨false, 640930224628504279⟩⟩, ⟨⟨false, 866859054988177249⟩, ⟨false, 866859054988183726⟩⟩, ⟨⟨false, 1023440826115249969⟩, ⟨false, 1023440826115259878⟩⟩, ⟨⟨false, 1106526635393018266⟩, ⟨false, 1106526635393031178⟩⟩, ⟨⟨false, 1140116882249626708⟩, ⟨false, 1140116882249641622⟩⟩, ⟨⟨false, 1150301876778436809⟩, ⟨false, 1150301876778452724⟩⟩, ⟨⟨false, 1152547855856713925⟩, ⟨false, 1152547855856730568⟩⟩, ⟨⟨false, 1152888360716974763⟩, ⟨false, 1152888360716991588⟩⟩, ⟨⟨false, 1152920128547620041⟩, ⟨false, 1152920128547636894⟩⟩, ⟨⟨false, 1152921504606836173⟩, ⟨false, 1152921504606853027⟩⟩] }

private theorem pc_bn_p37_31_eq :
    pc_bn_p37_31 = buildProbSlabCache spec_bn_p37.n ⟨75, 200⟩ ⟨76, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p37_32 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p37_32 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_32 = true := by
  prawitz_kernel_rfl

private def pc_bn_p37_33 : ProbSlabCache :=
  { n := 14, pL := ⟨148, 400⟩, pU := ⟨149, 400⟩,
    massTbl := [(⟨false, 1691967286909447⟩, ⟨false, 1788823255187205⟩), (⟨false, 14061528926267354⟩, ⟨false, 14708102320428132⟩), (⟨false, 54257333725457863⟩, ⟨false, 56147596953380387⟩), (⟨false, 128834147013437684⟩, ⟨false, 131902291255560280⟩), (⟨false, 210317895373529944⟩, ⟨false, 213032668813544580⟩), (⟨false, 249700130762198116⟩, ⟨false, 250228849082576364⟩), (⟨false, 220439700382268367⟩, ⟨false, 222342546714549261⟩), (⟨false, 147959526787190976⟩, ⟨false, 150843662882041272⟩), (⟨false, 76034756821194171⟩, ⟨false, 78351563937234588⟩), (⟨false, 29770222247451686⟩, ⟨false, 31007657441296536⟩), (⟨false, 8742049390124050⟩, ⟨false, 9203468045325554⟩), (⟨false, 1866988902941344⟩, ⟨false, 1986695746111440⟩), (⟨false, 274121386542913⟩, ⟨false, 294838312918968⟩), (⟨false, 24767988527674⟩, ⟨false, 26926698513596⟩), (⟨false, 1039019926898⟩, ⟨false, 1141741058203⟩)],
    cumHiTbl := [⟨false, 1788823255187205⟩, ⟨false, 16496925575615337⟩, ⟨false, 72644522528995724⟩, ⟨false, 204546813784556004⟩, ⟨false, 417579482598100584⟩, ⟨false, 667808331680676948⟩, ⟨false, 888248032062948318⟩, ⟨false, 1036207558850142726⟩, ⟨false, 1112242315671339900⟩, ⟨false, 1142012537918793588⟩, ⟨false, 1150754587308918639⟩, ⟨false, 1152621576211860347⟩, ⟨false, 1152895697598403442⟩, ⟨false, 1152920465586931144⟩, ⟨false, 1152921504606858043⟩],
    cdfMidTbl := [⟨⟨false, 1739769499207401⟩, ⟨false, 1739769499207402⟩⟩, ⟨⟨false, 16121402854484477⟩, ⟨false, 16121402854484506⟩⟩, ⟨⟨false, 71317711388008089⟩, ⟨false, 71317711388008209⟩⟩, ⟨⟨false, 201681955001976453⟩, ⟨false, 201681955001976937⟩⟩, ⟨⟨false, 413361867470582034⟩, ⟨false, 413361867470583519⟩⟩, ⟨⟨false, 663337748198913792⟩, ⟨false, 663337748198919281⟩⟩, ⟨⟨false, 884737857273409143⟩, ⟨false, 884737857273420638⟩⟩, ⟨⟨false, 1034140486969801215⟩, ⟨false, 1034140486969819574⟩⟩, ⟨⟨false, 1111329370453597299⟩, ⟨false, 1111329370453618661⟩⟩, ⟨⟨false, 1141713861367696621⟩, ⟨false, 1141713861367719985⟩⟩, ⟨⟨false, 1150684232939751514⟩, ⟨false, 1150684232939775879⟩⟩, ⟨⟨false, 1152610276935341774⟩, ⟨false, 1152610276935366503⟩⟩, ⟨⟨false, 1152894588598706685⟩, ⟨false, 1152894588598731505⟩⟩, ⟨⟨false, 1152920415350203651⟩, ⟨false, 1152920415350228513⟩⟩, ⟨⟨false, 1152921504606834523⟩, ⟨false, 1152921504606859386⟩⟩] }

private theorem pc_bn_p37_33_eq :
    pc_bn_p37_33 = buildProbSlabCache spec_bn_p37.n ⟨148, 400⟩ ⟨149, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p37_34 : ProbSlabCache :=
  { n := 14, pL := ⟨149, 400⟩, pU := ⟨150, 400⟩,
    massTbl := [(⟨false, 1600000000000000⟩, ⟨false, 1691967286909448⟩), (⟨false, 13440000000000000⟩, ⟨false, 14061528926267368⟩), (⟨false, 52416000000000000⟩, ⟨false, 54257333725457954⟩), (⟨false, 125798400000000000⟩, ⟨false, 128834147013438048⟩), (⟨false, 207567360000000000⟩, ⟨false, 210317895373530945⟩), (⟨false, 249080832000000000⟩, ⟨false, 249700130762200118⟩), (⟨false, 222342546714546258⟩, ⟨false, 224172748800000000⟩), (⟨false, 150843662882037840⟩, ⟨false, 153718456320000000⟩), (⟨false, 78351563937231585⟩, ⟨false, 80702189568000000⟩), (⟨false, 31007657441294534⟩, ⟨false, 32280875827200000⟩), (⟨false, 9203468045324553⟩, ⟨false, 9684262748160000⟩), (⟨false, 1986695746111076⟩, ⟨false, 2112930054144000⟩), (⟨false, 294838312918877⟩, ⟨false, 316939508121600⟩), (⟨false, 26926698513582⟩, ⟨false, 29255954595840⟩), (⟨false, 1141741058202⟩, ⟨false, 1253826625536⟩)],
    cumHiTbl := [⟨false, 1691967286909448⟩, ⟨false, 15753496213176816⟩, ⟨false, 70010829938634770⟩, ⟨false, 198844976952072818⟩, ⟨false, 409162872325603763⟩, ⟨false, 658863003087803881⟩, ⟨false, 881205549802353142⟩, ⟨false, 1032049212684394414⟩, ⟨false, 1110400776621629002⟩, ⟨false, 1141408434062925538⟩, ⟨false, 1150611902108251092⟩, ⟨false, 1152598597854362532⟩, ⟨false, 1152893436167281500⟩, ⟨false, 1152920362865795096⟩, ⟨false, 1152921504606853299⟩],
    cdfMidTbl := [⟨⟨false, 1645387084928410⟩, ⟨false, 1645387084928411⟩⟩, ⟨⟨false, 15393072389340224⟩, ⟨false, 15393072389340253⟩⟩, ⟨⟨false, 68723663984398820⟩, ⟨false, 68723663984398940⟩⟩, ⟨⟨false, 196035814778191512⟩, ⟨false, 196035814778191996⟩⟩, ⟨⟨false, 404982752882374791⟩, ⟨false, 404982752882376276⟩⟩, ⟨⟨false, 654384487385970465⟩, ⟨false, 654384487385973952⟩⟩, ⟨⟨false, 877651309591285353⟩, ⟨false, 877651309591291843⟩⟩, ⟨⟨false, 1029933670217206593⟩, ⟨false, 1029933670217216515⟩⟩, ⟨⟨false, 1109456370015123969⟩, ⟨false, 1109456370015136894⟩⟩, ⟨⟨false, 1141096140127668563⟩, ⟨false, 1141096140127683490⟩⟩, ⟨⟨false, 1150537548574425850⟩, ⟨false, 1150537548574441778⟩⟩, ⟨⟨false, 1152586527798218442⟩, ⟨false, 1152586527798234734⟩⟩, ⟨⟨false, 1152892238770231343⟩, ⟨false, 1152892238770247817⟩⟩, ⟨⟨false, 1152920308041114759⟩, ⟨false, 1152920308041131261⟩⟩, ⟨⟨false, 1152921504606839615⟩, ⟨false, 1152921504606856118⟩⟩] }

private theorem pc_bn_p37_34_eq :
    pc_bn_p37_34 = buildProbSlabCache spec_bn_p37.n ⟨149, 400⟩ ⟨150, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p37_35 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩))

private theorem ok_bn_p37_35 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_33 spec_bn_p37 5
      { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_35 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_36 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15983974], [0, 0, 0, 15419599], [0, 0, 0, 14855223], [0, 0, 0, 14290847], [0, 0, 0, 13726472]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15986203], [0, 0, 0, 15424345], [0, 0, 0, 14862487], [0, 0, 0, 14300629], [0, 0, 0, 13738771]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)))))

private theorem ok_bn_p37_36 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_33 spec_bn_p37 5
      { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨12401, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_36 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_37 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 128909197296818722⟩), (true, ⟨false, 118166764188750495⟩), (true, ⟨false, 116823960050241966⟩), (true, ⟨false, 116656109532928400⟩), (true, ⟨false, 116572184274271617⟩), (true, ⟨false, 116530221644943225⟩)], [(true, ⟨false, 116501771883799440⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 4477361], [0, 0, 0, 5054291], [0, 0, 0, 5631221], [0, 0, 0, 6208151], [0, 0, 0, 6785082]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 6, true⟩) (.leaf ⟨⟨[(true, ⟨false, 96170261791250392⟩), (true, ⟨false, 80141884826041993⟩), (true, ⟨false, 72127696343437794⟩), (true, ⟨false, 70124149222786744⟩), (true, ⟨false, 69623262442623981⟩), (true, ⟨false, 69560651595103635⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 3778362], [0, 0, 0, 4355292], [0, 0, 0, 4932222], [0, 0, 0, 5509152], [0, 0, 0, 6086082]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 6, true⟩)) (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))))

private theorem ok_bn_p37_37 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_33 spec_bn_p37 5
      { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨12401, 1600000⟩, lamU := ⟨24802, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_38 : SlimCountTreeJ := .split 1 t_bn_p37_36 t_bn_p37_37

private theorem ok_bn_p37_38 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_33 spec_bn_p37 5
      { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨12401, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨12401, 1600000⟩, lamU := ⟨24802, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_36 ok_bn_p37_37

private def t_bn_p37_39 : SlimCountTreeJ := .split 3 t_bn_p37_35 t_bn_p37_38

private theorem ok_bn_p37_39 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_33 spec_bn_p37 5
      { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_35 ok_bn_p37_38

private def t_bn_p37_40 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩))

private theorem ok_bn_p37_40 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_34 spec_bn_p37 5
      { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_41 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p37_41 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_34 spec_bn_p37 5
      { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨12401, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_41 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_42 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩))))

private theorem ok_bn_p37_42 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_34 spec_bn_p37 5
      { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 1600000⟩, lamU := ⟨24802, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_43 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p37_43 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_34 spec_bn_p37 5
      { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 1600000⟩, lamU := ⟨24802, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ } t_bn_p37_43 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_44 : SlimCountTreeJ := .split 4 t_bn_p37_42 t_bn_p37_43

private theorem ok_bn_p37_44 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_34 spec_bn_p37 5
      { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 1600000⟩, lamU := ⟨24802, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 1600000⟩, lamU := ⟨24802, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ }) (rBox := { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 1600000⟩, lamU := ⟨24802, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_42 ok_bn_p37_43

private def t_bn_p37_45 : SlimCountTreeJ := .split 1 t_bn_p37_41 t_bn_p37_44

private theorem ok_bn_p37_45 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_34 spec_bn_p37 5
      { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨12401, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 1600000⟩, lamU := ⟨24802, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_41 ok_bn_p37_44

private def t_bn_p37_46 : SlimCountTreeJ := .split 3 t_bn_p37_40 t_bn_p37_45

private theorem ok_bn_p37_46 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_34 spec_bn_p37 5
      { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_40 ok_bn_p37_45

private def t_bn_p37_47 : SlimCountTreeJ := .split 0 t_bn_p37_39 t_bn_p37_46

private theorem ok_bn_p37_47 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_47 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_33_eq pc_bn_p37_34_eq ok_bn_p37_39 ok_bn_p37_46

private def t_bn_p37_48 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))

private theorem ok_bn_p37_48 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_33 spec_bn_p37 5
      { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_48 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_49 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [8], 3, true⟩)) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [8], 3, true⟩))))

private theorem ok_bn_p37_49 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_33 spec_bn_p37 5
      { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_50 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 120042763520417210⟩), (false, ⟨false, 118678641207685196⟩), (false, ⟨false, 117996580051319189⟩), (false, ⟨false, 117655549473136185⟩), (false, ⟨false, 117485034184044683⟩), (false, ⟨false, 117479705581260573⟩), (true, ⟨false, 30010453941395219⟩), (true, ⟨false, 15005226970697609⟩), (true, ⟨false, 7502613485348804⟩), (true, ⟨false, 7473306401421660⟩)], [(false, ⟨false, 117475628471610817⟩), (true, ⟨false, 7466008250639021⟩), (true, ⟨false, 7462359175247702⟩), (true, ⟨false, 7460534637552042⟩)], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p37_50 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_33 spec_bn_p37 5
      { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ } t_bn_p37_50 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_51 : SlimCountTreeJ := .split 4 t_bn_p37_49 t_bn_p37_50

private theorem ok_bn_p37_51 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_33 spec_bn_p37 5
      { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ }) (rBox := { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_49 ok_bn_p37_50

private def t_bn_p37_52 : SlimCountTreeJ := .split 3 t_bn_p37_48 t_bn_p37_51

private theorem ok_bn_p37_52 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_33 spec_bn_p37 5
      { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_48 ok_bn_p37_51

private def t_bn_p37_53 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))

private theorem ok_bn_p37_53 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_34 spec_bn_p37 5
      { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_53 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_54 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 6, true⟩)) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 5, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 5, true⟩))))

private theorem ok_bn_p37_54 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_34 spec_bn_p37 5
      { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_54 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_55 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 120042763520417210⟩), (false, ⟨false, 118678641207685196⟩), (false, ⟨false, 118337610629502192⟩), (false, ⟨false, 118326953423933973⟩), (true, ⟨false, 30010453941395219⟩), (true, ⟨false, 15005226970697609⟩), (true, ⟨false, 11253920228023206⟩), (true, ⟨false, 9378266856686005⟩), (true, ⟨false, 8440440171017404⟩), (true, ⟨false, 8323211835308829⟩), (true, ⟨false, 8264597667454541⟩), (true, ⟨false, 8235290583527397⟩), (true, ⟨false, 8220637041563825⟩)], [(false, ⟨false, 118322462619048537⟩), (true, ⟨false, 8216623058633373⟩)], (.coupledZero 11)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 5, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p37_55 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_34 spec_bn_p37 5
      { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ } t_bn_p37_55 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_56 : SlimCountTreeJ := .split 4 t_bn_p37_54 t_bn_p37_55

private theorem ok_bn_p37_56 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_34 spec_bn_p37 5
      { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ }) (rBox := { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_54 ok_bn_p37_55

private def t_bn_p37_57 : SlimCountTreeJ := .split 3 t_bn_p37_53 t_bn_p37_56

private theorem ok_bn_p37_57 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_34 spec_bn_p37 5
      { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_57 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_53 ok_bn_p37_56

private def t_bn_p37_58 : SlimCountTreeJ := .split 0 t_bn_p37_52 t_bn_p37_57

private theorem ok_bn_p37_58 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_58 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_33_eq pc_bn_p37_34_eq ok_bn_p37_52 ok_bn_p37_57

private def t_bn_p37_59 : SlimCountTreeJ := .split 1 t_bn_p37_47 t_bn_p37_58

private theorem ok_bn_p37_59 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_47 ok_bn_p37_58

private def t_bn_p37_60 : SlimCountTreeJ := .split 3 t_bn_p37_32 t_bn_p37_59

private theorem ok_bn_p37_60 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_60 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_32 ok_bn_p37_59

private def t_bn_p37_61 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p37_61 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_61 = true := by
  prawitz_kernel_rfl

private def pc_bn_p37_62 : ProbSlabCache :=
  { n := 14, pL := ⟨150, 400⟩, pU := ⟨151, 400⟩,
    massTbl := [(⟨false, 1512692733149113⟩, ⟨false, 1600000000000000⟩), (⟨false, 12842700553723796⟩, ⟨false, 13440000000000000⟩), (⟨false, 50622934110361067⟩, ⟨false, 52416000000000000⟩), (⟨false, 122796193584972180⟩, ⟨false, 125798400000000000⟩), (⟨false, 204783611992608649⟩, ⟨false, 207567360000000000⟩), (⟨false, 248372091653686000⟩, ⟨false, 249080832000000000⟩), (⟨false, 224172748800000000⟩, ⟨false, 225928830359679447⟩), (⟨false, 153718456320000000⟩, ⟨false, 156581771127076152⟩), (⟨false, 80702189568000000⟩, ⟨false, 83085809277771300⟩), (⟨false, 32280875827200000⟩, ⟨false, 33590246856610444⟩), (⟨false, 9684262748160000⟩, ⟨false, 10184994528811102⟩), (⟨false, 2112930054144000⟩, ⟨false, 2245979078277844⟩), (⟨false, 316939508121600⟩, ⟨false, 340504860261020⟩), (⟨false, 29255954595840⟩, ⟨false, 31767830645306⟩), (⟨false, 1253826625536⟩, ⟨false, 1376059216133⟩)],
    cumHiTbl := [⟨false, 1600000000000000⟩, ⟨false, 15040000000000000⟩, ⟨false, 67456000000000000⟩, ⟨false, 193254400000000000⟩, ⟨false, 400821760000000000⟩, ⟨false, 649902592000000000⟩, ⟨false, 874075340800000000⟩, ⟨false, 1027793797120000000⟩, ⟨false, 1108495986688000000⟩, ⟨false, 1140776862515200000⟩, ⟨false, 1150461125263360000⟩, ⟨false, 1152574055317504000⟩, ⟨false, 1152890994825625600⟩, ⟨false, 1152920250780221440⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 1555777766323404⟩, ⟨false, 1555777766323405⟩⟩, ⟨⟨false, 14694149524413220⟩, ⟨false, 14694149524413249⟩⟩, ⟨⟨false, 66207625165100007⟩, ⟨false, 66207625165100218⟩⟩, ⟨⟨false, 190500660578700879⟩, ⟨false, 190500660578701818⟩⟩, ⟨⟨false, 396680139664087686⟩, ⟨false, 396680139664089626⟩⟩, ⟨⟨false, 645417707618803526⟩, ⟨false, 645417707618807468⟩⟩, ⟨⟨false, 870477851770212092⟩, ⟨false, 870477851770219037⟩⟩, ⟨⟨false, 1025629534311464060⟩, ⟨false, 1025629534311474437⟩⟩, ⟨⟨false, 1107519462947339420⟩, ⟨false, 1107519462947352800⟩⟩, ⟨⟨false, 1140450483013335472⟩, ⟨false, 1140450483013350854⟩⟩, ⟨⟨false, 1150382584255684758⟩, ⟨false, 1150382584255701141⟩⟩, ⟨⟨false, 1152561168678309550⟩, ⟨false, 1152561168678326661⟩⟩, ⟨⟨false, 1152889702701961839⟩, ⟨false, 1152889702701979132⟩⟩, ⟨⟨false, 1152920190983484685⟩, ⟨false, 1152920190983501992⟩⟩, ⟨⟨false, 1152921504606836871⟩, ⟨false, 1152921504606854180⟩⟩] }

private theorem pc_bn_p37_62_eq :
    pc_bn_p37_62 = buildProbSlabCache spec_bn_p37.n ⟨150, 400⟩ ⟨151, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p37_63 : ProbSlabCache :=
  { n := 14, pL := ⟨151, 400⟩, pU := ⟨152, 400⟩,
    massTbl := [(⟨false, 1429826667639255⟩, ⟨false, 1512692733149115⟩), (⟨false, 12268835277162646⟩, ⟨false, 12842700553723810⟩), (⟨false, 48877456668696292⟩, ⟨false, 50622934110361158⟩), (⟨false, 119828603445836012⟩, ⟨false, 122796193584972544⟩), (⟨false, 201969178388545568⟩, ⟨false, 204783611992609650⟩), (⟨false, 247575121895637536⟩, ⟨false, 248372091653688002⟩), (⟨false, 225928830359676444⟩, ⟨false, 227609386258893639⟩), (⟨false, 156581771127072720⟩, ⟨false, 159431459499318864⟩), (⟨false, 83085809277768297⟩, ⟨false, 85501548844392681⟩), (⟨false, 33590246856608442⟩, ⟨false, 34936116732118602⟩), (⟨false, 10184994528810101⟩, ⟨false, 10706229321133346⟩), (⟨false, 2245979078277116⟩, ⟨false, 2386139086235268⟩), (⟨false, 340504860260838⟩, ⟨false, 365618085794143⟩), (⟨false, 31767830645278⟩, ⟨false, 34475154491750⟩), (⟨false, 1376059216132⟩, ⟨false, 1509280957013⟩)],
    cumHiTbl := [⟨false, 1512692733149115⟩, ⟨false, 14355393286872925⟩, ⟨false, 64978327397234083⟩, ⟨false, 187774520982206627⟩, ⟨false, 392558132974816277⟩, ⟨false, 640930224628504279⟩, ⟨false, 866859054988183726⟩, ⟨false, 1023440826115259878⟩, ⟨false, 1106526635393031178⟩, ⟨false, 1140116882249641622⟩, ⟨false, 1150301876778452724⟩, ⟨false, 1152547855856730568⟩, ⟨false, 1152888360716991588⟩, ⟨false, 1152920128547636894⟩, ⟨false, 1152921504606853027⟩],
    cdfMidTbl := [⟨⟨false, 1470717852588160⟩, ⟨false, 1470717852588161⟩⟩, ⟨⟨false, 14023605439467380⟩, ⟨false, 14023605439467395⟩⟩, ⟨⟨false, 63767895383850869⟩, ⟨false, 63767895383851066⟩⟩, ⟨⟨false, 185075902250234661⟩, ⟨false, 185075902250235222⟩⟩, ⟨⟨false, 388455976136379817⟩, ⟨false, 388455976136381379⟩⟩, ⟨⟨false, 636440533027735101⟩, ⟨false, 636440533027738665⟩⟩, ⟨⟨false, 863219167046087517⟩, ⟨false, 863219167046094084⟩⟩, ⟨⟨false, 1021227620297162229⟩, ⟨false, 1021227620297172228⟩⟩, ⟨⟨false, 1105517340957504426⟩, ⟨false, 1105517340957517428⟩⟩, ⟨⟨false, 1139775939696717274⟩, ⟨false, 1139775939696732278⟩⟩, ⟨⟨false, 1150218953195692331⟩, ⟨false, 1150218953195708336⟩⟩, ⟨⟨false, 1152534104532944539⟩, ⟨false, 1152534104532960908⟩⟩, ⟨⟨false, 1152886967136157477⟩, ⟨false, 1152886967136173937⟩⟩, ⟨⟨false, 1152920063365463617⟩, ⟨false, 1152920063365480105⟩⟩, ⟨⟨false, 1152921504606837541⟩, ⟨false, 1152921504606854030⟩⟩] }

private theorem pc_bn_p37_63_eq :
    pc_bn_p37_63 = buildProbSlabCache spec_bn_p37.n ⟨151, 400⟩ ⟨152, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p37_64 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩)) (.split 1 (.split 4 (.split 4 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) (.leafRhoFloor ⟨2518374, 1000000000⟩ ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩)) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) (.leafRhoFloor ⟨2518374, 1000000000⟩ ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩))) (.split 4 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) (.leafRhoFloor ⟨2518374, 1000000000⟩ ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩)) (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [10], 5, true⟩))))

private theorem ok_bn_p37_64 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_62 spec_bn_p37 5
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_64 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_65 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))

private theorem ok_bn_p37_65 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_63 spec_bn_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_65 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_66 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 4 (.split 2 (.leafRhoFloor ⟨8694215, 1000000000⟩ ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leafRhoFloor ⟨6368998, 1000000000⟩ ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 2 (.leafRhoFloor ⟨8694215, 1000000000⟩ ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leafRhoFloor ⟨6368998, 1000000000⟩ ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩))) (.leafRhoFloor ⟨6368998, 1000000000⟩ ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 3 (.split 4 (.split 2 (.leafRhoFloor ⟨8694215, 1000000000⟩ ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leafRhoFloor ⟨6368998, 1000000000⟩ ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 2 (.leafRhoFloor ⟨8694215, 1000000000⟩ ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leafRhoFloor ⟨6368998, 1000000000⟩ ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩))) (.leafRhoFloor ⟨6368998, 1000000000⟩ ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)))

private theorem ok_bn_p37_66 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_63 spec_bn_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_66 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_67 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 4 (.split 2 (.leafRhoFloor ⟨8694215, 1000000000⟩ ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leafRhoFloor ⟨6368998, 1000000000⟩ ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 2 (.leafRhoFloor ⟨8694215, 1000000000⟩ ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leafRhoFloor ⟨6368998, 1000000000⟩ ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩))) (.leafRhoFloor ⟨6368998, 1000000000⟩ ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p37_67 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_63 spec_bn_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ } t_bn_p37_67 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_68 : SlimCountTreeJ := .split 4 t_bn_p37_66 t_bn_p37_67

private theorem ok_bn_p37_68 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_63 spec_bn_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_68 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ }) (rBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_66 ok_bn_p37_67

private def t_bn_p37_69 : SlimCountTreeJ := .split 3 t_bn_p37_65 t_bn_p37_68

private theorem ok_bn_p37_69 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_63 spec_bn_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_69 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_65 ok_bn_p37_68

private def t_bn_p37_70 : SlimCountTreeJ := .split 0 t_bn_p37_64 t_bn_p37_69

private theorem ok_bn_p37_70 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_70 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_62_eq pc_bn_p37_63_eq ok_bn_p37_64 ok_bn_p37_69

private def t_bn_p37_71 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)))

private theorem ok_bn_p37_71 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_62 spec_bn_p37 5
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_71 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_72 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩))))

private theorem ok_bn_p37_72 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_62 spec_bn_p37 5
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_72 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_73 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 120042763520417210⟩), (false, ⟨false, 119360702364051203⟩), (false, ⟨false, 119190187074959701⟩), (false, ⟨false, 119147558252686825⟩), (false, ⟨false, 119136901047118606⟩), (false, ⟨false, 119131572444334496⟩), (true, ⟨false, 30010453941395219⟩), (true, ⟨false, 15005226970697609⟩), (true, ⟨false, 11253920228023206⟩), (true, ⟨false, 9378266856686005⟩), (true, ⟨false, 9143810185268854⟩), (true, ⟨false, 9026581849560279⟩), (true, ⟨false, 8967967681705991⟩), (true, ⟨false, 8938660597778847⟩)], [(true, ⟨false, 8936478307593842⟩)], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p37_73 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_62 spec_bn_p37 5
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ } t_bn_p37_73 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_74 : SlimCountTreeJ := .split 4 t_bn_p37_72 t_bn_p37_73

private theorem ok_bn_p37_74 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_62 spec_bn_p37 5
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ }) (rBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_72 ok_bn_p37_73

private def t_bn_p37_75 : SlimCountTreeJ := .split 3 t_bn_p37_71 t_bn_p37_74

private theorem ok_bn_p37_75 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_62 spec_bn_p37 5
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_75 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_71 ok_bn_p37_74

private def t_bn_p37_76 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))

private theorem ok_bn_p37_76 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_63 spec_bn_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_76 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_77 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩))))

private theorem ok_bn_p37_77 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_63 spec_bn_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_77 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_78 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 120042763520417210⟩), (false, ⟨false, 119957505875871459⟩), (false, ⟨false, 119914877053598583⟩), (false, ⟨false, 119904219848030364⟩), (false, ⟨false, 119898891245246254⟩), (true, ⟨false, 30010453941395219⟩), (true, ⟨false, 15005226970697609⟩), (true, ⟨false, 11253920228023206⟩), (true, ⟨false, 10316093542354605⟩), (true, ⟨false, 9847180199520305⟩), (true, ⟨false, 9729951863811730⟩), (true, ⟨false, 9671337695957442⟩), (true, ⟨false, 9642030612030298⟩), (true, ⟨false, 9627377070066726⟩)], [(true, ⟨false, 9622676202356732⟩), (true, ⟨false, 9620325768501735⟩)], (.coupledZero 11)⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p37_78 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_63 spec_bn_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ } t_bn_p37_78 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_79 : SlimCountTreeJ := .split 4 t_bn_p37_77 t_bn_p37_78

private theorem ok_bn_p37_79 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_63 spec_bn_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ }) (rBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_77 ok_bn_p37_78

private def t_bn_p37_80 : SlimCountTreeJ := .split 3 t_bn_p37_76 t_bn_p37_79

private theorem ok_bn_p37_80 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_63 spec_bn_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_80 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_76 ok_bn_p37_79

private def t_bn_p37_81 : SlimCountTreeJ := .split 0 t_bn_p37_75 t_bn_p37_80

private theorem ok_bn_p37_81 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_81 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_62_eq pc_bn_p37_63_eq ok_bn_p37_75 ok_bn_p37_80

private def t_bn_p37_82 : SlimCountTreeJ := .split 1 t_bn_p37_70 t_bn_p37_81

private theorem ok_bn_p37_82 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_82 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨12401, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 800000⟩, lamU := ⟨24802, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_70 ok_bn_p37_81

private def t_bn_p37_83 : SlimCountTreeJ := .split 3 t_bn_p37_61 t_bn_p37_82

private theorem ok_bn_p37_83 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_83 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_61 ok_bn_p37_82

private def t_bn_p37_84 : SlimCountTreeJ := .split 0 t_bn_p37_60 t_bn_p37_83

private theorem ok_bn_p37_84 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_84 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_60 ok_bn_p37_83

private def t_bn_p37_85 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 122770664434403514⟩), (false, ⟨false, 120212942258686774⟩), (false, ⟨false, 118934081170828404⟩), (false, ⟨false, 118294650626899219⟩), (false, ⟨false, 117974935354934626⟩), (true, ⟨false, 122770664434403514⟩), (true, ⟨false, 120212942258686774⟩), (true, ⟨false, 118934081170828404⟩), (true, ⟨false, 118294650626899219⟩), (true, ⟨false, 117974935354934626⟩)], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 120724486813598445⟩), (false, ⟨false, 119466940075956794⟩), (false, ⟨false, 118838166707135969⟩), (false, ⟨false, 118523780022725556⟩), (false, ⟨false, 118484481687174254⟩), (true, ⟨false, 120724486813598445⟩), (true, ⟨false, 119466940075956794⟩), (true, ⟨false, 118838166707135969⟩), (true, ⟨false, 118523780022725556⟩), (true, ⟨false, 118484481687174254⟩)], [(false, ⟨false, 118455554811762346⟩), (true, ⟨false, 118455554811762346⟩)], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 122770664434403514⟩), (false, ⟨false, 120212942258686774⟩), (false, ⟨false, 118934081170828404⟩), (false, ⟨false, 118854152352837255⟩), (false, ⟨false, 118814187943841681⟩), (true, ⟨false, 122770664434403514⟩), (true, ⟨false, 120212942258686774⟩), (true, ⟨false, 118934081170828404⟩), (true, ⟨false, 118854152352837255⟩), (true, ⟨false, 118814187943841681⟩)], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 120724486813598445⟩), (false, ⟨false, 119466940075956794⟩), (false, ⟨false, 119309746733751587⟩), (true, ⟨false, 120724486813598445⟩), (true, ⟨false, 119466940075956794⟩), (true, ⟨false, 119309746733751587⟩)], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 111588263862863148⟩), (false, ⟨false, 102289241874291219⟩), (false, ⟨false, 97639730880005254⟩), (false, ⟨false, 95314975382862272⟩), (false, ⟨false, 94152597634290781⟩), (true, ⟨false, 121041657636103451⟩), (true, ⟨false, 111742635647531522⟩), (true, ⟨false, 109417880150388539⟩), (true, ⟨false, 108255502401817048⟩), (true, ⟨false, 107674313527531302⟩), (true, ⟨false, 107383719090388429⟩), (true, ⟨false, 107311070481102711⟩)], [(true, ⟨false, 107287179446750205⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 16514367], [0, 0, 0, 15428711], [0, 0, 0, 14343055], [0, 0, 0, 13257399], [0, 0, 0, 12171743]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13520885], [0, 0, 0, 12983025], [0, 0, 0, 12445165], [0, 0, 0, 11907306], [0, 0, 0, 11369446]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))))

private theorem ok_bn_p37_85 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_85 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_86 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p37_86 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_86 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_87 : SlimCountTreeJ := .split 3 t_bn_p37_85 t_bn_p37_86

private theorem ok_bn_p37_87 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_87 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_85 ok_bn_p37_86

private def t_bn_p37_88 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 120724486813598445⟩), (false, ⟨false, 120410100129188032⟩), (false, ⟨false, 120252906786982825⟩), (false, ⟨false, 120174310115880222⟩), (false, ⟨false, 120135011780328920⟩), (true, ⟨false, 120724486813598445⟩), (true, ⟨false, 120410100129188032⟩), (true, ⟨false, 120252906786982825⟩), (true, ⟨false, 120174310115880222⟩), (true, ⟨false, 120135011780328920⟩)], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 5, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13461336], [0, 0, 0, 12928570], [0, 0, 0, 12395805], [0, 0, 0, 11863039], [0, 0, 0, 11330273]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13396860], [0, 0, 0, 12869310], [0, 0, 0, 12341759], [0, 0, 0, 11814208], [0, 0, 0, 11286657]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))))))

private theorem ok_bn_p37_88 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_88 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_89 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p37_89 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 800000⟩, lamU := ⟨37203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_89 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_90 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))

private theorem ok_bn_p37_90 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_62 spec_bn_p37 5
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨37203, 800000⟩, lamU := ⟨49604, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_90 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_91 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 125499252771345265⟩), (false, ⟨false, 122771008145881237⟩), (false, ⟨false, 121406885833149223⟩), (false, ⟨false, 121236370544057721⟩), (false, ⟨false, 121151112899511970⟩), (false, ⟨false, 121108484077239094⟩), (false, ⟨false, 121097826871670875⟩), (true, ⟨false, 24553980285915034⟩), (true, ⟨false, 12276990142957517⟩), (true, ⟨false, 10742366375087827⟩), (true, ⟨false, 10694409382341899⟩)], [(true, ⟨false, 10689187502760677⟩)], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))

private theorem ok_bn_p37_91 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_62 spec_bn_p37 5
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨37203, 800000⟩, lamU := ⟨49604, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ } t_bn_p37_91 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_92 : SlimCountTreeJ := .split 4 t_bn_p37_90 t_bn_p37_91

private theorem ok_bn_p37_92 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_62 spec_bn_p37 5
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨37203, 800000⟩, lamU := ⟨49604, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_92 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨37203, 800000⟩, lamU := ⟨49604, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ }) (rBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨37203, 800000⟩, lamU := ⟨49604, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_90 ok_bn_p37_91

private def t_bn_p37_93 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))

private theorem ok_bn_p37_93 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_63 spec_bn_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨37203, 800000⟩, lamU := ⟨49604, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_93 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_94 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 125499252771345265⟩), (false, ⟨false, 122771008145881237⟩), (false, ⟨false, 122088946989515230⟩), (false, ⟨false, 121918431700423728⟩), (false, ⟨false, 121875802878150852⟩), (false, ⟨false, 121865145672582633⟩), (true, ⟨false, 24553980285915034⟩), (true, ⟨false, 12276990142957517⟩), (true, ⟨false, 11509678259022672⟩), (true, ⟨false, 11413764273530816⟩), (true, ⟨false, 11389785777157852⟩), (true, ⟨false, 11377796528971370⟩)], [(true, ⟨false, 11372240964259958⟩)], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))

private theorem ok_bn_p37_94 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_63 spec_bn_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨37203, 800000⟩, lamU := ⟨49604, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ } t_bn_p37_94 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_95 : SlimCountTreeJ := .split 4 t_bn_p37_93 t_bn_p37_94

private theorem ok_bn_p37_95 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_63 spec_bn_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨37203, 800000⟩, lamU := ⟨49604, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_95 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨37203, 800000⟩, lamU := ⟨49604, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ }) (rBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨37203, 800000⟩, lamU := ⟨49604, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_93 ok_bn_p37_94

private def t_bn_p37_96 : SlimCountTreeJ := .split 0 t_bn_p37_92 t_bn_p37_95

private theorem ok_bn_p37_96 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 800000⟩, lamU := ⟨49604, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_96 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨37203, 800000⟩, lamU := ⟨49604, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨37203, 800000⟩, lamU := ⟨49604, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_62_eq pc_bn_p37_63_eq ok_bn_p37_92 ok_bn_p37_95

private def t_bn_p37_97 : SlimCountTreeJ := .split 1 t_bn_p37_89 t_bn_p37_96

private theorem ok_bn_p37_97 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_97 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 800000⟩, lamU := ⟨37203, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 800000⟩, lamU := ⟨49604, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_89 ok_bn_p37_96

private def t_bn_p37_98 : SlimCountTreeJ := .split 3 t_bn_p37_88 t_bn_p37_97

private theorem ok_bn_p37_98 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_98 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_88 ok_bn_p37_97

private def t_bn_p37_99 : SlimCountTreeJ := .split 0 t_bn_p37_87 t_bn_p37_98

private theorem ok_bn_p37_99 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_99 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_87 ok_bn_p37_98

private def t_bn_p37_100 : SlimCountTreeJ := .split 1 t_bn_p37_84 t_bn_p37_99

private theorem ok_bn_p37_100 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨12401, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_100 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_84 ok_bn_p37_99

private def t_bn_p37_101 : SlimCountTreeJ := .split 3 t_bn_p37_29 t_bn_p37_100

private theorem ok_bn_p37_101 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨12401, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_101 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨12401, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨12401, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_29 ok_bn_p37_100

private def t_bn_p37_102 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p37_102 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_102 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_103 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 6, true⟩)))))

private theorem ok_bn_p37_103 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 800000⟩, lamU := ⟨62005, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_103 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_104 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 113549126167318949⟩), (false, ⟨false, 105105208139290986⟩), (false, ⟨false, 104577463262539238⟩), (false, ⟨false, 104313590824163364⟩), (false, ⟨false, 104181654604975427⟩), (false, ⟨false, 104115686495381458⟩), (true, ⟨false, 101327016336335547⟩), (true, ⟨false, 92883098308307584⟩), (true, ⟨false, 88661139294293603⟩), (true, ⟨false, 86550159787286612⟩), (true, ⟨false, 85494670033783117⟩), (true, ⟨false, 84966925157031369⟩), (true, ⟨false, 84834988937843432⟩), (true, ⟨false, 84802004883046447⟩)], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18153266], [0, 0, 0, 17610438], [0, 0, 0, 17067610], [0, 0, 0, 16524782], [0, 0, 0, 15981954]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13226667], [0, 0, 0, 12832560], [0, 0, 0, 12438453], [0, 0, 0, 12044347], [0, 0, 0, 11650240]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6, 8], 6, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13109653], [0, 0, 0, 12719153], [0, 0, 0, 12328654], [0, 0, 0, 11938154], [0, 0, 0, 11547655]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 95756823788480850⟩), (false, ⟨false, 79797353157067375⟩), (false, ⟨false, 77802419328140690⟩), (false, ⟨false, 77303685870909019⟩), (false, ⟨false, 77241344188755060⟩), (false, ⟨false, 77210173347678080⟩), (true, ⟨false, 112677620188863756⟩), (true, ⟨false, 104697884873157018⟩), (true, ⟨false, 100708017215303649⟩), (true, ⟨false, 100209283758071978⟩), (true, ⟨false, 99959917029456142⟩), (true, ⟨false, 99835233665148224⟩), (true, ⟨false, 99804062824071244⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 18789474], [0, 0, 0, 18251614], [0, 0, 0, 17713754], [0, 0, 0, 17175895], [0, 0, 0, 16638035]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩))))))

private theorem ok_bn_p37_104 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 800000⟩, lamU := ⟨74406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_104 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_105 : SlimCountTreeJ := .split 1 t_bn_p37_103 t_bn_p37_104

private theorem ok_bn_p37_105 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_105 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 800000⟩, lamU := ⟨62005, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 800000⟩, lamU := ⟨74406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_103 ok_bn_p37_104

private def t_bn_p37_106 : SlimCountTreeJ := .split 3 t_bn_p37_102 t_bn_p37_105

private theorem ok_bn_p37_106 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_106 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_102 ok_bn_p37_105

private def t_bn_p37_107 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p37_107 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_107 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_108 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p37_108 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 800000⟩, lamU := ⟨62005, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_108 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_109 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 99087917148021924⟩), (false, ⟨false, 82573264290018270⟩), (false, ⟨false, 82057181388205655⟩), (false, ⟨false, 81799139937299348⟩), (false, ⟨false, 81734629574572771⟩), (true, ⟨false, 114295492563423490⟩), (true, ⟨false, 106038166134421663⟩), (true, ⟨false, 103973834527171206⟩), (true, ⟨false, 102941668723545977⟩), (true, ⟨false, 102425585821733363⟩), (true, ⟨false, 102361075459006786⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 18619042], [0, 0, 0, 18086276], [0, 0, 0, 17553511], [0, 0, 0, 17020745], [0, 0, 0, 16487980]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 95931616256244933⟩), (false, ⟨false, 79943013546870777⟩), (false, ⟨false, 78943725877534892⟩), (false, ⟨false, 78444082042866949⟩), (false, ⟨false, 78381626563533456⟩), (false, ⟨false, 78350398823866709⟩), (true, ⟨false, 112619356032942396⟩), (true, ⟨false, 104625054678255318⟩), (true, ⟨false, 102626479339583548⟩), (true, ⟨false, 101627191670247663⟩), (true, ⟨false, 101127547835579721⟩), (true, ⟨false, 100877725918245750⟩), (true, ⟨false, 100752814959578764⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13551894], [0, 0, 0, 13165093], [0, 0, 0, 12778292], [0, 0, 0, 12391490], [0, 0, 0, 12004689]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 99243514113166487⟩), (false, ⟨false, 90973221270402613⟩), (false, ⟨false, 86838074849020676⟩), (false, ⟨false, 84770501638329707⟩), (false, ⟨false, 83736715032984223⟩), (false, ⟨false, 83219821730311481⟩), (false, ⟨false, 82961375078975110⟩), (false, ⟨false, 82832151753306924⟩), (false, ⟨false, 82767540090472831⟩), (true, ⟨false, 114243626908375303⟩), (true, ⟨false, 105973334065611429⟩), (true, ⟨false, 103905760854920460⟩), (true, ⟨false, 103388867552247718⟩), (true, ⟨false, 103259644226579532⟩)], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 96102107308371922⟩), (false, ⟨false, 80085089423643268⟩), (false, ⟨false, 79584557614745497⟩), (false, ⟨false, 79459424662521054⟩), (false, ⟨false, 79428141424464943⟩), (true, ⟨false, 112562525682233399⟩), (true, ⟨false, 104554016739869072⟩), (true, ⟨false, 102551889504277990⟩), (true, ⟨false, 102051357695380219⟩), (true, ⟨false, 101801091790931334⟩), (true, ⟨false, 101675958838706891⟩)], [(true, ⟨false, 101655154263398090⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 13458421], [0, 0, 0, 13075406], [0, 0, 0, 12692391], [0, 0, 0, 12309376], [0, 0, 0, 11926361]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))))

private theorem ok_bn_p37_109 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 800000⟩, lamU := ⟨74406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_109 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_110 : SlimCountTreeJ := .split 1 t_bn_p37_108 t_bn_p37_109

private theorem ok_bn_p37_110 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_110 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 800000⟩, lamU := ⟨62005, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 800000⟩, lamU := ⟨74406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_108 ok_bn_p37_109

private def t_bn_p37_111 : SlimCountTreeJ := .split 3 t_bn_p37_107 t_bn_p37_110

private theorem ok_bn_p37_111 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_111 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_107 ok_bn_p37_110

private def t_bn_p37_112 : SlimCountTreeJ := .split 0 t_bn_p37_106 t_bn_p37_111

private theorem ok_bn_p37_112 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_112 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_106 ok_bn_p37_111

private def t_bn_p37_113 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71280931403077318⟩), (false, ⟨false, 69583508786613950⟩), (false, ⟨false, 69159153132498108⟩), (false, ⟨false, 69053064218969147⟩), (true, ⟨false, 65130919565393111⟩), (true, ⟨false, 61736074332466375⟩), (true, ⟨false, 60038651716003007⟩), (true, ⟨false, 59189940407771323⟩), (true, ⟨false, 58765584753655481⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 26118960], [0, 0, 0, 25033304], [0, 0, 0, 23947648], [0, 0, 0, 22861993], [0, 0, 0, 21776337]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71419735002187826⟩), (false, ⟨false, 70570853301560051⟩), (false, ⟨false, 70146412451246164⟩), (false, ⟨false, 70040302238667692⟩), (false, ⟨false, 69987247132378456⟩), (true, ⟨false, 64992115966282604⟩), (true, ⟨false, 61596589163771507⟩), (true, ⟨false, 59898825762515958⟩), (true, ⟨false, 59474384912202071⟩), (true, ⟨false, 59447857359057453⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18832509], [0, 0, 0, 18051510], [0, 0, 0, 17270511], [0, 0, 0, 16489511], [0, 0, 0, 15708512]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p37_113 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_113 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_114 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 29313621], [0, 0, 0, 28544815], [0, 0, 0, 27776010], [0, 0, 0, 27007205], [0, 0, 0, 26238399]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 110051981335349023⟩), (false, ⟨false, 102097895513198625⟩), (false, ⟨false, 101600765149314225⟩), (false, ⟨false, 101476482558343125⟩), (true, ⟨false, 95449029865804770⟩), (true, ⟨false, 79540858221503975⟩), (true, ⟨false, 79043727857619575⟩), (true, ⟨false, 78919445266648475⟩), (true, ⟨false, 78857303971162925⟩)], [(false, ⟨false, 101455273200167148⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20579127], [0, 0, 0, 20041267], [0, 0, 0, 19503408], [0, 0, 0, 18965548], [0, 0, 0, 18427688]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 110079542256048792⟩), (false, ⟨false, 106105944460061064⟩), (false, ⟨false, 104119145562067200⟩), (false, ⟨false, 103125746113070268⟩), (false, ⟨false, 102629046388571802⟩), (false, ⟨false, 102380696526322569⟩), (false, ⟨false, 102256521595197952⟩), (false, ⟨false, 102194434129635644⟩), (true, ⟨false, 95366347103705464⟩), (true, ⟨false, 79471955919754553⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20862058], [0, 0, 0, 19776403], [0, 0, 0, 18690747], [0, 0, 0, 17605091], [0, 0, 0, 16519435]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20742508], [0, 0, 0, 19666789], [0, 0, 0, 18591070], [0, 0, 0, 17515351], [0, 0, 0, 16439631]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p37_114 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_114 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_115 : SlimCountTreeJ := .split 3 t_bn_p37_113 t_bn_p37_114

private theorem ok_bn_p37_115 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_115 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_113 ok_bn_p37_114

private def t_bn_p37_116 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 0 .leafJointInward (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61815064898632726⟩), (false, ⟨false, 58485726660031001⟩), (false, ⟨false, 56821057540730139⟩), (false, ⟨false, 55988722981079708⟩), (false, ⟨false, 55572555701254492⟩), (false, ⟨false, 55364472061341884⟩), (true, ⟨false, 74596786069837703⟩), (true, ⟨false, 71267447831235978⟩), (true, ⟨false, 69602778711935116⟩), (true, ⟨false, 69394695072022508⟩), (true, ⟨false, 69368684617033432⟩)], [], .fast⟩, [], [6], 3, true⟩))) .leafJointInward)))

private theorem ok_bn_p37_116 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_116 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_117 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14946942], [0, 0, 0, 14552835], [0, 0, 0, 14158729], [0, 0, 0, 13764622], [0, 0, 0, 13370515]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18416054], [0, 0, 0, 17873226], [0, 0, 0, 17330398], [0, 0, 0, 16787570], [0, 0, 0, 16244742]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14861226], [0, 0, 0, 14470727], [0, 0, 0, 14080227], [0, 0, 0, 13689727], [0, 0, 0, 13299228]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18317865], [0, 0, 0, 17780005], [0, 0, 0, 17242145], [0, 0, 0, 16704286], [0, 0, 0, 16166426]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupled 12 ⟨[4866303, 0, 0], [4722554, 0, 0], [4578805, 0, 0], [4435056, 0, 0], [4291307, 0, 0]⟩)⟩, [], [6], 4, true⟩))))) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 61815064898632726⟩), (false, ⟨false, 58485726660031001⟩), (false, ⟨false, 56821057540730139⟩), (false, ⟨false, 55988722981079708⟩), (false, ⟨false, 55572555701254492⟩), (false, ⟨false, 55364472061341884⟩), (true, ⟨false, 74596786069837703⟩), (true, ⟨false, 71267447831235978⟩), (true, ⟨false, 69602778711935116⟩), (true, ⟨false, 69394695072022508⟩), (true, ⟨false, 69368684617033432⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15600985], [0, 0, 0, 14819986], [0, 0, 0, 14038987], [0, 0, 0, 13257988], [0, 0, 0, 12476989]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p37_117 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_117 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_118 : SlimCountTreeJ := .split 3 t_bn_p37_116 t_bn_p37_117

private theorem ok_bn_p37_118 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_118 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_116 ok_bn_p37_117

private def t_bn_p37_119 : SlimCountTreeJ := .split 2 t_bn_p37_115 t_bn_p37_118

private theorem ok_bn_p37_119 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_119 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_115 ok_bn_p37_118

private def t_bn_p37_120 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71557865875801690⟩), (false, ⟨false, 71133363435333130⟩), (false, ⟨false, 70921112215098850⟩), (false, ⟨false, 70894580812569565⟩), (true, ⟨false, 64853985092668739⟩), (true, ⟨false, 61457965568920262⟩), (true, ⟨false, 60608960687983142⟩), (true, ⟨false, 60184458247514582⟩), (true, ⟨false, 60078332637397442⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18696944], [0, 0, 0, 17923341], [0, 0, 0, 17149739], [0, 0, 0, 16376137], [0, 0, 0, 15602535]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 98866016493256480⟩), (false, ⟨false, 85280713529457395⟩), (false, ⟨false, 78488062047557852⟩), (false, ⟨false, 75091736306608081⟩), (false, ⟨false, 73393573436133195⟩), (false, ⟨false, 72544492000895752⟩), (false, ⟨false, 72119951283277031⟩), (false, ⟨false, 71907680924467670⟩), (false, ⟨false, 71801545745062990⟩), (false, ⟨false, 71775011950211820⟩), (true, ⟨false, 64716440402812120⟩), (true, ⟨false, 61320114661862348⟩), (true, ⟨false, 60895573944243626⟩), (true, ⟨false, 60683303585434265⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18556188], [0, 0, 0, 17790158], [0, 0, 0, 17024128], [0, 0, 0, 16258098], [0, 0, 0, 15492068]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p37_120 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_120 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_121 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20454212], [0, 0, 0, 19921446], [0, 0, 0, 19388681], [0, 0, 0, 18855915], [0, 0, 0, 18323149]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 110107610808353387⟩), (false, ⟨false, 106137521581403733⟩), (false, ⟨false, 104152476967928906⟩), (false, ⟨false, 103159954661191493⟩), (false, ⟨false, 102911824084507139⟩), (true, ⟨false, 95282141446791681⟩), (true, ⟨false, 87341962992892374⟩), (true, ⟨false, 83371873765942720⟩), (true, ⟨false, 81386829152467893⟩), (true, ⟨false, 80394306845730480⟩), (true, ⟨false, 80146176269046126⟩), (true, ⟨false, 80084143624875037⟩), (true, ⟨false, 80053127302789493⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 110136197611223013⟩), (false, ⟨false, 106169681734632062⟩), (false, ⟨false, 104186423796336587⟩), (false, ⟨false, 103690609311762718⟩), (false, ⟨false, 103566655690619250⟩), (true, ⟨false, 95196381038182803⟩), (true, ⟨false, 87263349285000902⟩), (true, ⟨false, 83296833408409952⟩), (true, ⟨false, 81313575470114477⟩), (true, ⟨false, 80817760985540608⟩), (true, ⟨false, 80693807364397140⟩), (true, ⟨false, 80631830553825406⟩), (true, ⟨false, 80600842148539539⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20616253], [0, 0, 0, 19550722], [0, 0, 0, 18485191], [0, 0, 0, 17419660], [0, 0, 0, 16354129]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20483457], [0, 0, 0, 19428356], [0, 0, 0, 18373254], [0, 0, 0, 17318153], [0, 0, 0, 16263051]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p37_121 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_121 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_122 : SlimCountTreeJ := .split 3 t_bn_p37_120 t_bn_p37_121

private theorem ok_bn_p37_122 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_122 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_120 ok_bn_p37_121

private def t_bn_p37_123 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61993641145498615⟩), (false, ⟨false, 58657212120649515⟩), (false, ⟨false, 56988997608224965⟩), (false, ⟨false, 56571943980118827⟩), (false, ⟨false, 56519812276605559⟩), (true, ⟨false, 74418209822971815⟩), (true, ⟨false, 71081780798122715⟩), (true, ⟨false, 70247673541910440⟩)], [], .fast⟩, [], [6], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62169246614234925⟩), (false, ⟨false, 58825987410547178⟩), (false, ⟨false, 57990172609625241⟩), (false, ⟨false, 57781218909394757⟩), (false, ⟨false, 57676742059279515⟩), (false, ⟨false, 57624503634221894⟩), (true, ⟨false, 74242604354235505⟩), (true, ⟨false, 72570974752391631⟩), (true, ⟨false, 71735159951469694⟩), (true, ⟨false, 71317252551008726⟩), (true, ⟨false, 71108298850778242⟩), (true, ⟨false, 71056060425720621⟩)], [], .fast⟩, [], [6], 3, true⟩))) .leafJointInward)))

private theorem ok_bn_p37_123 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_123 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_124 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14770687], [0, 0, 0, 14383886], [0, 0, 0, 13997085], [0, 0, 0, 13610284], [0, 0, 0, 13223483]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18213536], [0, 0, 0, 17680770], [0, 0, 0, 17148005], [0, 0, 0, 16615239], [0, 0, 0, 16082474]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18103922], [0, 0, 0, 17571157], [0, 0, 0, 17038391], [0, 0, 0, 16505626], [0, 0, 0, 15972860]⟩) (.active ⟨[14678008, 0, 0, 0], [14145243, 0, 0, 0], [13612477, 0, 0, 0], [13079712, 0, 0, 0], [12546946, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14675443], [0, 0, 0, 14292428], [0, 0, 0, 13909413], [0, 0, 0, 13526398], [0, 0, 0, 13143383]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18103210], [0, 0, 0, 17575659], [0, 0, 0, 17048109], [0, 0, 0, 16520558], [0, 0, 0, 15993007]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17993832], [0, 0, 0, 17466281], [0, 0, 0, 16938731], [0, 0, 0, 16411180], [0, 0, 0, 15883629]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 61993641145498615⟩), (false, ⟨false, 58657212120649515⟩), (false, ⟨false, 56988997608224965⟩), (false, ⟨false, 56571943980118827⟩), (false, ⟨false, 56519812276605559⟩), (true, ⟨false, 74418209822971815⟩), (true, ⟨false, 71081780798122715⟩), (true, ⟨false, 70247673541910440⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15493358], [0, 0, 0, 14719756], [0, 0, 0, 13946153], [0, 0, 0, 13172551], [0, 0, 0, 12398949]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 62169246614234925⟩), (false, ⟨false, 58825987410547178⟩), (false, ⟨false, 57990172609625241⟩), (false, ⟨false, 57781218909394757⟩), (false, ⟨false, 57676742059279515⟩), (false, ⟨false, 57624503634221894⟩), (true, ⟨false, 74242604354235505⟩), (true, ⟨false, 72570974752391631⟩), (true, ⟨false, 71735159951469694⟩), (true, ⟨false, 71317252551008726⟩), (true, ⟨false, 71108298850778242⟩), (true, ⟨false, 71056060425720621⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15381798], [0, 0, 0, 14615768], [0, 0, 0, 13849738], [0, 0, 0, 13083708], [0, 0, 0, 12317678]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p37_124 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_124 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_125 : SlimCountTreeJ := .split 3 t_bn_p37_123 t_bn_p37_124

private theorem ok_bn_p37_125 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_125 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_123 ok_bn_p37_124

private def t_bn_p37_126 : SlimCountTreeJ := .split 2 t_bn_p37_122 t_bn_p37_125

private theorem ok_bn_p37_126 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_126 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_122 ok_bn_p37_125

private def t_bn_p37_127 : SlimCountTreeJ := .split 0 t_bn_p37_119 t_bn_p37_126

private theorem ok_bn_p37_127 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_127 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_119 ok_bn_p37_126

private def t_bn_p37_128 : SlimCountTreeJ := .split 1 t_bn_p37_112 t_bn_p37_127

private theorem ok_bn_p37_128 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 200000⟩, lamU := ⟨24802, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_128 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_112 ok_bn_p37_127

private def t_bn_p37_129 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 105179601086651977⟩), (false, ⟨false, 87649667572209981⟩), (false, ⟨false, 87101857149883668⟩), (false, ⟨false, 87033380847092879⟩), (true, ⟨false, 117721404906026991⟩), (true, ⟨false, 108956438148805993⟩), (true, ⟨false, 104573954770195494⟩), (true, ⟨false, 104300049559032337⟩), (true, ⟨false, 104163096953450759⟩), (true, ⟨false, 104128858802055364⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16609189], [0, 0, 0, 15523533], [0, 0, 0, 14437877], [0, 0, 0, 13352221], [0, 0, 0, 12266565]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 105311004473476935⟩), (false, ⟨false, 96535087434020523⟩), (false, ⟨false, 92147128914292317⟩), (false, ⟨false, 89953149654428214⟩), (false, ⟨false, 88856160024496163⟩), (false, ⟨false, 88307665209530137⟩), (false, ⟨false, 88170541505788630⟩), (false, ⟨false, 88101979653917877⟩), (true, ⟨false, 117677603777085338⟩), (true, ⟨false, 108901686737628926⟩), (true, ⟨false, 106707707477764823⟩), (true, ⟨false, 105610717847832771⟩), (true, ⟨false, 105336470440349758⟩), (true, ⟨false, 105199346736608251⟩), (true, ⟨false, 105130784884737498⟩), (true, ⟨false, 105096503958802121⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16512391], [0, 0, 0, 15436672], [0, 0, 0, 14360952], [0, 0, 0, 13285233], [0, 0, 0, 12209514]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 98793742583528646⟩), (false, ⟨false, 82328118819607205⟩), (false, ⟨false, 80269915849117024⟩), (false, ⟨false, 80141278163461387⟩), (false, ⟨false, 80076959320633569⟩), (false, ⟨false, 80044799899219660⟩), (true, ⟨false, 114393550751587916⟩), (true, ⟨false, 106160738869627195⟩), (true, ⟨false, 102044332928646835⟩), (true, ⟨false, 101015231443401745⟩), (true, ⟨false, 100950912600573926⟩), (true, ⟨false, 100918753179160017⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16704681], [0, 0, 0, 15619026], [0, 0, 0, 14533370], [0, 0, 0, 13447714], [0, 0, 0, 12362058]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 98956692072948389⟩), (false, ⟨false, 82463910060790324⟩), (false, ⟨false, 81433111185030444⟩), (false, ⟨false, 81175411466090474⟩), (true, ⟨false, 114339234255114669⟩), (true, ⟨false, 106092843249035636⟩), (true, ⟨false, 101969647745996120⟩), (true, ⟨false, 101905222816261127⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 12056856], [0, 0, 0, 11275857], [0, 0, 0, 10494858], [0, 0, 0, 9713858], [0, 0, 0, 8932859]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p37_129 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_129 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_130 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p37_130 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_130 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_131 : SlimCountTreeJ := .split 3 t_bn_p37_129 t_bn_p37_130

private theorem ok_bn_p37_131 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_131 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_129 ok_bn_p37_130

private def t_bn_p37_132 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22230502], [0, 0, 0, 21475947], [0, 0, 0, 20721393], [0, 0, 0, 19966839], [0, 0, 0, 19212285]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15759668], [0, 0, 0, 15226902], [0, 0, 0, 14694137], [0, 0, 0, 14161371], [0, 0, 0, 13628606]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13588262], [0, 0, 0, 13055497], [0, 0, 0, 12522731], [0, 0, 0, 11989966], [0, 0, 0, 11457200]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15672638], [0, 0, 0, 15145087], [0, 0, 0, 14617537], [0, 0, 0, 14089986], [0, 0, 0, 13562435]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13522487], [0, 0, 0, 12994936], [0, 0, 0, 12467385], [0, 0, 0, 11939835], [0, 0, 0, 11412284]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p37_132 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 800000⟩, lamU := ⟨62005, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_132 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_133 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99115594316370283⟩), (false, ⟨false, 82596328596975236⟩), (false, ⟨false, 82338215070109688⟩), (false, ⟨false, 82273686688393301⟩), (true, ⟨false, 114286266840640704⟩), (true, ⟨false, 106026633980943180⟩), (true, ⟨false, 103961725766018799⟩), (true, ⟨false, 102929271658556608⟩), (true, ⟨false, 102864743276840221⟩), (true, ⟨false, 102832479085982027⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 11982362], [0, 0, 0, 11208760], [0, 0, 0, 10435158], [0, 0, 0, 9661555], [0, 0, 0, 8887953]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15735412], [0, 0, 0, 15207861], [0, 0, 0, 14680311], [0, 0, 0, 14152760], [0, 0, 0, 13625209]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15798160], [0, 0, 0, 15270609], [0, 0, 0, 14743058], [0, 0, 0, 14215508], [0, 0, 0, 13687957]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13648009], [0, 0, 0, 13120458], [0, 0, 0, 12592907], [0, 0, 0, 12065356], [0, 0, 0, 11537806]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))))

private theorem ok_bn_p37_133 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 800000⟩, lamU := ⟨74406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_133 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_134 : SlimCountTreeJ := .split 1 t_bn_p37_132 t_bn_p37_133

private theorem ok_bn_p37_134 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_134 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 800000⟩, lamU := ⟨62005, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 800000⟩, lamU := ⟨74406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_132 ok_bn_p37_133

private def t_bn_p37_135 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p37_135 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_135 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_136 : SlimCountTreeJ := .split 3 t_bn_p37_134 t_bn_p37_135

private theorem ok_bn_p37_136 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_136 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_134 ok_bn_p37_135

private def t_bn_p37_137 : SlimCountTreeJ := .split 0 t_bn_p37_131 t_bn_p37_136

private theorem ok_bn_p37_137 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_137 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_131 ok_bn_p37_136

private def t_bn_p37_138 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 106549740145415210⟩), (false, ⟨false, 99084212439651405⟩), (false, ⟨false, 98850914698846286⟩), (false, ⟨false, 98734265828443726⟩), (true, ⟨false, 89586332469165657⟩), (true, ⟨false, 74655277057638047⟩), (true, ⟨false, 73722086094417571⟩), (true, ⟨false, 73255490612807333⟩), (true, ⟨false, 73022192872002214⟩), (true, ⟨false, 72993030654401574⟩)], [(false, ⟨false, 98714302240027662⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 106581714766855391⟩), (false, ⟨false, 102852947741653511⟩), (false, ⟨false, 100988564229052571⟩), (false, ⟨false, 100056372472752101⟩), (false, ⟨false, 99590276594601866⟩), (false, ⟨false, 99473752625064307⟩), (false, ⟨false, 99444621632679917⟩), (true, ⟨false, 89490408604845116⟩), (true, ⟨false, 74575340504037596⟩), (true, ⟨false, 73643148747737126⟩), (true, ⟨false, 73584886762968346⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 937024], [0, 0, 0, 2090315], [0, 0, 0, 3243606], [0, 0, 0, 4396897], [0, 0, 0, 5550188]⟩) (.active ⟨[0, 0, 0, 2478574], [0, 0, 0, 1325283], [0, 0, 0, 171992], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p37_138 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_138 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_139 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10137794], [0, 0, 0, 9743687], [0, 0, 0, 9349581], [0, 0, 0, 8955474], [0, 0, 0, 8561367]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.slim (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 92624273560538908⟩), (false, ⟨false, 77186894633782423⟩), (false, ⟨false, 75257222267937862⟩), (false, ⟨false, 74774804176476722⟩), (false, ⟨false, 74533595130746152⟩), (false, ⟨false, 74412990607880867⟩), (true, ⟨false, 110993566770437644⟩), (true, ⟨false, 103274877307059401⟩), (true, ⟨false, 99415532575370280⟩), (true, ⟨false, 98933114483909139⟩), (true, ⟨false, 98691905438178569⟩), (true, ⟨false, 98661754307462247⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14550178], [0, 0, 0, 14012318], [0, 0, 0, 13474458], [0, 0, 0, 12936599], [0, 0, 0, 12398739]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩)))) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16312057], [0, 0, 0, 15236337], [0, 0, 0, 14160618], [0, 0, 0, 13084899], [0, 0, 0, 12009179]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11793167], [0, 0, 0, 10713838], [0, 0, 0, 9634509], [0, 0, 0, 8555180], [0, 0, 0, 7475851]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8655289], [0, 0, 0, 7871670], [0, 0, 0, 7088050], [0, 0, 0, 6304430], [0, 0, 0, 5520810]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [24486, 0, 0, 0], [861804, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p37_139 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_139 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_140 : SlimCountTreeJ := .split 2 t_bn_p37_138 t_bn_p37_139

private theorem ok_bn_p37_140 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_140 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_138 ok_bn_p37_139

private def t_bn_p37_141 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 106604120154821116⟩), (false, ⟨false, 102878153803114951⟩), (false, ⟨false, 101946662215188410⟩), (false, ⟨false, 101480916421225139⟩), (false, ⟨false, 101364479972734321⟩), (true, ⟨false, 89423192440947942⟩), (true, ⟨false, 81971259737535613⟩), (true, ⟨false, 78245293385829449⟩), (true, ⟨false, 76382310209976367⟩), (true, ⟨false, 75450818622049826⟩), (true, ⟨false, 75334382173559008⟩)], [], (.coupledZero 12)⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 6, true⟩))))

private theorem ok_bn_p37_141 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_141 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_142 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22777554], [0, 0, 0, 22023000], [0, 0, 0, 21268446], [0, 0, 0, 20513892], [0, 0, 0, 19759338]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 92813469597093864⟩), (false, ⟨false, 77344557997578220⟩), (false, ⟨false, 76377751022608492⟩), (false, ⟨false, 75894347535123628⟩), (false, ⟨false, 75652645791381196⟩), (false, ⟨false, 75592220355445588⟩), (false, ⟨false, 75562007637477784⟩), (true, ⟨false, 110930501424919325⟩), (true, ⟨false, 103196045625161503⟩), (true, ⟨false, 101262431675222047⟩), (true, ⟨false, 100295624700252319⟩), (true, ⟨false, 99812221212767455⟩), (true, ⟨false, 99691370340896239⟩), (true, ⟨false, 99630944904960631⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 10502947], [0, 0, 0, 10116146], [0, 0, 0, 9729345], [0, 0, 0, 9342544], [0, 0, 0, 8955742]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15993007], [0, 0, 0, 15465457], [0, 0, 0, 14937906], [0, 0, 0, 14410355], [0, 0, 0, 13882804]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 92998024747306463⟩), (false, ⟨false, 77498353956088719⟩), (false, ⟨false, 77013989243863164⟩), (false, ⟨false, 76771806887750387⟩), (false, ⟨false, 76650715709693998⟩), (true, ⟨false, 110868983041515126⟩), (true, ⟨false, 103119147645906254⟩), (true, ⟨false, 101181688797004036⟩), (true, ⟨false, 100697324084778481⟩), (true, ⟨false, 100576232906722092⟩), (true, ⟨false, 100545960112207995⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 10439142], [0, 0, 0, 10056127], [0, 0, 0, 9673112], [0, 0, 0, 9290097], [0, 0, 0, 8907082]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16226799], [0, 0, 0, 15161268], [0, 0, 0, 14095737], [0, 0, 0, 13030206], [0, 0, 0, 11964675]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16135997], [0, 0, 0, 15080896], [0, 0, 0, 14025795], [0, 0, 0, 12970693], [0, 0, 0, 11915592]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8495831], [0, 0, 0, 7727264], [0, 0, 0, 6958697], [0, 0, 0, 6190131], [0, 0, 0, 5421564]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8587113], [0, 0, 0, 7818546], [0, 0, 0, 7049980], [0, 0, 0, 6281413], [0, 0, 0, 5512847]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p37_142 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_142 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_143 : SlimCountTreeJ := .split 2 t_bn_p37_141 t_bn_p37_142

private theorem ok_bn_p37_143 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_143 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_141 ok_bn_p37_142

private def t_bn_p37_144 : SlimCountTreeJ := .split 0 t_bn_p37_140 t_bn_p37_143

private theorem ok_bn_p37_144 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_144 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_140 ok_bn_p37_143

private def t_bn_p37_145 : SlimCountTreeJ := .split 1 t_bn_p37_137 t_bn_p37_144

private theorem ok_bn_p37_145 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 200000⟩, lamU := ⟨24802, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_145 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_137 ok_bn_p37_144

private def t_bn_p37_146 : SlimCountTreeJ := .split 3 t_bn_p37_128 t_bn_p37_145

private theorem ok_bn_p37_146 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 200000⟩, lamU := ⟨24802, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_146 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 200000⟩, lamU := ⟨24802, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 200000⟩, lamU := ⟨24802, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_128 ok_bn_p37_145

private def t_bn_p37_147 : SlimCountTreeJ := .split 1 t_bn_p37_101 t_bn_p37_146

private theorem ok_bn_p37_147 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_147 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨12401, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 200000⟩, lamU := ⟨24802, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_101 ok_bn_p37_146

private def t_bn_p37_148 : SlimCountTreeJ := .split 3 t_bn_p37_28 t_bn_p37_147

private theorem ok_bn_p37_148 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_148 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_28 ok_bn_p37_147

private def t_bn_p37_149 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p37_149 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_149 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_150 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p37_150 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_150 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_151 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p37_151 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_151 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_152 : SlimCountTreeJ := .split 0 t_bn_p37_150 t_bn_p37_151

private theorem ok_bn_p37_152 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_152 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_150 ok_bn_p37_151

private def t_bn_p37_153 : SlimCountTreeJ := .split 1 t_bn_p37_149 t_bn_p37_152

private theorem ok_bn_p37_153 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_153 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_149 ok_bn_p37_152

private def t_bn_p37_154 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p37_154 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_154 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_155 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79955545471917803⟩), (false, ⟨false, 79557109285659424⟩), (false, ⟨false, 79532207024018275⟩), (true, ⟨false, 50999831841072441⟩), (true, ⟨false, 44624852860938385⟩), (true, ⟨false, 41437363370871357⟩), (true, ⟨false, 40640490998354600⟩), (true, ⟨false, 40540881951790005⟩), (true, ⟨false, 40491077428507707⟩), (true, ⟨false, 40466175166866558⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 105509970580116178⟩), (false, ⟨false, 92787267213679145⟩), (false, ⟨false, 86425915530460628⟩), (false, ⟨false, 83245239688851370⟩), (false, ⟨false, 81654901768046741⟩), (false, ⟨false, 80859732807644426⟩), (false, ⟨false, 80462148327443269⟩), (false, ⟨false, 80263356087342690⟩), (false, ⟨false, 80213658027317545⟩), (false, ⟨false, 80188808997304973⟩), (true, ⟨false, 50890813465748133⟩), (true, ⟨false, 44529461782529616⟩), (true, ⟨false, 41348785940920357⟩), (true, ⟨false, 40951201460719199⟩), (true, ⟨false, 40901503400694054⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p37_155 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨99208, 800000⟩, lamU := ⟨111609, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_155 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_156 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 78967811013660197⟩), (false, ⟨false, 76059617723419580⟩), (false, ⟨false, 74605521078299272⟩), (false, ⟨false, 73878472755739118⟩), (false, ⟨false, 73833032235579108⟩), (false, ⟨false, 73810311975499103⟩), (true, ⟨false, 46531092643849862⟩), (true, ⟨false, 34898319482887396⟩), (true, ⟨false, 31990126192646779⟩), (true, ⟨false, 31944685672486769⟩), (true, ⟨false, 31921965412406764⟩)], [(false, ⟨false, 73800211000497714⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79089779971359194⟩), (false, ⟨false, 76189209740974764⟩), (false, ⟨false, 74738924625782549⟩), (false, ⟨false, 74557638986383522⟩), (false, ⟨false, 74466996166684008⟩), (false, ⟨false, 74444335461759129⟩), (true, ⟨false, 46409123686150865⟩), (true, ⟨false, 34806842764613148⟩), (true, ⟨false, 33356557649420933⟩), (true, ⟨false, 32631415091824826⟩), (true, ⟨false, 32450129452425799⟩), (true, ⟨false, 32359486632726285⟩), (true, ⟨false, 32314165222876528⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65716979333103755⟩), (false, ⟨false, 55037109216670022⟩), (false, ⟨false, 52367141687561588⟩), (false, ⟨false, 51699649805284479⟩), (false, ⟨false, 51365903864145925⟩), (false, ⟨false, 51282467378861286⟩), (false, ⟨false, 51240749136218967⟩), (false, ⟨false, 51219890014897807⟩), (true, ⟨false, 57053687496666212⟩), (true, ⟨false, 46373817380232479⟩), (true, ⟨false, 41033882322015612⟩), (true, ⟨false, 39698898557461395⟩), (true, ⟨false, 39365152616322841⟩), (true, ⟨false, 39198279645753564⟩), (true, ⟨false, 39114843160468925⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 15376418], [0, 0, 0, 15086094], [0, 0, 0, 14795771], [0, 0, 0, 14505448], [0, 0, 0, 14215125]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩))))))

private theorem ok_bn_p37_156 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨111609, 800000⟩, lamU := ⟨124010, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_156 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_157 : SlimCountTreeJ := .split 1 t_bn_p37_155 t_bn_p37_156

private theorem ok_bn_p37_157 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_157 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨99208, 800000⟩, lamU := ⟨111609, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨111609, 800000⟩, lamU := ⟨124010, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_155 ok_bn_p37_156

private def t_bn_p37_158 : SlimCountTreeJ := .split 3 t_bn_p37_154 t_bn_p37_157

private theorem ok_bn_p37_158 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_158 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_154 ok_bn_p37_157

private def t_bn_p37_159 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_159 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_159 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_160 : SlimCountTreeJ := .split 2 t_bn_p37_158 t_bn_p37_159

private theorem ok_bn_p37_160 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_160 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_158 ok_bn_p37_159

private def t_bn_p37_161 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p37_161 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_161 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_162 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 105565477936182865⟩), (false, ⟨false, 92870528247779175⟩), (false, ⟨false, 86523053403577330⟩), (false, ⟨false, 83349315981476408⟩), (false, ⟨false, 81762447270425947⟩), (false, ⟨false, 80969012914900716⟩), (false, ⟨false, 80869833620460062⟩), (false, ⟨false, 80820243973239735⟩), (false, ⟨false, 80795449149629571⟩), (true, ⟨false, 50779798753614758⟩), (true, ⟨false, 44432323909412913⟩), (true, ⟨false, 42845455198362451⟩), (true, ⟨false, 42052020842837220⟩), (true, ⟨false, 41655303665074605⟩), (true, ⟨false, 41456945076193297⟩), (true, ⟨false, 41357765781752643⟩), (true, ⟨false, 41308176134532316⟩), (true, ⟨false, 41283381310922153⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 105622004254742473⟩), (false, ⟨false, 92955317725618587⟩), (false, ⟨false, 86621974461056644⟩), (false, ⟨false, 83455302828775673⟩), (false, ⟨false, 81871967012635187⟩), (false, ⟨false, 81476133058600065⟩), (false, ⟨false, 81377174570091284⟩), (true, ⟨false, 50666746116495543⟩), (true, ⟨false, 44333402851933600⟩), (true, ⟨false, 42750067035793114⟩), (true, ⟨false, 41958399127722871⟩), (true, ⟨false, 41760482150705310⟩), (true, ⟨false, 41661523662196529⟩), (true, ⟨false, 41636784040069334⟩)], [(false, ⟨false, 81364539001368116⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p37_162 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨99208, 800000⟩, lamU := ⟨111609, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_162 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_163 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79213976019636955⟩), (false, ⟨false, 76321168042269886⟩), (false, ⟨false, 75597966047928118⟩), (false, ⟨false, 75236365050757234⟩), (false, ⟨false, 75055564552171792⟩), (false, ⟨false, 75032964489848611⟩), (true, ⟨false, 46284927637873104⟩), (true, ⟨false, 34713695728404828⟩), (true, ⟨false, 33267291739721293⟩), (true, ⟨false, 32905690742550409⟩), (true, ⟨false, 32724890243964967⟩), (true, ⟨false, 32679690119318606⟩), (true, ⟨false, 32657090056995426⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 6, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 65867222354947819⟩), (false, ⟨false, 55200369130185291⟩), (false, ⟨false, 52533655823994659⟩), (false, ⟨false, 51866977497447001⟩), (false, ⟨false, 51533638334173172⟩), (false, ⟨false, 51366968752536257⟩), (false, ⟨false, 51325301357127028⟩), (false, ⟨false, 51304467659422414⟩), (true, ⟨false, 56903444474822147⟩), (true, ⟨false, 46236591250059619⟩), (true, ⟨false, 40903164637678355⟩), (true, ⟨false, 39569807984583039⟩), (true, ⟨false, 39236468821309210⟩), (true, ⟨false, 39069799239672295⟩), (true, ⟨false, 38986464448853838⟩), (true, ⟨false, 38965630751149223⟩)], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65959932322909443⟩), (false, ⟨false, 55292014106373661⟩), (false, ⟨false, 52625034552239715⟩), (false, ⟨false, 51958289663706228⟩), (false, ⟨false, 51791603441572856⟩), (true, ⟨false, 56810734506860523⟩), (true, ⟨false, 46142816290324741⟩), (true, ⟨false, 40808857182056850⟩), (true, ⟨false, 39475367404989877⟩), (true, ⟨false, 39308681182856505⟩), (true, ⟨false, 39267009627323162⟩)], [], .fast⟩, [], [4], 4, true⟩))))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79340445458916832⟩), (false, ⟨false, 76455541821504755⟩), (false, ⟨false, 75734315912151735⟩), (false, ⟨false, 75644162673482607⟩), (false, ⟨false, 75599086054148043⟩), (true, ⟨false, 46158458198593227⟩), (true, ⟨false, 34618843648944920⟩), (true, ⟨false, 33176391830238881⟩), (true, ⟨false, 32996085352900626⟩), (true, ⟨false, 32973547043233344⟩)], [(false, ⟨false, 75588730317137831⟩)], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 66052453269800273⟩), (false, ⟨false, 55383719131440296⟩), (false, ⟨false, 52716535596850301⟩), (false, ⟨false, 52383137655026551⟩), (false, ⟨false, 52299788169570613⟩), (false, ⟨false, 52258113426842644⟩), (true, ⟨false, 56718213559969694⟩), (true, ⟨false, 46049479421609717⟩), (true, ⟨false, 40715112352429728⟩), (true, ⟨false, 40048316468782229⟩), (true, ⟨false, 39714918526958480⟩), (true, ⟨false, 39548219556046605⟩)], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66144799304142233⟩), (false, ⟨false, 55475496895418993⟩), (false, ⟨false, 52808171293238183⟩), (false, ⟨false, 52724817368170032⟩), (true, ⟨false, 56625867525627734⟩), (true, ⟨false, 45956565116904494⟩), (true, ⟨false, 40621913912542874⟩), (true, ⟨false, 39955082511997671⟩), (true, ⟨false, 39871728586929520⟩), (true, ⟨false, 39830051624395445⟩)], [], .fast⟩, [], [4], 4, true⟩)))))))

private theorem ok_bn_p37_163 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨111609, 800000⟩, lamU := ⟨124010, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_163 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_164 : SlimCountTreeJ := .split 1 t_bn_p37_162 t_bn_p37_163

private theorem ok_bn_p37_164 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_164 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨99208, 800000⟩, lamU := ⟨111609, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨111609, 800000⟩, lamU := ⟨124010, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_162 ok_bn_p37_163

private def t_bn_p37_165 : SlimCountTreeJ := .split 3 t_bn_p37_161 t_bn_p37_164

private theorem ok_bn_p37_165 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_165 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_161 ok_bn_p37_164

private def t_bn_p37_166 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)) .leafJointInward))

private theorem ok_bn_p37_166 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_166 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_167 : SlimCountTreeJ := .split 2 t_bn_p37_165 t_bn_p37_166

private theorem ok_bn_p37_167 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_167 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_165 ok_bn_p37_166

private def t_bn_p37_168 : SlimCountTreeJ := .split 0 t_bn_p37_160 t_bn_p37_167

private theorem ok_bn_p37_168 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_168 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_160 ok_bn_p37_167

private def t_bn_p37_169 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 76948888759261025⟩), (false, ⟨false, 67539621862438859⟩), (false, ⟨false, 62834988414027776⟩), (false, ⟨false, 61658830051925005⟩), (false, ⟨false, 61070750870873619⟩), (false, ⟨false, 60776711280347926⟩), (false, ⟨false, 60703201382716503⟩), (true, ⟨false, 37637067587288664⟩), (true, ⟨false, 18818533793644332⟩), (true, ⟨false, 16466217069438790⟩), (true, ⟨false, 15878137888387404⟩), (true, ⟨false, 15584098297861711⟩), (true, ⟨false, 15437078502598865⟩), (true, ⟨false, 15363568604967442⟩)], [(false, ⟨false, 60692756372847975⟩), (false, ⟨false, 60687533867913711⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 19240126], [0, 0, 0, 18654116], [0, 0, 0, 18068106], [0, 0, 0, 17482096], [0, 0, 0, 16896086]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 77096337426337264⟩), (false, ⟨false, 67723932696284157⟩), (false, ⟨false, 63037730331257604⟩), (false, ⟨false, 61866179740000965⟩), (false, ⟨false, 61573292092186805⟩), (false, ⟨false, 61426848268279725⟩), (false, ⟨false, 61353626356326185⟩), (false, ⟨false, 61335320878337800⟩), (true, ⟨false, 37489618920212425⟩), (true, ⟨false, 18744809460106212⟩), (true, ⟨false, 16401708277592935⟩), (true, ⟨false, 15815932981964616⟩), (true, ⟨false, 15669489158057536⟩)], [(false, ⟨false, 61330016043774271⟩), (false, ⟨false, 61324712504336368⟩)], .fast⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77096337426337264⟩), (false, ⟨false, 67723932696284157⟩), (false, ⟨false, 63037730331257604⟩), (false, ⟨false, 61866179740000965⟩), (false, ⟨false, 61573292092186805⟩), (false, ⟨false, 61426848268279725⟩), (false, ⟨false, 61353626356326185⟩), (false, ⟨false, 61335320878337800⟩), (true, ⟨false, 37489618920212425⟩), (true, ⟨false, 18744809460106212⟩), (true, ⟨false, 16401708277592935⟩), (true, ⟨false, 15815932981964616⟩), (true, ⟨false, 15669489158057536⟩)], [(false, ⟨false, 61330016043774271⟩), (false, ⟨false, 61324712504336368⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 24127050], [0, 0, 0, 23736550], [0, 0, 0, 23346051], [0, 0, 0, 22955551], [0, 0, 0, 22565052]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward)))

private theorem ok_bn_p37_169 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_169 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_170 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 77965514863444545⟩), (false, ⟨false, 72705900471121378⟩), (false, ⟨false, 70076093274959795⟩), (false, ⟨false, 68761189676879003⟩), (false, ⟨false, 68103737877838607⟩), (false, ⟨false, 67775011978318409⟩), (false, ⟨false, 67610649028558310⟩), (true, ⟨false, 42076915138585329⟩), (true, ⟨false, 31557686353938996⟩), (true, ⟨false, 26298071961615830⟩), (true, ⟨false, 23668264765454247⟩), (true, ⟨false, 23586083290574197⟩), (true, ⟨false, 23565537921854184⟩)], [(false, ⟨false, 67595159746671738⟩)], (.coupledZero 13)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 78100293073124425⟩), (false, ⟨false, 72857525957011243⟩), (false, ⟨false, 70236142398954652⟩), (false, ⟨false, 68925450619926357⟩), (false, ⟨false, 68270104730412209⟩), (false, ⟨false, 68229145612317574⟩), (true, ⟨false, 41942136928905449⟩), (true, ⟨false, 31456602696679086⟩), (true, ⟨false, 26213835580565905⟩), (true, ⟨false, 24903143801537609⟩), (true, ⟨false, 24247797912023461⟩), (true, ⟨false, 23920124967266387⟩), (true, ⟨false, 23899645408219069⟩)], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 76948888759261025⟩), (false, ⟨false, 67539621862438859⟩), (false, ⟨false, 62834988414027776⟩), (false, ⟨false, 61658830051925005⟩), (false, ⟨false, 61070750870873619⟩), (false, ⟨false, 60776711280347926⟩), (false, ⟨false, 60703201382716503⟩), (true, ⟨false, 37637067587288664⟩), (true, ⟨false, 18818533793644332⟩), (true, ⟨false, 16466217069438790⟩), (true, ⟨false, 15878137888387404⟩), (true, ⟨false, 15584098297861711⟩), (true, ⟨false, 15437078502598865⟩), (true, ⟨false, 15363568604967442⟩)], [(false, ⟨false, 60692756372847975⟩), (false, ⟨false, 60687533867913711⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 77096337426337264⟩), (false, ⟨false, 67723932696284157⟩), (false, ⟨false, 63037730331257604⟩), (false, ⟨false, 61866179740000965⟩), (false, ⟨false, 61573292092186805⟩), (false, ⟨false, 61426848268279725⟩), (false, ⟨false, 61353626356326185⟩), (false, ⟨false, 61335320878337800⟩), (true, ⟨false, 37489618920212425⟩), (true, ⟨false, 18744809460106212⟩), (true, ⟨false, 16401708277592935⟩), (true, ⟨false, 15815932981964616⟩), (true, ⟨false, 15669489158057536⟩)], [(false, ⟨false, 61330016043774271⟩), (false, ⟨false, 61324712504336368⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p37_170 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_170 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_171 : SlimCountTreeJ := .split 3 t_bn_p37_169 t_bn_p37_170

private theorem ok_bn_p37_171 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_171 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_169 ok_bn_p37_170

private def t_bn_p37_172 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_172 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_172 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_173 : SlimCountTreeJ := .split 2 t_bn_p37_171 t_bn_p37_172

private theorem ok_bn_p37_173 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_173 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_171 ok_bn_p37_172

private def t_bn_p37_174 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p37_174 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨124010, 800000⟩, lamU := ⟨136411, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_174 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_175 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76789321389781319⟩), (false, ⟨false, 59255122325267180⟩), (false, ⟨false, 58159234883735046⟩), (false, ⟨false, 57611291162968979⟩), (false, ⟨false, 57577044680421099⟩), (false, ⟨false, 57559921439147159⟩), (true, ⟨false, 35068398129028278⟩), (true, ⟨false, 17534199064514139⟩), (true, ⟨false, 13150649298385604⟩), (true, ⟨false, 12054761856853470⟩), (true, ⟨false, 11506818136087403⟩), (true, ⟨false, 11232846275704369⟩)], [(false, ⟨false, 57528985895829982⟩), (false, ⟨false, 57513518124171394⟩), (false, ⟨false, 57505784238342100⟩), (false, ⟨false, 57501917295427453⟩), (false, ⟨false, 57494211731933959⟩), (false, ⟨false, 57490358950187212⟩)], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 77246463211026299⟩), (false, ⟨false, 67911589927145451⟩), (false, ⟨false, 63244153285205027⟩), (false, ⟨false, 62077294124719921⟩), (false, ⟨false, 61931436729659282⟩), (false, ⟨false, 61913204555276702⟩), (true, ⟨false, 37339493135523390⟩), (true, ⟨false, 18669746567761695⟩), (true, ⟨false, 16336028246791483⟩), (true, ⟨false, 16044313456670206⟩), (true, ⟨false, 15971384759139887⟩), (true, ⟨false, 15934920410374727⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 23945092], [0, 0, 0, 23558291], [0, 0, 0, 23171490], [0, 0, 0, 22784689], [0, 0, 0, 22397887]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76949127829512923⟩), (false, ⟨false, 59494831984864586⟩), (false, ⟨false, 58403938494574064⟩), (false, ⟨false, 58131215122001433⟩), (false, ⟨false, 58097124700429854⟩), (true, ⟨false, 34908591689296674⟩), (true, ⟨false, 17454295844648337⟩), (true, ⟨false, 13090721883486252⟩), (true, ⟨false, 11999828393195731⟩), (true, ⟨false, 11454381648050470⟩), (true, ⟨false, 11437336437264680⟩)], [(false, ⟨false, 58065764175898186⟩), (false, ⟨false, 58050083913632352⟩), (false, ⟨false, 58042243782499435⟩), (false, ⟨false, 58038323716932977⟩), (false, ⟨false, 58030512297217783⟩), (false, ⟨false, 58026606587360186⟩)], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 77399321544682615⟩), (false, ⟨false, 68102662844215846⟩), (false, ⟨false, 63454333493982462⟩), (false, ⟨false, 62873292325203289⟩), (false, ⟨false, 62582771740813702⟩), (false, ⟨false, 62510141594716305⟩), (false, ⟨false, 62473826521667607⟩), (false, ⟨false, 62455668985143258⟩), (true, ⟨false, 37186634801867074⟩), (true, ⟨false, 18593317400933537⟩), (true, ⟨false, 16269152725816844⟩), (true, ⟨false, 16196522579719447⟩), (true, ⟨false, 16160207506670748⟩)], [(false, ⟨false, 62444808153970246⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 23756841], [0, 0, 0, 23373826], [0, 0, 0, 22990811], [0, 0, 0, 22607796], [0, 0, 0, 22224781]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward))

private theorem ok_bn_p37_175 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨136411, 800000⟩, lamU := ⟨148812, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_175 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_176 : SlimCountTreeJ := .split 1 t_bn_p37_174 t_bn_p37_175

private theorem ok_bn_p37_176 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_176 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨124010, 800000⟩, lamU := ⟨136411, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨136411, 800000⟩, lamU := ⟨148812, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_174 ok_bn_p37_175

private def t_bn_p37_177 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 78237525270926188⟩), (false, ⟨false, 73011912179538227⟩), (false, ⟨false, 70399105633844246⟩), (false, ⟨false, 69092702360997256⟩), (false, ⟨false, 68929401951891382⟩), (false, ⟨false, 68847751747338445⟩), (false, ⟨false, 68806926645061976⟩), (true, ⟨false, 41804904731103687⟩), (true, ⟨false, 31353678548327765⟩), (true, ⟨false, 26128065456939804⟩), (true, ⟨false, 24821662184092813⟩), (true, ⟨false, 24495061365881065⟩), (true, ⟨false, 24331760956775191⟩), (true, ⟨false, 24250110752222254⟩), (true, ⟨false, 24209285649945786⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 22276012], [0, 0, 0, 21502410], [0, 0, 0, 20728808], [0, 0, 0, 19955206], [0, 0, 0, 19181603]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 78377262370810914⟩), (false, ⟨false, 73169116416908544⟩), (false, ⟨false, 70565043439957359⟩), (false, ⟨false, 69914025195719562⟩), (false, ⟨false, 69588516073600664⟩), (false, ⟨false, 69425761512541215⟩), (false, ⟨false, 69344384232011490⟩), (true, ⟨false, 41665167631218960⟩), (true, ⟨false, 31248875723414220⟩), (true, ⟨false, 26040729769511850⟩), (true, ⟨false, 24738693281036257⟩), (true, ⟨false, 24575938719976808⟩), (true, ⟨false, 24494561439447083⟩), (true, ⟨false, 24474217119314652⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 64925000186319588⟩), (false, ⟨false, 54832589526053093⟩), (false, ⟨false, 49786384195919846⟩), (false, ⟨false, 48524832863386534⟩), (false, ⟨false, 48367138946819870⟩), (false, ⟨false, 48347427207249037⟩), (true, ⟨false, 55117429815710287⟩), (true, ⟨false, 45025019155443792⟩), (true, ⟨false, 39978813825310545⟩), (true, ⟨false, 37455711160243921⟩), (true, ⟨false, 36194159827710609⟩), (true, ⟨false, 35563384161443953⟩), (true, ⟨false, 35543672421873120⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 15226878], [0, 0, 0, 14941177], [0, 0, 0, 14655476], [0, 0, 0, 14369775], [0, 0, 0, 14084073]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65021886681747729⟩), (false, ⟨false, 54928891056656131⟩), (false, ⟨false, 49882393244110332⟩), (false, ⟨false, 49251581017542107⟩), (false, ⟨false, 48936174904257994⟩), (false, ⟨false, 48857323375936966⟩), (false, ⟨false, 48817897611776452⟩), (true, ⟨false, 55020543320282146⟩), (true, ⟨false, 44927547695190548⟩), (true, ⟨false, 39881049882644749⟩), (true, ⟨false, 37357800976371849⟩), (true, ⟨false, 36096176523235399⟩), (true, ⟨false, 35938473466593342⟩), (true, ⟨false, 35859621938272314⟩), (true, ⟨false, 35820196174111800⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 15167462], [0, 0, 0, 14883172], [0, 0, 0, 14598883], [0, 0, 0, 14314593], [0, 0, 0, 14030304]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward))))

private theorem ok_bn_p37_177 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨124010, 800000⟩, lamU := ⟨136411, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_177 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_178 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 77246463211026299⟩), (false, ⟨false, 67911589927145451⟩), (false, ⟨false, 63244153285205027⟩), (false, ⟨false, 62077294124719921⟩), (false, ⟨false, 61931436729659282⟩), (false, ⟨false, 61913204555276702⟩), (true, ⟨false, 37339493135523390⟩), (true, ⟨false, 18669746567761695⟩), (true, ⟨false, 16336028246791483⟩), (true, ⟨false, 16044313456670206⟩), (true, ⟨false, 15971384759139887⟩), (true, ⟨false, 15934920410374727⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 77399321544682615⟩), (false, ⟨false, 68102662844215846⟩), (false, ⟨false, 63454333493982462⟩), (false, ⟨false, 62873292325203289⟩), (false, ⟨false, 62582771740813702⟩), (false, ⟨false, 62510141594716305⟩), (false, ⟨false, 62473826521667607⟩), (false, ⟨false, 62455668985143258⟩), (true, ⟨false, 37186634801867074⟩), (true, ⟨false, 18593317400933537⟩), (true, ⟨false, 16269152725816844⟩), (true, ⟨false, 16196522579719447⟩), (true, ⟨false, 16160207506670748⟩)], [(false, ⟨false, 62444808153970246⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 22224781], [0, 0, 0, 21458751], [0, 0, 0, 20692721], [0, 0, 0, 19926691], [0, 0, 0, 19160661]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))

private theorem ok_bn_p37_178 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨136411, 800000⟩, lamU := ⟨148812, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_178 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_179 : SlimCountTreeJ := .split 1 t_bn_p37_177 t_bn_p37_178

private theorem ok_bn_p37_179 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_179 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨124010, 800000⟩, lamU := ⟨136411, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨136411, 800000⟩, lamU := ⟨148812, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_177 ok_bn_p37_178

private def t_bn_p37_180 : SlimCountTreeJ := .split 3 t_bn_p37_176 t_bn_p37_179

private theorem ok_bn_p37_180 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_180 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_176 ok_bn_p37_179

private def t_bn_p37_181 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_181 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_181 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_182 : SlimCountTreeJ := .split 2 t_bn_p37_180 t_bn_p37_181

private theorem ok_bn_p37_182 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_182 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_180 ok_bn_p37_181

private def t_bn_p37_183 : SlimCountTreeJ := .split 0 t_bn_p37_173 t_bn_p37_182

private theorem ok_bn_p37_183 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_183 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_173 ok_bn_p37_182

private def t_bn_p37_184 : SlimCountTreeJ := .split 1 t_bn_p37_168 t_bn_p37_183

private theorem ok_bn_p37_184 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_184 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_168 ok_bn_p37_183

private def t_bn_p37_185 : SlimCountTreeJ := .split 3 t_bn_p37_153 t_bn_p37_184

private theorem ok_bn_p37_185 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_185 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_153 ok_bn_p37_184

private def t_bn_p37_186 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 75918159327576736⟩), (false, ⟨false, 59312497645830352⟩), (false, ⟨false, 55161082225393756⟩), (false, ⟨false, 54123228370284607⟩), (false, ⟨false, 53604301442730032⟩), (false, ⟨false, 53588084976243951⟩), (true, ⟨false, 33211323363492768⟩), (true, ⟨false, 16605661681746384⟩), (true, ⟨false, 8302830840873192⟩), (true, ⟨false, 7783903913318617⟩), (true, ⟨false, 7524440449541330⟩), (true, ⟨false, 7394708717652686⟩), (true, ⟨false, 7329842851708364⟩)], [(false, ⟨false, 53248045944613951⟩), (false, ⟨false, 53078026428798951⟩), (false, ⟨false, 52993016670891451⟩), (false, ⟨false, 52950511791937701⟩), (false, ⟨false, 52929259352460826⟩), (false, ⟨false, 52918633132722389⟩), (false, ⟨false, 52913320022853170⟩), (false, ⟨false, 52910663467918561⟩), (false, ⟨false, 52751228663171145⟩), (false, ⟨false, 52671511260797437⟩), (false, ⟨false, 52631652559610583⟩), (false, ⟨false, 52611723209017156⟩), (false, ⟨false, 52606740871368799⟩), (false, ⟨false, 52604249702544620⟩)], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76078142132706618⟩), (false, ⟨false, 59552471853525175⟩), (false, ⟨false, 55421054283729814⟩), (false, ⟨false, 54388199891280973⟩), (false, ⟨false, 54259093092224868⟩), (false, ⟨false, 54226816392460841⟩), (true, ⟨false, 33051340558362886⟩), (true, ⟨false, 16525670279181443⟩), (true, ⟨false, 8262835139590721⟩), (true, ⟨false, 7746407943366300⟩), (true, ⟨false, 7617301144310195⟩), (true, ⟨false, 7601162794428181⟩)], [(false, ⟨false, 53876815929394681⟩), (false, ⟨false, 53701815697861601⟩), (false, ⟨false, 53614315582095061⟩), (false, ⟨false, 53570565524211791⟩), (false, ⟨false, 53548690495270156⟩), (false, ⟨false, 53537752980799338⟩), (false, ⟨false, 53532284223563929⟩), (false, ⟨false, 53529549844946225⟩), (false, ⟨false, 53365444403218061⟩), (false, ⟨false, 53324418042786020⟩), (false, ⟨false, 53303904862569999⟩), (false, ⟨false, 53293648272461989⟩), (false, ⟨false, 53288519977407984⟩), (false, ⟨false, 53285955829880981⟩)], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 75867615954338914⟩), (false, ⟨false, 59236682585973618⟩), (false, ⟨false, 57157815914927956⟩), (false, ⟨false, 56118382579405125⟩), (false, ⟨false, 55598665911643709⟩), (false, ⟨false, 55468736744703355⟩), (false, ⟨false, 55403772161233178⟩), (false, ⟨false, 55371289869498089⟩), (false, ⟨false, 55355048723630545⟩), (true, ⟨false, 33261866736730591⟩), (true, ⟨false, 16630933368365295⟩), (true, ⟨false, 12473200026273971⟩), (true, ⟨false, 10394333355228309⟩), (true, ⟨false, 9354900019705478⟩), (true, ⟨false, 8835183351944062⟩), (true, ⟨false, 8770218768473885⟩), (true, ⟨false, 8737736476738796⟩), (true, ⟨false, 8721495330871252⟩)], [(false, ⟨false, 54956633114067350⟩), (false, ⟨false, 54757425309285753⟩), (false, ⟨false, 54657821406894954⟩), (false, ⟨false, 54632920431297254⟩), (false, ⟨false, 54620469943498404⟩), (false, ⟨false, 54614244699598979⟩), (false, ⟨false, 54611132077649267⟩), (false, ⟨false, 54599408070950008⟩), (false, ⟨false, 54593546067600378⟩), (false, ⟨false, 54590615065925563⟩)], (.coupledZero 14)⟩, [], [4], 4, true⟩)) .leafJointInward) .leafJointInward))

private theorem ok_bn_p37_186 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_186 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_187 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.slim (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 76241021502553964⟩), (false, ⟨false, 59796790908296194⟩), (false, ⟨false, 55685733259731751⟩), (false, ⟨false, 55171851053661195⟩), (false, ⟨false, 54914909950625917⟩), (false, ⟨false, 54850674674867097⟩), (false, ⟨false, 54818557036987687⟩), (true, ⟨false, 32888461188515540⟩), (true, ⟨false, 16444230594257770⟩), (true, ⟨false, 8222115297128885⟩), (true, ⟨false, 7965174194093607⟩), (true, ⟨false, 7836703642575968⟩)], [(false, ⟨false, 54460244639395522⟩), (false, ⟨false, 54281088440599440⟩), (false, ⟨false, 54191510341201399⟩), (false, ⟨false, 54146721291502378⟩), (false, ⟨false, 54124326766652868⟩), (false, ⟨false, 54113129504228113⟩), (false, ⟨false, 54107530873015735⟩), (false, ⟨false, 54104731557409546⟩), (false, ⟨false, 54020730219570709⟩), (false, ⟨false, 53978729550651290⟩), (false, ⟨false, 53957729216191581⟩), (false, ⟨false, 53947229048961726⟩), (false, ⟨false, 53941978965346799⟩), (false, ⟨false, 53939353923539335⟩)], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76406857292206858⟩), (false, ⟨false, 60045544592775534⟩), (false, ⟨false, 55955216417917703⟩), (false, ⟨false, 55443925396060474⟩), (false, ⟨false, 55380014018328320⟩), (false, ⟨false, 55364036173895281⟩), (true, ⟨false, 32722625398862647⟩), (true, ⟨false, 16361312699431323⟩), (true, ⟨false, 8180656349715661⟩), (true, ⟨false, 8052833594251353⟩), (true, ⟨false, 8020877905385276⟩)], [(false, ⟨false, 54999042290128060⟩), (false, ⟨false, 54816545348244449⟩), (false, ⟨false, 54725296877302644⟩), (false, ⟨false, 54679672641831741⟩), (false, ⟨false, 54656860524096290⟩), (false, ⟨false, 54645454465228564⟩), (false, ⟨false, 54639751435794701⟩), (false, ⟨false, 54636899921077770⟩), (false, ⟨false, 54551332202111101⟩), (false, ⟨false, 54508548342627767⟩), (false, ⟨false, 54487156412886100⟩), (false, ⟨false, 54476460448015266⟩), (false, ⟨false, 54471112465579849⟩), (false, ⟨false, 54468438474362141⟩)], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 75168358827374462⟩), (false, ⟨false, 60916033723267032⟩), (false, ⟨false, 53789871171213317⟩), (false, ⟨false, 50226789895186460⟩), (false, ⟨false, 49336019576179745⟩), (false, ⟨false, 48890634416676388⟩), (false, ⟨false, 48667941836924709⟩), (false, ⟨false, 48612268691986789⟩), (true, ⟨false, 28504650208214859⟩), (true, ⟨false, 14252325104107429⟩), (true, ⟨false, 7126162552053714⟩), (true, ⟨false, 3563081276026857⟩), (true, ⟨false, 1781540638013428⟩), (true, ⟨false, 1336155478510071⟩), (true, ⟨false, 1224809188634231⟩), (true, ⟨false, 1210890902399751⟩)], [(false, ⟨false, 47637988655573196⟩), (false, ⟨false, 47150848637366399⟩), (false, ⟨false, 46907278628263001⟩), (false, ⟨false, 46785493623711302⟩), (false, ⟨false, 46724601121435452⟩), (false, ⟨false, 46694154870297527⟩), (false, ⟨false, 46678931744728565⟩), (false, ⟨false, 46671320181944084⟩), (false, ⟨false, 46667514400551843⟩), (false, ⟨false, 46665611509855723⟩), (false, ⟨false, 46664660064507663⟩), (false, ⟨false, 46664184341833633⟩), (true, ⟨false, 605445451199875⟩), (true, ⟨false, 302722725599937⟩), (true, ⟨false, 151361362799968⟩), (true, ⟨false, 75680681399984⟩), (true, ⟨false, 37840340699992⟩), (true, ⟨false, 18920170349996⟩), (true, ⟨false, 9460085174998⟩), (true, ⟨false, 4730042587499⟩), (true, ⟨false, 2365021293749⟩), (true, ⟨false, 1182510646874⟩), (true, ⟨false, 591255323437⟩), (true, ⟨false, 295627661718⟩), (false, ⟨false, 46663946480496618⟩), (false, ⟨false, 46663827549828110⟩), (false, ⟨false, 46663768084493856⟩), (false, ⟨false, 46663738351826729⟩), (false, ⟨false, 46663723485493166⟩), (false, ⟨false, 46663716052326384⟩), (false, ⟨false, 46663712335742993⟩), (false, ⟨false, 46663710477451298⟩), (false, ⟨false, 46663709548305450⟩), (false, ⟨false, 46663709083732526⟩), (false, ⟨false, 46663708851446064⟩), (false, ⟨false, 46663708735302833⟩), (true, ⟨false, 147813830859⟩), (true, ⟨false, 73906915429⟩), (true, ⟨false, 36953457714⟩), (true, ⟨false, 18476728857⟩), (true, ⟨false, 9238364428⟩), (true, ⟨false, 4619182214⟩), (true, ⟨false, 2309591107⟩), (true, ⟨false, 1154795553⟩), (true, ⟨false, 577397776⟩), (true, ⟨false, 288698888⟩), (true, ⟨false, 144349444⟩), (true, ⟨false, 72174722⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76191516843504277⟩), (false, ⟨false, 59722533919721663⟩), (false, ⟨false, 57663911054248836⟩), (false, ⟨false, 56634599621512422⟩), (false, ⟨false, 56505935692420370⟩), (false, ⟨false, 56473769710147357⟩), (true, ⟨false, 32937965847565227⟩), (true, ⟨false, 16468982923782613⟩), (true, ⟨false, 12351737192836959⟩), (true, ⟨false, 10293114327364132⟩), (true, ⟨false, 9263802894627719⟩), (true, ⟨false, 9135138965535667⟩)], [(false, ⟨false, 56060637875328347⟩), (false, ⟨false, 55854071957918842⟩), (false, ⟨false, 55802430478566465⟩), (false, ⟨false, 55776609738890277⟩), (false, ⟨false, 55763699369052183⟩), (false, ⟨false, 55757244184133136⟩), (false, ⟨false, 55754016591673612⟩), (false, ⟨false, 55747912848706944⟩), (false, ⟨false, 55744860977223610⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 21229344], [0, 0, 0, 20657941], [0, 0, 0, 20086538], [0, 0, 0, 19515135], [0, 0, 0, 18943731]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75168358827374462⟩), (false, ⟨false, 60916033723267032⟩), (false, ⟨false, 53789871171213317⟩), (false, ⟨false, 50226789895186460⟩), (false, ⟨false, 49336019576179745⟩), (false, ⟨false, 48890634416676388⟩), (false, ⟨false, 48667941836924709⟩), (false, ⟨false, 48612268691986789⟩), (true, ⟨false, 28504650208214859⟩), (true, ⟨false, 14252325104107429⟩), (true, ⟨false, 7126162552053714⟩), (true, ⟨false, 3563081276026857⟩), (true, ⟨false, 1781540638013428⟩), (true, ⟨false, 1336155478510071⟩), (true, ⟨false, 1224809188634231⟩), (true, ⟨false, 1210890902399751⟩)], [(false, ⟨false, 47637988655573196⟩), (false, ⟨false, 47150848637366399⟩), (false, ⟨false, 46907278628263001⟩), (false, ⟨false, 46785493623711302⟩), (false, ⟨false, 46724601121435452⟩), (false, ⟨false, 46694154870297527⟩), (false, ⟨false, 46678931744728565⟩), (false, ⟨false, 46671320181944084⟩), (false, ⟨false, 46667514400551843⟩), (false, ⟨false, 46665611509855723⟩), (false, ⟨false, 46664660064507663⟩), (false, ⟨false, 46664184341833633⟩), (true, ⟨false, 605445451199875⟩), (true, ⟨false, 302722725599937⟩), (true, ⟨false, 151361362799968⟩), (true, ⟨false, 75680681399984⟩), (true, ⟨false, 37840340699992⟩), (true, ⟨false, 18920170349996⟩), (true, ⟨false, 9460085174998⟩), (true, ⟨false, 4730042587499⟩), (true, ⟨false, 2365021293749⟩), (true, ⟨false, 1182510646874⟩), (true, ⟨false, 591255323437⟩), (true, ⟨false, 295627661718⟩), (false, ⟨false, 46663946480496618⟩), (false, ⟨false, 46663827549828110⟩), (false, ⟨false, 46663768084493856⟩), (false, ⟨false, 46663738351826729⟩), (false, ⟨false, 46663723485493166⟩), (false, ⟨false, 46663716052326384⟩), (false, ⟨false, 46663712335742993⟩), (false, ⟨false, 46663710477451298⟩), (false, ⟨false, 46663709548305450⟩), (false, ⟨false, 46663709083732526⟩), (false, ⟨false, 46663708851446064⟩), (false, ⟨false, 46663708735302833⟩), (true, ⟨false, 147813830859⟩), (true, ⟨false, 73906915429⟩), (true, ⟨false, 36953457714⟩), (true, ⟨false, 18476728857⟩), (true, ⟨false, 9238364428⟩), (true, ⟨false, 4619182214⟩), (true, ⟨false, 2309591107⟩), (true, ⟨false, 1154795553⟩), (true, ⟨false, 577397776⟩), (true, ⟨false, 288698888⟩), (true, ⟨false, 144349444⟩), (true, ⟨false, 72174722⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) .leafJointInward))

private theorem ok_bn_p37_187 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_187 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_188 : SlimCountTreeJ := .split 0 t_bn_p37_186 t_bn_p37_187

private theorem ok_bn_p37_188 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_188 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_186 ok_bn_p37_187

private def t_bn_p37_189 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_189 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨86807, 400000⟩, lamU := ⟨99208, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_189 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_190 : SlimCountTreeJ := .split 1 t_bn_p37_188 t_bn_p37_189

private theorem ok_bn_p37_190 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_190 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨86807, 400000⟩, lamU := ⟨99208, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_188 ok_bn_p37_189

private def t_bn_p37_191 : SlimCountTreeJ :=
  (.split 0 (.split 3 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 75867615954338914⟩), (false, ⟨false, 59236682585973618⟩), (false, ⟨false, 57157815914927956⟩), (false, ⟨false, 56118382579405125⟩), (false, ⟨false, 55598665911643709⟩), (false, ⟨false, 55468736744703355⟩), (false, ⟨false, 55403772161233178⟩), (false, ⟨false, 55371289869498089⟩), (false, ⟨false, 55355048723630545⟩), (true, ⟨false, 33261866736730591⟩), (true, ⟨false, 16630933368365295⟩), (true, ⟨false, 12473200026273971⟩), (true, ⟨false, 10394333355228309⟩), (true, ⟨false, 9354900019705478⟩), (true, ⟨false, 8835183351944062⟩), (true, ⟨false, 8770218768473885⟩), (true, ⟨false, 8737736476738796⟩), (true, ⟨false, 8721495330871252⟩)], [(false, ⟨false, 54956633114067350⟩), (false, ⟨false, 54757425309285753⟩), (false, ⟨false, 54657821406894954⟩), (false, ⟨false, 54632920431297254⟩), (false, ⟨false, 54620469943498404⟩), (false, ⟨false, 54614244699598979⟩), (false, ⟨false, 54611132077649267⟩), (false, ⟨false, 54599408070950008⟩), (false, ⟨false, 54593546067600378⟩), (false, ⟨false, 54590615065925563⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 75867615954338914⟩), (false, ⟨false, 59236682585973618⟩), (false, ⟨false, 57157815914927956⟩), (false, ⟨false, 56118382579405125⟩), (false, ⟨false, 55598665911643709⟩), (false, ⟨false, 55468736744703355⟩), (false, ⟨false, 55403772161233178⟩), (false, ⟨false, 55371289869498089⟩), (false, ⟨false, 55355048723630545⟩), (true, ⟨false, 33261866736730591⟩), (true, ⟨false, 16630933368365295⟩), (true, ⟨false, 12473200026273971⟩), (true, ⟨false, 10394333355228309⟩), (true, ⟨false, 9354900019705478⟩), (true, ⟨false, 8835183351944062⟩), (true, ⟨false, 8770218768473885⟩), (true, ⟨false, 8737736476738796⟩), (true, ⟨false, 8721495330871252⟩)], [(false, ⟨false, 54956633114067350⟩), (false, ⟨false, 54757425309285753⟩), (false, ⟨false, 54657821406894954⟩), (false, ⟨false, 54632920431297254⟩), (false, ⟨false, 54620469943498404⟩), (false, ⟨false, 54614244699598979⟩), (false, ⟨false, 54611132077649267⟩), (false, ⟨false, 54599408070950008⟩), (false, ⟨false, 54593546067600378⟩), (false, ⟨false, 54590615065925563⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) .leafJointInward)) (.split 3 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76191516843504277⟩), (false, ⟨false, 59722533919721663⟩), (false, ⟨false, 57663911054248836⟩), (false, ⟨false, 56634599621512422⟩), (false, ⟨false, 56505935692420370⟩), (false, ⟨false, 56473769710147357⟩), (true, ⟨false, 32937965847565227⟩), (true, ⟨false, 16468982923782613⟩), (true, ⟨false, 12351737192836959⟩), (true, ⟨false, 10293114327364132⟩), (true, ⟨false, 9263802894627719⟩), (true, ⟨false, 9135138965535667⟩)], [(false, ⟨false, 56060637875328347⟩), (false, ⟨false, 55854071957918842⟩), (false, ⟨false, 55802430478566465⟩), (false, ⟨false, 55776609738890277⟩), (false, ⟨false, 55763699369052183⟩), (false, ⟨false, 55757244184133136⟩), (false, ⟨false, 55754016591673612⟩), (false, ⟨false, 55747912848706944⟩), (false, ⟨false, 55744860977223610⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75168358827374462⟩), (false, ⟨false, 60916033723267032⟩), (false, ⟨false, 53789871171213317⟩), (false, ⟨false, 50226789895186460⟩), (false, ⟨false, 49336019576179745⟩), (false, ⟨false, 48890634416676388⟩), (false, ⟨false, 48667941836924709⟩), (false, ⟨false, 48612268691986789⟩), (true, ⟨false, 28504650208214859⟩), (true, ⟨false, 14252325104107429⟩), (true, ⟨false, 7126162552053714⟩), (true, ⟨false, 3563081276026857⟩), (true, ⟨false, 1781540638013428⟩), (true, ⟨false, 1336155478510071⟩), (true, ⟨false, 1224809188634231⟩), (true, ⟨false, 1210890902399751⟩)], [(false, ⟨false, 47637988655573196⟩), (false, ⟨false, 47150848637366399⟩), (false, ⟨false, 46907278628263001⟩), (false, ⟨false, 46785493623711302⟩), (false, ⟨false, 46724601121435452⟩), (false, ⟨false, 46694154870297527⟩), (false, ⟨false, 46678931744728565⟩), (false, ⟨false, 46671320181944084⟩), (false, ⟨false, 46667514400551843⟩), (false, ⟨false, 46665611509855723⟩), (false, ⟨false, 46664660064507663⟩), (false, ⟨false, 46664184341833633⟩), (true, ⟨false, 605445451199875⟩), (true, ⟨false, 302722725599937⟩), (true, ⟨false, 151361362799968⟩), (true, ⟨false, 75680681399984⟩), (true, ⟨false, 37840340699992⟩), (true, ⟨false, 18920170349996⟩), (true, ⟨false, 9460085174998⟩), (true, ⟨false, 4730042587499⟩), (true, ⟨false, 2365021293749⟩), (true, ⟨false, 1182510646874⟩), (true, ⟨false, 591255323437⟩), (true, ⟨false, 295627661718⟩), (false, ⟨false, 46663946480496618⟩), (false, ⟨false, 46663827549828110⟩), (false, ⟨false, 46663768084493856⟩), (false, ⟨false, 46663738351826729⟩), (false, ⟨false, 46663723485493166⟩), (false, ⟨false, 46663716052326384⟩), (false, ⟨false, 46663712335742993⟩), (false, ⟨false, 46663710477451298⟩), (false, ⟨false, 46663709548305450⟩), (false, ⟨false, 46663709083732526⟩), (false, ⟨false, 46663708851446064⟩), (false, ⟨false, 46663708735302833⟩), (true, ⟨false, 147813830859⟩), (true, ⟨false, 73906915429⟩), (true, ⟨false, 36953457714⟩), (true, ⟨false, 18476728857⟩), (true, ⟨false, 9238364428⟩), (true, ⟨false, 4619182214⟩), (true, ⟨false, 2309591107⟩), (true, ⟨false, 1154795553⟩), (true, ⟨false, 577397776⟩), (true, ⟨false, 288698888⟩), (true, ⟨false, 144349444⟩), (true, ⟨false, 72174722⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76191516843504277⟩), (false, ⟨false, 59722533919721663⟩), (false, ⟨false, 57663911054248836⟩), (false, ⟨false, 56634599621512422⟩), (false, ⟨false, 56505935692420370⟩), (false, ⟨false, 56473769710147357⟩), (true, ⟨false, 32937965847565227⟩), (true, ⟨false, 16468982923782613⟩), (true, ⟨false, 12351737192836959⟩), (true, ⟨false, 10293114327364132⟩), (true, ⟨false, 9263802894627719⟩), (true, ⟨false, 9135138965535667⟩)], [(false, ⟨false, 56060637875328347⟩), (false, ⟨false, 55854071957918842⟩), (false, ⟨false, 55802430478566465⟩), (false, ⟨false, 55776609738890277⟩), (false, ⟨false, 55763699369052183⟩), (false, ⟨false, 55757244184133136⟩), (false, ⟨false, 55754016591673612⟩), (false, ⟨false, 55747912848706944⟩), (false, ⟨false, 55744860977223610⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75168358827374462⟩), (false, ⟨false, 60916033723267032⟩), (false, ⟨false, 53789871171213317⟩), (false, ⟨false, 50226789895186460⟩), (false, ⟨false, 49336019576179745⟩), (false, ⟨false, 48890634416676388⟩), (false, ⟨false, 48667941836924709⟩), (false, ⟨false, 48612268691986789⟩), (true, ⟨false, 28504650208214859⟩), (true, ⟨false, 14252325104107429⟩), (true, ⟨false, 7126162552053714⟩), (true, ⟨false, 3563081276026857⟩), (true, ⟨false, 1781540638013428⟩), (true, ⟨false, 1336155478510071⟩), (true, ⟨false, 1224809188634231⟩), (true, ⟨false, 1210890902399751⟩)], [(false, ⟨false, 47637988655573196⟩), (false, ⟨false, 47150848637366399⟩), (false, ⟨false, 46907278628263001⟩), (false, ⟨false, 46785493623711302⟩), (false, ⟨false, 46724601121435452⟩), (false, ⟨false, 46694154870297527⟩), (false, ⟨false, 46678931744728565⟩), (false, ⟨false, 46671320181944084⟩), (false, ⟨false, 46667514400551843⟩), (false, ⟨false, 46665611509855723⟩), (false, ⟨false, 46664660064507663⟩), (false, ⟨false, 46664184341833633⟩), (true, ⟨false, 605445451199875⟩), (true, ⟨false, 302722725599937⟩), (true, ⟨false, 151361362799968⟩), (true, ⟨false, 75680681399984⟩), (true, ⟨false, 37840340699992⟩), (true, ⟨false, 18920170349996⟩), (true, ⟨false, 9460085174998⟩), (true, ⟨false, 4730042587499⟩), (true, ⟨false, 2365021293749⟩), (true, ⟨false, 1182510646874⟩), (true, ⟨false, 591255323437⟩), (true, ⟨false, 295627661718⟩), (false, ⟨false, 46663946480496618⟩), (false, ⟨false, 46663827549828110⟩), (false, ⟨false, 46663768084493856⟩), (false, ⟨false, 46663738351826729⟩), (false, ⟨false, 46663723485493166⟩), (false, ⟨false, 46663716052326384⟩), (false, ⟨false, 46663712335742993⟩), (false, ⟨false, 46663710477451298⟩), (false, ⟨false, 46663709548305450⟩), (false, ⟨false, 46663709083732526⟩), (false, ⟨false, 46663708851446064⟩), (false, ⟨false, 46663708735302833⟩), (true, ⟨false, 147813830859⟩), (true, ⟨false, 73906915429⟩), (true, ⟨false, 36953457714⟩), (true, ⟨false, 18476728857⟩), (true, ⟨false, 9238364428⟩), (true, ⟨false, 4619182214⟩), (true, ⟨false, 2309591107⟩), (true, ⟨false, 1154795553⟩), (true, ⟨false, 577397776⟩), (true, ⟨false, 288698888⟩), (true, ⟨false, 144349444⟩), (true, ⟨false, 72174722⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) .leafJointInward)))

private theorem ok_bn_p37_191 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_191 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_192 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_192 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨86807, 400000⟩, lamU := ⟨99208, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_192 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_193 : SlimCountTreeJ := .split 1 t_bn_p37_191 t_bn_p37_192

private theorem ok_bn_p37_193 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_193 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨86807, 400000⟩, lamU := ⟨99208, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_191 ok_bn_p37_192

private def t_bn_p37_194 : SlimCountTreeJ := .split 3 t_bn_p37_190 t_bn_p37_193

private theorem ok_bn_p37_194 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_194 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_190 ok_bn_p37_193

private def t_bn_p37_195 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_195 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_195 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_196 : SlimCountTreeJ := .split 2 t_bn_p37_194 t_bn_p37_195

private theorem ok_bn_p37_196 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_196 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_194 ok_bn_p37_195

private def t_bn_p37_197 : SlimCountTreeJ := .split 1 t_bn_p37_185 t_bn_p37_196

private theorem ok_bn_p37_197 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_197 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_185 ok_bn_p37_196

private def t_bn_p37_198 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68980384973934820⟩), (false, ⟨false, 62770812988096747⟩), (false, ⟨false, 61994616489866988⟩), (false, ⟨false, 61946104208727628⟩), (false, ⟨false, 61921848068157948⟩), (true, ⟨false, 61974992339055425⟩), (true, ⟨false, 55765420353217352⟩), (true, ⟨false, 52660634360298316⟩), (true, ⟨false, 51108241363838798⟩), (true, ⟨false, 50914192239281358⟩), (true, ⟨false, 50865679958141998⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 19083414], [0, 0, 0, 18295201], [0, 0, 0, 17506987], [0, 0, 0, 16718774], [0, 0, 0, 15930561]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68002596355096929⟩), (false, ⟨false, 62085364292404592⟩), (false, ⟨false, 59126748261058424⟩), (false, ⟨false, 58756921257140153⟩), (false, ⟨false, 58733807069395261⟩), (true, ⟨false, 60224544130153223⟩), (true, ⟨false, 48390080004768550⟩), (true, ⟨false, 47650425996932007⟩), (true, ⟨false, 47280598993013736⟩), (true, ⟨false, 47095685491054600⟩), (true, ⟨false, 47049457115564816⟩), (true, ⟨false, 47026342927819924⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 26170954], [0, 0, 0, 25633094], [0, 0, 0, 25095234], [0, 0, 0, 24557375], [0, 0, 0, 24019515]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 69137948527056866⟩), (false, ⟨false, 62926850826299255⟩), (false, ⟨false, 62902588725905670⟩), (true, ⟨false, 61817428785933378⟩), (true, ⟨false, 55606331085175767⟩), (true, ⟨false, 52500782234796962⟩), (true, ⟨false, 51724395022202260⟩), (true, ⟨false, 51530298219053584⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17389952], [0, 0, 0, 16999453], [0, 0, 0, 16608953], [0, 0, 0, 16218454], [0, 0, 0, 15827954]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p37_198 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨99208, 800000⟩, lamU := ⟨111609, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_198 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_199 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18655745], [0, 0, 0, 17867532], [0, 0, 0, 17079318], [0, 0, 0, 16291105], [0, 0, 0, 15502892]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 66683501200227898⟩), (false, ⟨false, 55430252805680717⟩), (false, ⟨false, 54023596756362319⟩), (false, ⟨false, 54001617755591719⟩), (true, ⟨false, 58815402457282162⟩), (true, ⟨false, 47562154062734981⟩), (true, ⟨false, 44748841964098185⟩), (true, ⟨false, 43342185914779787⟩), (true, ⟨false, 42638857890120588⟩), (true, ⟨false, 42463025883955788⟩), (true, ⟨false, 42419067882414588⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 19192770], [0, 0, 0, 18798664], [0, 0, 0, 18404557], [0, 0, 0, 18010450], [0, 0, 0, 17616344]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 66677042932458751⟩), (false, ⟨false, 55413901927645785⟩), (false, ⟨false, 54709955614844974⟩), (false, ⟨false, 54621962325744872⟩), (false, ⟨false, 54577965681194821⟩), (false, ⟨false, 54555967358919796⟩), (true, ⟨false, 58821860725051308⟩), (true, ⟨false, 47558719720238342⟩), (true, ⟨false, 44742934469035100⟩), (true, ⟨false, 43335041843433479⟩), (true, ⟨false, 42983068687033074⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17627117], [0, 0, 0, 17233010], [0, 0, 0, 16838904], [0, 0, 0, 16444797], [0, 0, 0, 16050690]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.slim (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18537999], [0, 0, 0, 17757000], [0, 0, 0, 16976001], [0, 0, 0, 16195002], [0, 0, 0, 15414003]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 66860165293749750⟩), (false, ⟨false, 55603519638309835⟩), (false, ⟨false, 55251749461577337⟩), (false, ⟨false, 55075864373211088⟩), (false, ⟨false, 55031893101119526⟩), (false, ⟨false, 55009907465073745⟩), (true, ⟨false, 58638738363760309⟩), (true, ⟨false, 47382092708320394⟩), (true, ⟨false, 44567931294460415⟩), (true, ⟨false, 43160850587530425⟩), (true, ⟨false, 43072908043347300⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 19060401], [0, 0, 0, 18669901], [0, 0, 0, 18279402], [0, 0, 0, 17888902], [0, 0, 0, 17498403]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65716979333103755⟩), (false, ⟨false, 55037109216670022⟩), (false, ⟨false, 52367141687561588⟩), (false, ⟨false, 51699649805284479⟩), (false, ⟨false, 51365903864145925⟩), (false, ⟨false, 51282467378861286⟩), (false, ⟨false, 51240749136218967⟩), (false, ⟨false, 51219890014897807⟩), (true, ⟨false, 57053687496666212⟩), (true, ⟨false, 46373817380232479⟩), (true, ⟨false, 41033882322015612⟩), (true, ⟨false, 39698898557461395⟩), (true, ⟨false, 39365152616322841⟩), (true, ⟨false, 39198279645753564⟩), (true, ⟨false, 39114843160468925⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 19120067], [0, 0, 0, 18729567], [0, 0, 0, 18339067], [0, 0, 0, 17948568], [0, 0, 0, 17558068]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 66853116382857024⟩), (false, ⟨false, 55586613334677489⟩), (false, ⟨false, 55564608445911513⟩), (true, ⟨false, 58645787274653036⟩), (true, ⟨false, 47379284226473501⟩), (true, ⟨false, 44562658464428617⟩), (true, ⟨false, 43858502023917396⟩), (true, ⟨false, 43682462913789590⟩), (true, ⟨false, 43638453136257638⟩), (true, ⟨false, 43616448247491662⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17509277], [0, 0, 0, 17118778], [0, 0, 0, 16728278], [0, 0, 0, 16337779], [0, 0, 0, 15947279]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p37_199 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨111609, 800000⟩, lamU := ⟨124010, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_199 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_200 : SlimCountTreeJ := .split 1 t_bn_p37_198 t_bn_p37_199

private theorem ok_bn_p37_200 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_200 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨99208, 800000⟩, lamU := ⟨111609, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨111609, 800000⟩, lamU := ⟨124010, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_198 ok_bn_p37_199

private def t_bn_p37_201 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15265645], [0, 0, 0, 14477432], [0, 0, 0, 13689218], [0, 0, 0, 12901005], [0, 0, 0, 12112792]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15177903], [0, 0, 0, 14396904], [0, 0, 0, 13615904], [0, 0, 0, 12834905], [0, 0, 0, 12053906]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66677042932458751⟩), (false, ⟨false, 55413901927645785⟩), (false, ⟨false, 54709955614844974⟩), (false, ⟨false, 54621962325744872⟩), (false, ⟨false, 54577965681194821⟩), (false, ⟨false, 54555967358919796⟩), (true, ⟨false, 58821860725051308⟩), (true, ⟨false, 47558719720238342⟩), (true, ⟨false, 44742934469035100⟩), (true, ⟨false, 43335041843433479⟩), (true, ⟨false, 42983068687033074⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 22107627], [0, 0, 0, 21021972], [0, 0, 0, 19936316], [0, 0, 0, 18850660], [0, 0, 0, 17765004]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66853116382857024⟩), (false, ⟨false, 55586613334677489⟩), (false, ⟨false, 55564608445911513⟩), (true, ⟨false, 58645787274653036⟩), (true, ⟨false, 47379284226473501⟩), (true, ⟨false, 44562658464428617⟩), (true, ⟨false, 43858502023917396⟩), (true, ⟨false, 43682462913789590⟩), (true, ⟨false, 43638453136257638⟩), (true, ⟨false, 43616448247491662⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15947279], [0, 0, 0, 15166280], [0, 0, 0, 14385281], [0, 0, 0, 13604282], [0, 0, 0, 12823283]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p37_201 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_201 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_202 : SlimCountTreeJ := .split 3 t_bn_p37_200 t_bn_p37_201

private theorem ok_bn_p37_202 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_202 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_200 ok_bn_p37_201

private def t_bn_p37_203 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_203 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_203 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_204 : SlimCountTreeJ := .split 2 t_bn_p37_202 t_bn_p37_203

private theorem ok_bn_p37_204 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_204 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_202 ok_bn_p37_203

private def t_bn_p37_205 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68169203236188353⟩), (false, ⟨false, 62250804168633206⟩), (false, ⟨false, 60771204401744419⟩), (false, ⟨false, 60031404518300026⟩), (false, ⟨false, 59661504576577829⟩), (true, ⟨false, 60057937249061798⟩), (true, ⟨false, 48221139113951505⟩), (true, ⟨false, 47851239172229308⟩), (true, ⟨false, 47666289201368209⟩), (true, ⟨false, 47643170455010571⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 25982180], [0, 0, 0, 25449415], [0, 0, 0, 24916649], [0, 0, 0, 24383883], [0, 0, 0, 23851118]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 69294755003378207⟩), (false, ⟨false, 66188656974240432⟩), (false, ⟨false, 64635607959671545⟩), (false, ⟨false, 63859083452387101⟩), (false, ⟨false, 63834817061534462⟩), (true, ⟨false, 61660622309612037⟩), (true, ⟨false, 55448426251336488⟩), (true, ⟨false, 52342328222198713⟩), (true, ⟨false, 52148197095377602⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17268142], [0, 0, 0, 16881341], [0, 0, 0, 16494540], [0, 0, 0, 16107739], [0, 0, 0, 15720938]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68335109415859820⟩), (false, ⟨false, 62415991813668935⟩), (false, ⟨false, 60936212413121213⟩), (false, ⟨false, 60566267562984282⟩), (true, ⟨false, 59892031069390332⟩), (true, ⟨false, 53972913467199447⟩), (true, ⟨false, 51013354666104004⟩), (true, ⟨false, 49533575265556283⟩), (true, ⟨false, 48793685565282422⟩), (true, ⟨false, 48423740715145492⟩), (true, ⟨false, 48238768290077027⟩), (true, ⟨false, 48215646736943468⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18721630], [0, 0, 0, 18338615], [0, 0, 0, 17955600], [0, 0, 0, 17572584], [0, 0, 0, 17189569]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 69450901996010176⟩), (false, ⟨false, 66344465832926171⟩), (false, ⟨false, 64791247751384169⟩), (false, ⟨false, 64694171621287793⟩), (true, ⟨false, 61504475316980069⟩), (true, ⟨false, 55291602990812060⟩), (true, ⟨false, 53738384909270057⟩), (true, ⟨false, 52961775868499056⟩), (true, ⟨false, 52767623608306305⟩), (true, ⟨false, 52719085543258117⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17141694], [0, 0, 0, 16758679], [0, 0, 0, 16375664], [0, 0, 0, 15992649], [0, 0, 0, 15609634]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p37_205 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨99208, 800000⟩, lamU := ⟨111609, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_205 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_206 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18414575], [0, 0, 0, 17640972], [0, 0, 0, 16867370], [0, 0, 0, 16093768], [0, 0, 0, 15320166]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67035984171709020⟩), (false, ⟨false, 61406441106899816⟩), (false, ⟨false, 58591669574495214⟩), (false, ⟨false, 57184283808292913⟩), (false, ⟨false, 56480590925191762⟩), (false, ⟨false, 56128744483641187⟩), (false, ⟨false, 56040782873253543⟩), (false, ⟨false, 55996802068059721⟩), (false, ⟨false, 55974811665462810⟩), (true, ⟨false, 58462919485801040⟩), (true, ⟨false, 47203833356182632⟩), (true, ⟨false, 44389061823778030⟩), (true, ⟨false, 43685368940676879⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18922808], [0, 0, 0, 18536007], [0, 0, 0, 18149206], [0, 0, 0, 17762404], [0, 0, 0, 17375603]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65901949247369122⟩), (false, ⟨false, 55219535261948259⟩), (false, ⟨false, 52548931765593043⟩), (false, ⟨false, 52215106328548641⟩), (false, ⟨false, 52194242238733365⟩), (true, ⟨false, 56868717582400845⟩), (true, ⟨false, 46186303596979982⟩), (true, ⟨false, 40845096604269551⟩), (true, ⟨false, 40177445730180747⟩), (true, ⟨false, 39843620293136345⟩), (true, ⟨false, 39760163933875244⟩), (true, ⟨false, 39718435754244694⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18981983], [0, 0, 0, 18595181], [0, 0, 0, 18208380], [0, 0, 0, 17821579], [0, 0, 0, 17434778]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 67028351038476846⟩), (false, ⟨false, 61393894523814228⟩), (false, ⟨false, 58576666266482919⟩), (false, ⟨false, 57168052137817264⟩), (false, ⟨false, 56815898605650850⟩), (false, ⟨false, 56639821839567643⟩), (false, ⟨false, 56551783456526040⟩), (false, ⟨false, 56529773860765639⟩), (true, ⟨false, 58470552619033213⟩), (true, ⟨false, 47201639589707977⟩), (true, ⟨false, 44384411332376668⟩), (true, ⟨false, 44296372949335064⟩), (true, ⟨false, 44252353757814262⟩), (true, ⟨false, 44230344162053861⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17386339], [0, 0, 0, 16999538], [0, 0, 0, 16612736], [0, 0, 0, 16225935], [0, 0, 0, 15839134]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67211066900609971⟩), (false, ⟨false, 61580776115838342⟩), (false, ⟨false, 58765630723452528⟩), (false, ⟨false, 57358058027259621⟩), (false, ⟨false, 57006164853211394⟩), (false, ⟨false, 56918191559699337⟩), (false, ⟨false, 56874204912943308⟩), (true, ⟨false, 58287836756900089⟩), (true, ⟨false, 47027255187356832⟩), (true, ⟨false, 45619682491163924⟩), (true, ⟨false, 44915896143067470⟩), (true, ⟨false, 44564002969019243⟩), (true, ⟨false, 44388056381995130⟩), (true, ⟨false, 44300083088483073⟩), (true, ⟨false, 44256096441727045⟩), (true, ⟨false, 44234103118349031⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18780379], [0, 0, 0, 18397364], [0, 0, 0, 18014349], [0, 0, 0, 17631334], [0, 0, 0, 17248319]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66086148135187012⟩), (false, ⟨false, 55402182934224967⟩), (false, ⟨false, 54066687284104711⟩), (false, ⟨false, 53398939459044583⟩), (false, ⟨false, 53232002502779551⟩), (false, ⟨false, 53148534024647035⟩), (false, ⟨false, 53127666905113906⟩), (true, ⟨false, 56684518694582954⟩), (true, ⟨false, 46000553493620909⟩), (true, ⟨false, 40658570893139886⟩), (true, ⟨false, 40324696980609822⟩), (true, ⟨false, 40282962741543564⟩), (true, ⟨false, 40262095622010435⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18839008], [0, 0, 0, 18455993], [0, 0, 0, 18072978], [0, 0, 0, 17689963], [0, 0, 0, 17306948]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67211066900609971⟩), (false, ⟨false, 61580776115838342⟩), (false, ⟨false, 58765630723452528⟩), (false, ⟨false, 57358058027259621⟩), (false, ⟨false, 57006164853211394⟩), (false, ⟨false, 56918191559699337⟩), (false, ⟨false, 56874204912943308⟩), (true, ⟨false, 58287836756900089⟩), (true, ⟨false, 47027255187356832⟩), (true, ⟨false, 45619682491163924⟩), (true, ⟨false, 44915896143067470⟩), (true, ⟨false, 44564002969019243⟩), (true, ⟨false, 44388056381995130⟩), (true, ⟨false, 44300083088483073⟩), (true, ⟨false, 44256096441727045⟩), (true, ⟨false, 44234103118349031⟩)], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66086148135187012⟩), (false, ⟨false, 55402182934224967⟩), (false, ⟨false, 54066687284104711⟩), (false, ⟨false, 53398939459044583⟩), (false, ⟨false, 53232002502779551⟩), (false, ⟨false, 53148534024647035⟩), (false, ⟨false, 53127666905113906⟩), (true, ⟨false, 56684518694582954⟩), (true, ⟨false, 46000553493620909⟩), (true, ⟨false, 40658570893139886⟩), (true, ⟨false, 40324696980609822⟩), (true, ⟨false, 40282962741543564⟩), (true, ⟨false, 40262095622010435⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17306948], [0, 0, 0, 16923933], [0, 0, 0, 16540918], [0, 0, 0, 16157903], [0, 0, 0, 15774888]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p37_206 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨111609, 800000⟩, lamU := ⟨124010, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_206 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_207 : SlimCountTreeJ := .split 1 t_bn_p37_205 t_bn_p37_206

private theorem ok_bn_p37_207 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_207 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨99208, 800000⟩, lamU := ⟨111609, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨111609, 800000⟩, lamU := ⟨124010, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_205 ok_bn_p37_206

private def t_bn_p37_208 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15085266], [0, 0, 0, 14311664], [0, 0, 0, 13538062], [0, 0, 0, 12764459], [0, 0, 0, 11990857]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69450901996010176⟩), (false, ⟨false, 66344465832926171⟩), (false, ⟨false, 64791247751384169⟩), (false, ⟨false, 64694171621287793⟩), (true, ⟨false, 61504475316980069⟩), (true, ⟨false, 55291602990812060⟩), (true, ⟨false, 53738384909270057⟩), (true, ⟨false, 52961775868499056⟩), (true, ⟨false, 52767623608306305⟩), (true, ⟨false, 52719085543258117⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21500133], [0, 0, 0, 20445032], [0, 0, 0, 19389930], [0, 0, 0, 18334829], [0, 0, 0, 17279727]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67028351038476846⟩), (false, ⟨false, 61393894523814228⟩), (false, ⟨false, 58576666266482919⟩), (false, ⟨false, 57168052137817264⟩), (false, ⟨false, 56815898605650850⟩), (false, ⟨false, 56639821839567643⟩), (false, ⟨false, 56551783456526040⟩), (false, ⟨false, 56529773860765639⟩), (true, ⟨false, 58470552619033213⟩), (true, ⟨false, 47201639589707977⟩), (true, ⟨false, 44384411332376668⟩), (true, ⟨false, 44296372949335064⟩), (true, ⟨false, 44252353757814262⟩), (true, ⟨false, 44230344162053861⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15839134], [0, 0, 0, 15065532], [0, 0, 0, 14291930], [0, 0, 0, 13518327], [0, 0, 0, 12744725]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67202855247988530⟩), (false, ⟨false, 61567663947016930⟩), (false, ⟨false, 58750068296531130⟩), (false, ⟨false, 58045669383909680⟩), (false, ⟨false, 57693469927598955⟩), (false, ⟨false, 57517370199443592⟩), (false, ⟨false, 57429320335365911⟩), (true, ⟨false, 58296048409521530⟩), (true, ⟨false, 47025665807578331⟩), (true, ⟨false, 45616867982335431⟩), (true, ⟨false, 44912469069713981⟩), (true, ⟨false, 44824419205636299⟩), (true, ⟨false, 44802406739616878⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15726621], [0, 0, 0, 14960591], [0, 0, 0, 14194561], [0, 0, 0, 13428530], [0, 0, 0, 12662500]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p37_208 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_208 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_209 : SlimCountTreeJ := .split 3 t_bn_p37_207 t_bn_p37_208

private theorem ok_bn_p37_209 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_209 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_207 ok_bn_p37_208

private def t_bn_p37_210 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 58595952699112078⟩), (false, ⟨false, 52508366755949054⟩), (false, ⟨false, 49464573784367542⟩), (false, ⟨false, 48703625541472164⟩), (false, ⟨false, 48656066276291202⟩), (false, ⟨false, 48632286643700721⟩), (true, ⟨false, 72359424613878167⟩), (true, ⟨false, 66271838670715143⟩), (true, ⟨false, 64749942184924387⟩), (true, ⟨false, 63988993942029009⟩), (true, ⟨false, 63608519820581320⟩), (true, ⟨false, 63513401290219397⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17010501], [0, 0, 0, 16627486], [0, 0, 0, 16244471], [0, 0, 0, 15861456], [0, 0, 0, 15478441]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14866674], [0, 0, 0, 14483659], [0, 0, 0, 14100644], [0, 0, 0, 13717629], [0, 0, 0, 13334614]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9925890], [0, 0, 0, 9641131], [0, 0, 0, 9356373], [0, 0, 0, 9071614], [0, 0, 0, 8786855]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward)) .leafJointInward))

private theorem ok_bn_p37_210 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_210 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_211 : SlimCountTreeJ := .split 2 t_bn_p37_209 t_bn_p37_210

private theorem ok_bn_p37_211 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_211 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_209 ok_bn_p37_210

private def t_bn_p37_212 : SlimCountTreeJ := .split 0 t_bn_p37_204 t_bn_p37_211

private theorem ok_bn_p37_212 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_212 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_204 ok_bn_p37_211

private def t_bn_p37_213 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 77965514863444545⟩), (false, ⟨false, 72705900471121378⟩), (false, ⟨false, 70076093274959795⟩), (false, ⟨false, 68761189676879003⟩), (false, ⟨false, 68103737877838607⟩), (false, ⟨false, 67775011978318409⟩), (false, ⟨false, 67610649028558310⟩), (true, ⟨false, 42076915138585329⟩), (true, ⟨false, 31557686353938996⟩), (true, ⟨false, 26298071961615830⟩), (true, ⟨false, 23668264765454247⟩), (true, ⟨false, 23586083290574197⟩), (true, ⟨false, 23565537921854184⟩)], [(false, ⟨false, 67595159746671738⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 78100293073124425⟩), (false, ⟨false, 72857525957011243⟩), (false, ⟨false, 70236142398954652⟩), (false, ⟨false, 68925450619926357⟩), (false, ⟨false, 68270104730412209⟩), (false, ⟨false, 68229145612317574⟩), (true, ⟨false, 41942136928905449⟩), (true, ⟨false, 31456602696679086⟩), (true, ⟨false, 26213835580565905⟩), (true, ⟨false, 24903143801537609⟩), (true, ⟨false, 24247797912023461⟩), (true, ⟨false, 23920124967266387⟩), (true, ⟨false, 23899645408219069⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 76948888759261025⟩), (false, ⟨false, 67539621862438859⟩), (false, ⟨false, 62834988414027776⟩), (false, ⟨false, 61658830051925005⟩), (false, ⟨false, 61070750870873619⟩), (false, ⟨false, 60776711280347926⟩), (false, ⟨false, 60703201382716503⟩), (true, ⟨false, 37637067587288664⟩), (true, ⟨false, 18818533793644332⟩), (true, ⟨false, 16466217069438790⟩), (true, ⟨false, 15878137888387404⟩), (true, ⟨false, 15584098297861711⟩), (true, ⟨false, 15437078502598865⟩), (true, ⟨false, 15363568604967442⟩)], [(false, ⟨false, 60692756372847975⟩), (false, ⟨false, 60687533867913711⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 77096337426337264⟩), (false, ⟨false, 67723932696284157⟩), (false, ⟨false, 63037730331257604⟩), (false, ⟨false, 61866179740000965⟩), (false, ⟨false, 61573292092186805⟩), (false, ⟨false, 61426848268279725⟩), (false, ⟨false, 61353626356326185⟩), (false, ⟨false, 61335320878337800⟩), (true, ⟨false, 37489618920212425⟩), (true, ⟨false, 18744809460106212⟩), (true, ⟨false, 16401708277592935⟩), (true, ⟨false, 15815932981964616⟩), (true, ⟨false, 15669489158057536⟩)], [(false, ⟨false, 61330016043774271⟩), (false, ⟨false, 61324712504336368⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p37_213 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_213 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_214 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21533921], [0, 0, 0, 20448265], [0, 0, 0, 19362609], [0, 0, 0, 18276954], [0, 0, 0, 17191298]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15544310], [0, 0, 0, 14763310], [0, 0, 0, 13982311], [0, 0, 0, 13201312], [0, 0, 0, 12420313]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 76948888759261025⟩), (false, ⟨false, 67539621862438859⟩), (false, ⟨false, 62834988414027776⟩), (false, ⟨false, 61658830051925005⟩), (false, ⟨false, 61070750870873619⟩), (false, ⟨false, 60776711280347926⟩), (false, ⟨false, 60703201382716503⟩), (true, ⟨false, 37637067587288664⟩), (true, ⟨false, 18818533793644332⟩), (true, ⟨false, 16466217069438790⟩), (true, ⟨false, 15878137888387404⟩), (true, ⟨false, 15584098297861711⟩), (true, ⟨false, 15437078502598865⟩), (true, ⟨false, 15363568604967442⟩)], [(false, ⟨false, 60692756372847975⟩), (false, ⟨false, 60687533867913711⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 77096337426337264⟩), (false, ⟨false, 67723932696284157⟩), (false, ⟨false, 63037730331257604⟩), (false, ⟨false, 61866179740000965⟩), (false, ⟨false, 61573292092186805⟩), (false, ⟨false, 61426848268279725⟩), (false, ⟨false, 61353626356326185⟩), (false, ⟨false, 61335320878337800⟩), (true, ⟨false, 37489618920212425⟩), (true, ⟨false, 18744809460106212⟩), (true, ⟨false, 16401708277592935⟩), (true, ⟨false, 15815932981964616⟩), (true, ⟨false, 15669489158057536⟩)], [(false, ⟨false, 61330016043774271⟩), (false, ⟨false, 61324712504336368⟩)], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p37_214 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_214 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_215 : SlimCountTreeJ := .split 3 t_bn_p37_213 t_bn_p37_214

private theorem ok_bn_p37_215 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_215 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_213 ok_bn_p37_214

private def t_bn_p37_216 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_216 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_216 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_217 : SlimCountTreeJ := .split 2 t_bn_p37_215 t_bn_p37_216

private theorem ok_bn_p37_217 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_217 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_215 ok_bn_p37_216

private def t_bn_p37_218 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 78237525270926188⟩), (false, ⟨false, 73011912179538227⟩), (false, ⟨false, 70399105633844246⟩), (false, ⟨false, 69092702360997256⟩), (false, ⟨false, 68929401951891382⟩), (false, ⟨false, 68847751747338445⟩), (false, ⟨false, 68806926645061976⟩), (true, ⟨false, 41804904731103687⟩), (true, ⟨false, 31353678548327765⟩), (true, ⟨false, 26128065456939804⟩), (true, ⟨false, 24821662184092813⟩), (true, ⟨false, 24495061365881065⟩), (true, ⟨false, 24331760956775191⟩), (true, ⟨false, 24250110752222254⟩), (true, ⟨false, 24209285649945786⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 64767103904454971⟩), (false, ⟨false, 54660330849731495⟩), (false, ⟨false, 49606944322369757⟩), (false, ⟨false, 48343597690529322⟩), (false, ⟨false, 48304118108284308⟩), (false, ⟨false, 48284378317161801⟩), (true, ⟨false, 55275326097574903⟩), (true, ⟨false, 45168553042851427⟩), (true, ⟨false, 40115166515489689⟩), (true, ⟨false, 37588473251808820⟩), (true, ⟨false, 36325126619968385⟩), (true, ⟨false, 36009289962008276⟩), (true, ⟨false, 35851371633028222⟩), (true, ⟨false, 35772412468538195⟩), (true, ⟨false, 35732932886293181⟩), (true, ⟨false, 35713193095170674⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 19041550], [0, 0, 0, 18654749], [0, 0, 0, 18267948], [0, 0, 0, 17881147], [0, 0, 0, 17494345]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 64767103904454971⟩), (false, ⟨false, 54660330849731495⟩), (false, ⟨false, 49606944322369757⟩), (false, ⟨false, 48343597690529322⟩), (false, ⟨false, 48304118108284308⟩), (false, ⟨false, 48284378317161801⟩), (true, ⟨false, 55275326097574903⟩), (true, ⟨false, 45168553042851427⟩), (true, ⟨false, 40115166515489689⟩), (true, ⟨false, 37588473251808820⟩), (true, ⟨false, 36325126619968385⟩), (true, ⟨false, 36009289962008276⟩), (true, ⟨false, 35851371633028222⟩), (true, ⟨false, 35772412468538195⟩), (true, ⟨false, 35732932886293181⟩), (true, ⟨false, 35713193095170674⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17494345], [0, 0, 0, 17107544], [0, 0, 0, 16720743], [0, 0, 0, 16333942], [0, 0, 0, 15947141]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 78377262370810914⟩), (false, ⟨false, 73169116416908544⟩), (false, ⟨false, 70565043439957359⟩), (false, ⟨false, 69914025195719562⟩), (false, ⟨false, 69588516073600664⟩), (false, ⟨false, 69425761512541215⟩), (false, ⟨false, 69344384232011490⟩), (true, ⟨false, 41665167631218960⟩), (true, ⟨false, 31248875723414220⟩), (true, ⟨false, 26040729769511850⟩), (true, ⟨false, 24738693281036257⟩), (true, ⟨false, 24575938719976808⟩), (true, ⟨false, 24494561439447083⟩), (true, ⟨false, 24474217119314652⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 64960359199482562⟩), (false, ⟨false, 54851981703824672⟩), (false, ⟨false, 49797792955995727⟩), (false, ⟨false, 49481906159256418⟩), (false, ⟨false, 49323962760886763⟩), (false, ⟨false, 49244991061701936⟩), (true, ⟨false, 55082070802547312⟩), (true, ⟨false, 44973693306889422⟩), (true, ⟨false, 39919504559060477⟩), (true, ⟨false, 37392410185146005⟩), (true, ⟨false, 36760636591667387⟩), (true, ⟨false, 36444749794928078⟩), (true, ⟨false, 36286806396558423⟩), (true, ⟨false, 36267063471762216⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18897863], [0, 0, 0, 18514848], [0, 0, 0, 18131833], [0, 0, 0, 17748818], [0, 0, 0, 17365803]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 64960359199482562⟩), (false, ⟨false, 54851981703824672⟩), (false, ⟨false, 49797792955995727⟩), (false, ⟨false, 49481906159256418⟩), (false, ⟨false, 49323962760886763⟩), (false, ⟨false, 49244991061701936⟩), (true, ⟨false, 55082070802547312⟩), (true, ⟨false, 44973693306889422⟩), (true, ⟨false, 39919504559060477⟩), (true, ⟨false, 37392410185146005⟩), (true, ⟨false, 36760636591667387⟩), (true, ⟨false, 36444749794928078⟩), (true, ⟨false, 36286806396558423⟩), (true, ⟨false, 36267063471762216⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17365803], [0, 0, 0, 16982788], [0, 0, 0, 16599773], [0, 0, 0, 16216758], [0, 0, 0, 15833743]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))))

private theorem ok_bn_p37_218 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨124010, 800000⟩, lamU := ⟨136411, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_218 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_219 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 77246463211026299⟩), (false, ⟨false, 67911589927145451⟩), (false, ⟨false, 63244153285205027⟩), (false, ⟨false, 62077294124719921⟩), (false, ⟨false, 61931436729659282⟩), (false, ⟨false, 61913204555276702⟩), (true, ⟨false, 37339493135523390⟩), (true, ⟨false, 18669746567761695⟩), (true, ⟨false, 16336028246791483⟩), (true, ⟨false, 16044313456670206⟩), (true, ⟨false, 15971384759139887⟩), (true, ⟨false, 15934920410374727⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 77399321544682615⟩), (false, ⟨false, 68102662844215846⟩), (false, ⟨false, 63454333493982462⟩), (false, ⟨false, 62873292325203289⟩), (false, ⟨false, 62582771740813702⟩), (false, ⟨false, 62510141594716305⟩), (false, ⟨false, 62473826521667607⟩), (false, ⟨false, 62455668985143258⟩), (true, ⟨false, 37186634801867074⟩), (true, ⟨false, 18593317400933537⟩), (true, ⟨false, 16269152725816844⟩), (true, ⟨false, 16196522579719447⟩), (true, ⟨false, 16160207506670748⟩)], [(false, ⟨false, 62444808153970246⟩)], (.coupledZero 13)⟩, [], [4], 4, true⟩)) .leafJointInward))

private theorem ok_bn_p37_219 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨136411, 800000⟩, lamU := ⟨148812, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_219 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_220 : SlimCountTreeJ := .split 1 t_bn_p37_218 t_bn_p37_219

private theorem ok_bn_p37_220 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_220 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨124010, 800000⟩, lamU := ⟨136411, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨136411, 800000⟩, lamU := ⟨148812, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_218 ok_bn_p37_219

private def t_bn_p37_221 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15449476], [0, 0, 0, 14675874], [0, 0, 0, 13902272], [0, 0, 0, 13128670], [0, 0, 0, 12355068]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64758697809355304⟩), (false, ⟨false, 54641126780320228⟩), (false, ⟨false, 49582341265802690⟩), (false, ⟨false, 48949993076487997⟩), (false, ⟨false, 48870949552823660⟩), (false, ⟨false, 48851188671907576⟩), (true, ⟨false, 55283732192674571⟩), (true, ⟨false, 45166161163639495⟩), (true, ⟨false, 40107375649121957⟩), (true, ⟨false, 37577982891863188⟩), (true, ⟨false, 36313286513233803⟩), (true, ⟨false, 36293525632317718⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15957459], [0, 0, 0, 15183857], [0, 0, 0, 14410255], [0, 0, 0, 13636653], [0, 0, 0, 12863050]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64951319314367644⟩), (false, ⟨false, 54832171942374391⟩), (false, ⟨false, 52302385099376078⟩), (false, ⟨false, 51037491677876921⟩), (false, ⟨false, 50405044967127343⟩), (false, ⟨false, 50088821611752554⟩), (false, ⟨false, 49930709934065159⟩), (false, ⟨false, 49851654095221462⟩), (false, ⟨false, 49812126175799613⟩), (true, ⟨false, 55091110687662230⟩), (true, ⟨false, 44971963315668977⟩), (true, ⟨false, 39912389629672351⟩), (true, ⟨false, 37382602786674038⟩), (true, ⟨false, 37066379431299248⟩), (true, ⟨false, 36908267753611853⟩), (true, ⟨false, 36868739834190004⟩), (true, ⟨false, 36848975874479080⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15843924], [0, 0, 0, 15077894], [0, 0, 0, 14311864], [0, 0, 0, 13545834], [0, 0, 0, 12779804]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 77246463211026299⟩), (false, ⟨false, 67911589927145451⟩), (false, ⟨false, 63244153285205027⟩), (false, ⟨false, 62077294124719921⟩), (false, ⟨false, 61931436729659282⟩), (false, ⟨false, 61913204555276702⟩), (true, ⟨false, 37339493135523390⟩), (true, ⟨false, 18669746567761695⟩), (true, ⟨false, 16336028246791483⟩), (true, ⟨false, 16044313456670206⟩), (true, ⟨false, 15971384759139887⟩), (true, ⟨false, 15934920410374727⟩)], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 77399321544682615⟩), (false, ⟨false, 68102662844215846⟩), (false, ⟨false, 63454333493982462⟩), (false, ⟨false, 62873292325203289⟩), (false, ⟨false, 62582771740813702⟩), (false, ⟨false, 62510141594716305⟩), (false, ⟨false, 62473826521667607⟩), (false, ⟨false, 62455668985143258⟩), (true, ⟨false, 37186634801867074⟩), (true, ⟨false, 18593317400933537⟩), (true, ⟨false, 16269152725816844⟩), (true, ⟨false, 16196522579719447⟩), (true, ⟨false, 16160207506670748⟩)], [(false, ⟨false, 62444808153970246⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 22170781], [0, 0, 0, 21115679], [0, 0, 0, 20060578], [0, 0, 0, 19005476], [0, 0, 0, 17950375]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p37_221 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_221 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_222 : SlimCountTreeJ := .split 3 t_bn_p37_220 t_bn_p37_221

private theorem ok_bn_p37_222 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_222 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_220 ok_bn_p37_221

private def t_bn_p37_223 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_223 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_223 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_224 : SlimCountTreeJ := .split 2 t_bn_p37_222 t_bn_p37_223

private theorem ok_bn_p37_224 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_224 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_222 ok_bn_p37_223

private def t_bn_p37_225 : SlimCountTreeJ := .split 0 t_bn_p37_217 t_bn_p37_224

private theorem ok_bn_p37_225 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_225 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_217 ok_bn_p37_224

private def t_bn_p37_226 : SlimCountTreeJ := .split 1 t_bn_p37_212 t_bn_p37_225

private theorem ok_bn_p37_226 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_226 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_212 ok_bn_p37_225

private def t_bn_p37_227 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16847584], [0, 0, 0, 15761929], [0, 0, 0, 14676273], [0, 0, 0, 13590617], [0, 0, 0, 12504961]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16765176], [0, 0, 0, 15689457], [0, 0, 0, 14613737], [0, 0, 0, 13538018], [0, 0, 0, 12462299]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p37_227 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_227 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_228 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 767742], [0, 0, 0, 1605060], [0, 0, 0, 2442379], [0, 0, 0, 3279697], [0, 0, 0, 4117015]⟩) (.active ⟨[0, 0, 0, 2624665], [0, 0, 0, 1787347], [0, 0, 0, 950029], [0, 0, 0, 112711], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12667863], [0, 0, 0, 11582208], [0, 0, 0, 10496552], [0, 0, 0, 9410896], [0, 0, 0, 8325240]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[267784, 0, 0], [491677, 0, 0], [715570, 0, 0], [939464, 0, 0], [1163357, 0, 0]⟩)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12624924], [0, 0, 0, 11549204], [0, 0, 0, 10473485], [0, 0, 0, 9397766], [0, 0, 0, 8322046]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12462299], [0, 0, 0, 11386579], [0, 0, 0, 10310860], [0, 0, 0, 9235141], [0, 0, 0, 8159421]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [293435, 0, 0, 0], [1449028, 0, 0, 0], [2604621, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p37_228 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_228 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_229 : SlimCountTreeJ := .split 3 t_bn_p37_227 t_bn_p37_228

private theorem ok_bn_p37_229 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_229 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_227 ok_bn_p37_228

private def t_bn_p37_230 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_230 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_230 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_231 : SlimCountTreeJ := .split 2 t_bn_p37_229 t_bn_p37_230

private theorem ok_bn_p37_231 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_231 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_229 ok_bn_p37_230

private def t_bn_p37_232 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16676997], [0, 0, 0, 15611466], [0, 0, 0, 14545935], [0, 0, 0, 13480403], [0, 0, 0, 12414872]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16583174], [0, 0, 0, 15528073], [0, 0, 0, 14472972], [0, 0, 0, 13417870], [0, 0, 0, 12362769]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p37_232 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_232 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_233 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 716413], [0, 0, 0, 1556369], [0, 0, 0, 2396324], [0, 0, 0, 3236279], [0, 0, 0, 4076234]⟩) (.active ⟨[0, 0, 0, 2663149], [0, 0, 0, 1823193], [0, 0, 0, 983238], [0, 0, 0, 143283], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 696535], [0, 0, 0, 1537164], [0, 0, 0, 2377794], [0, 0, 0, 3218423], [0, 0, 0, 4059052]⟩) (.active ⟨[0, 0, 0, 2670520], [0, 0, 0, 1829890], [0, 0, 0, 989261], [0, 0, 0, 148632], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12577181], [0, 0, 0, 11511650], [0, 0, 0, 10446119], [0, 0, 0, 9380588], [0, 0, 0, 8315057]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12414872], [0, 0, 0, 11349341], [0, 0, 0, 10283810], [0, 0, 0, 9218279], [0, 0, 0, 8152748]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [279591, 0, 0, 0], [1436514, 0, 0, 0], [2593438, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 1080136], [0, 0, 0, 2237988], [0, 0, 0, 3395839], [0, 0, 0, 4553691], [0, 0, 0, 5711543]⟩) (.active ⟨[0, 0, 0, 2264274], [0, 0, 0, 1106422], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12362769], [0, 0, 0, 11307667], [0, 0, 0, 10252566], [0, 0, 0, 9197464], [0, 0, 0, 8142363]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [263766, 0, 0, 0], [1421617, 0, 0, 0], [2579469, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p37_233 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_233 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_234 : SlimCountTreeJ := .split 3 t_bn_p37_232 t_bn_p37_233

private theorem ok_bn_p37_234 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_234 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_232 ok_bn_p37_233

private def t_bn_p37_235 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11818768], [0, 0, 0, 11052738], [0, 0, 0, 10286708], [0, 0, 0, 9520678], [0, 0, 0, 8754648]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6452039], [0, 0, 0, 5880635], [0, 0, 0, 5309232], [0, 0, 0, 4737829], [0, 0, 0, 4166425]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward))

private theorem ok_bn_p37_235 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_235 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_236 : SlimCountTreeJ := .split 2 t_bn_p37_234 t_bn_p37_235

private theorem ok_bn_p37_236 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_236 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_234 ok_bn_p37_235

private def t_bn_p37_237 : SlimCountTreeJ := .split 0 t_bn_p37_231 t_bn_p37_236

private theorem ok_bn_p37_237 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_237 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_231 ok_bn_p37_236

private def t_bn_p37_238 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17191298], [0, 0, 0, 16105642], [0, 0, 0, 15019986], [0, 0, 0, 13934330], [0, 0, 0, 12848674]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17107280], [0, 0, 0, 16031561], [0, 0, 0, 14955842], [0, 0, 0, 13880122], [0, 0, 0, 12804403]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 76948888759261025⟩), (false, ⟨false, 67539621862438859⟩), (false, ⟨false, 62834988414027776⟩), (false, ⟨false, 61658830051925005⟩), (false, ⟨false, 61070750870873619⟩), (false, ⟨false, 60776711280347926⟩), (false, ⟨false, 60703201382716503⟩), (true, ⟨false, 37637067587288664⟩), (true, ⟨false, 18818533793644332⟩), (true, ⟨false, 16466217069438790⟩), (true, ⟨false, 15878137888387404⟩), (true, ⟨false, 15584098297861711⟩), (true, ⟨false, 15437078502598865⟩), (true, ⟨false, 15363568604967442⟩)], [(false, ⟨false, 60692756372847975⟩), (false, ⟨false, 60687533867913711⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 18274215], [0, 0, 0, 17188559], [0, 0, 0, 16102903], [0, 0, 0, 15017247], [0, 0, 0, 13931592]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 77096337426337264⟩), (false, ⟨false, 67723932696284157⟩), (false, ⟨false, 63037730331257604⟩), (false, ⟨false, 61866179740000965⟩), (false, ⟨false, 61573292092186805⟩), (false, ⟨false, 61426848268279725⟩), (false, ⟨false, 61353626356326185⟩), (false, ⟨false, 61335320878337800⟩), (true, ⟨false, 37489618920212425⟩), (true, ⟨false, 18744809460106212⟩), (true, ⟨false, 16401708277592935⟩), (true, ⟨false, 15815932981964616⟩), (true, ⟨false, 15669489158057536⟩)], [(false, ⟨false, 61330016043774271⟩), (false, ⟨false, 61324712504336368⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 13193062], [0, 0, 0, 12412063], [0, 0, 0, 11631064], [0, 0, 0, 10850065], [0, 0, 0, 10069066]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [3], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p37_238 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_238 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_239 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6935395], [0, 0, 0, 6349385], [0, 0, 0, 5763375], [0, 0, 0, 5177365], [0, 0, 0, 4591355]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [3], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12804403], [0, 0, 0, 12266543], [0, 0, 0, 11728684], [0, 0, 0, 11190824], [0, 0, 0, 10652964]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7734318], [0, 0, 0, 7343819], [0, 0, 0, 6953319], [0, 0, 0, 6562820], [0, 0, 0, 6172320]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 7032702], [0, 0, 0, 6446692], [0, 0, 0, 5860682], [0, 0, 0, 5274672], [0, 0, 0, 4688662]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 77096337426337264⟩), (false, ⟨false, 67723932696284157⟩), (false, ⟨false, 63037730331257604⟩), (false, ⟨false, 61866179740000965⟩), (false, ⟨false, 61573292092186805⟩), (false, ⟨false, 61426848268279725⟩), (false, ⟨false, 61353626356326185⟩), (false, ⟨false, 61335320878337800⟩), (true, ⟨false, 37489618920212425⟩), (true, ⟨false, 18744809460106212⟩), (true, ⟨false, 16401708277592935⟩), (true, ⟨false, 15815932981964616⟩), (true, ⟨false, 15669489158057536⟩)], [(false, ⟨false, 61330016043774271⟩), (false, ⟨false, 61324712504336368⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 7486011], [0, 0, 0, 6905364], [0, 0, 0, 6324718], [0, 0, 0, 5744071], [0, 0, 0, 5163425]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p37_239 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_239 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_240 : SlimCountTreeJ := .split 3 t_bn_p37_238 t_bn_p37_239

private theorem ok_bn_p37_240 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_240 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_238 ok_bn_p37_239

private def t_bn_p37_241 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_241 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_241 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_242 : SlimCountTreeJ := .split 2 t_bn_p37_240 t_bn_p37_241

private theorem ok_bn_p37_242 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_242 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_240 ok_bn_p37_241

private def t_bn_p37_243 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17017413], [0, 0, 0, 15951882], [0, 0, 0, 14886351], [0, 0, 0, 13820820], [0, 0, 0, 12755289]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9088644], [0, 0, 0, 8513497], [0, 0, 0, 7938350], [0, 0, 0, 7363203], [0, 0, 0, 6788056]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16921826], [0, 0, 0, 15866725], [0, 0, 0, 14811623], [0, 0, 0, 13756522], [0, 0, 0, 12701421]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64951319314367644⟩), (false, ⟨false, 54832171942374391⟩), (false, ⟨false, 52302385099376078⟩), (false, ⟨false, 51037491677876921⟩), (false, ⟨false, 50405044967127343⟩), (false, ⟨false, 50088821611752554⟩), (false, ⟨false, 49930709934065159⟩), (false, ⟨false, 49851654095221462⟩), (false, ⟨false, 49812126175799613⟩), (true, ⟨false, 55091110687662230⟩), (true, ⟨false, 44971963315668977⟩), (true, ⟨false, 39912389629672351⟩), (true, ⟨false, 37382602786674038⟩), (true, ⟨false, 37066379431299248⟩), (true, ⟨false, 36908267753611853⟩), (true, ⟨false, 36868739834190004⟩), (true, ⟨false, 36848975874479080⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17602429], [0, 0, 0, 16547328], [0, 0, 0, 15492226], [0, 0, 0, 14437125], [0, 0, 0, 13382024]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 77246463211026299⟩), (false, ⟨false, 67911589927145451⟩), (false, ⟨false, 63244153285205027⟩), (false, ⟨false, 62077294124719921⟩), (false, ⟨false, 61931436729659282⟩), (false, ⟨false, 61913204555276702⟩), (true, ⟨false, 37339493135523390⟩), (true, ⟨false, 18669746567761695⟩), (true, ⟨false, 16336028246791483⟩), (true, ⟨false, 16044313456670206⟩), (true, ⟨false, 15971384759139887⟩), (true, ⟨false, 15934920410374727⟩)], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77246463211026299⟩), (false, ⟨false, 67911589927145451⟩), (false, ⟨false, 63244153285205027⟩), (false, ⟨false, 62077294124719921⟩), (false, ⟨false, 61931436729659282⟩), (false, ⟨false, 61913204555276702⟩), (true, ⟨false, 37339493135523390⟩), (true, ⟨false, 18669746567761695⟩), (true, ⟨false, 16336028246791483⟩), (true, ⟨false, 16044313456670206⟩), (true, ⟨false, 15971384759139887⟩), (true, ⟨false, 15934920410374727⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15932586], [0, 0, 0, 15399821], [0, 0, 0, 14867055], [0, 0, 0, 14334290], [0, 0, 0, 13801524]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [3], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 77399321544682615⟩), (false, ⟨false, 68102662844215846⟩), (false, ⟨false, 63454333493982462⟩), (false, ⟨false, 62873292325203289⟩), (false, ⟨false, 62582771740813702⟩), (false, ⟨false, 62510141594716305⟩), (false, ⟨false, 62473826521667607⟩), (false, ⟨false, 62455668985143258⟩), (true, ⟨false, 37186634801867074⟩), (true, ⟨false, 18593317400933537⟩), (true, ⟨false, 16269152725816844⟩), (true, ⟨false, 16196522579719447⟩), (true, ⟨false, 16160207506670748⟩)], [(false, ⟨false, 62444808153970246⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 17950375], [0, 0, 0, 17422824], [0, 0, 0, 16895273], [0, 0, 0, 16367723], [0, 0, 0, 15840172]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77399321544682615⟩), (false, ⟨false, 68102662844215846⟩), (false, ⟨false, 63454333493982462⟩), (false, ⟨false, 62873292325203289⟩), (false, ⟨false, 62582771740813702⟩), (false, ⟨false, 62510141594716305⟩), (false, ⟨false, 62473826521667607⟩), (false, ⟨false, 62455668985143258⟩), (true, ⟨false, 37186634801867074⟩), (true, ⟨false, 18593317400933537⟩), (true, ⟨false, 16269152725816844⟩), (true, ⟨false, 16196522579719447⟩), (true, ⟨false, 16160207506670748⟩)], [(false, ⟨false, 62444808153970246⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 15840172], [0, 0, 0, 15312621], [0, 0, 0, 14785071], [0, 0, 0, 14257520], [0, 0, 0, 13729969]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [3], 3, true⟩))) .leafJointInward)))

private theorem ok_bn_p37_243 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_243 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_244 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12755289], [0, 0, 0, 12222523], [0, 0, 0, 11689758], [0, 0, 0, 11156992], [0, 0, 0, 10624227]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7713454], [0, 0, 0, 7326653], [0, 0, 0, 6939852], [0, 0, 0, 6553051], [0, 0, 0, 6166250]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9130280], [0, 0, 0, 8356678], [0, 0, 0, 7583076], [0, 0, 0, 6809474], [0, 0, 0, 6035871]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [249914, 0, 0, 0], [1089869, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12701421], [0, 0, 0, 12173870], [0, 0, 0, 11646319], [0, 0, 0, 11118768], [0, 0, 0, 10591218]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7689489], [0, 0, 0, 7306474], [0, 0, 0, 6923459], [0, 0, 0, 6540444], [0, 0, 0, 6157429]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9091457], [0, 0, 0, 8325427], [0, 0, 0, 7559397], [0, 0, 0, 6793367], [0, 0, 0, 6027337]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [242187, 0, 0, 0], [1082816, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9389581], [0, 0, 0, 9002780], [0, 0, 0, 8615979], [0, 0, 0, 8229178], [0, 0, 0, 7842377]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77246463211026299⟩), (false, ⟨false, 67911589927145451⟩), (false, ⟨false, 63244153285205027⟩), (false, ⟨false, 62077294124719921⟩), (false, ⟨false, 61931436729659282⟩), (false, ⟨false, 61913204555276702⟩), (true, ⟨false, 37339493135523390⟩), (true, ⟨false, 18669746567761695⟩), (true, ⟨false, 16336028246791483⟩), (true, ⟨false, 16044313456670206⟩), (true, ⟨false, 15971384759139887⟩), (true, ⟨false, 15934920410374727⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 6299425], [0, 0, 0, 6011851], [0, 0, 0, 5724278], [0, 0, 0, 5436704], [0, 0, 0, 5149130]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9349449], [0, 0, 0, 8966434], [0, 0, 0, 8583419], [0, 0, 0, 8200404], [0, 0, 0, 7817389]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77399321544682615⟩), (false, ⟨false, 68102662844215846⟩), (false, ⟨false, 63454333493982462⟩), (false, ⟨false, 62873292325203289⟩), (false, ⟨false, 62582771740813702⟩), (false, ⟨false, 62510141594716305⟩), (false, ⟨false, 62473826521667607⟩), (false, ⟨false, 62455668985143258⟩), (true, ⟨false, 37186634801867074⟩), (true, ⟨false, 18593317400933537⟩), (true, ⟨false, 16269152725816844⟩), (true, ⟨false, 16196522579719447⟩), (true, ⟨false, 16160207506670748⟩)], [(false, ⟨false, 62444808153970246⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 6272061], [0, 0, 0, 5987302], [0, 0, 0, 5702543], [0, 0, 0, 5417784], [0, 0, 0, 5133026]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward)))

private theorem ok_bn_p37_244 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_244 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_245 : SlimCountTreeJ := .split 3 t_bn_p37_243 t_bn_p37_244

private theorem ok_bn_p37_245 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_245 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_243 ok_bn_p37_244

private def t_bn_p37_246 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_246 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_246 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_247 : SlimCountTreeJ := .split 2 t_bn_p37_245 t_bn_p37_246

private theorem ok_bn_p37_247 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_247 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_245 ok_bn_p37_246

private def t_bn_p37_248 : SlimCountTreeJ := .split 0 t_bn_p37_242 t_bn_p37_247

private theorem ok_bn_p37_248 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_248 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_242 ok_bn_p37_247

private def t_bn_p37_249 : SlimCountTreeJ := .split 1 t_bn_p37_237 t_bn_p37_248

private theorem ok_bn_p37_249 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_249 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_237 ok_bn_p37_248

private def t_bn_p37_250 : SlimCountTreeJ := .split 3 t_bn_p37_226 t_bn_p37_249

private theorem ok_bn_p37_250 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_250 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_226 ok_bn_p37_249

private def t_bn_p37_251 : SlimCountTreeJ :=
  (.split 0 (.split 3 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 75867615954338914⟩), (false, ⟨false, 59236682585973618⟩), (false, ⟨false, 57157815914927956⟩), (false, ⟨false, 56118382579405125⟩), (false, ⟨false, 55598665911643709⟩), (false, ⟨false, 55468736744703355⟩), (false, ⟨false, 55403772161233178⟩), (false, ⟨false, 55371289869498089⟩), (false, ⟨false, 55355048723630545⟩), (true, ⟨false, 33261866736730591⟩), (true, ⟨false, 16630933368365295⟩), (true, ⟨false, 12473200026273971⟩), (true, ⟨false, 10394333355228309⟩), (true, ⟨false, 9354900019705478⟩), (true, ⟨false, 8835183351944062⟩), (true, ⟨false, 8770218768473885⟩), (true, ⟨false, 8737736476738796⟩), (true, ⟨false, 8721495330871252⟩)], [(false, ⟨false, 54956633114067350⟩), (false, ⟨false, 54757425309285753⟩), (false, ⟨false, 54657821406894954⟩), (false, ⟨false, 54632920431297254⟩), (false, ⟨false, 54620469943498404⟩), (false, ⟨false, 54614244699598979⟩), (false, ⟨false, 54611132077649267⟩), (false, ⟨false, 54599408070950008⟩), (false, ⟨false, 54593546067600378⟩), (false, ⟨false, 54590615065925563⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 75867615954338914⟩), (false, ⟨false, 59236682585973618⟩), (false, ⟨false, 57157815914927956⟩), (false, ⟨false, 56118382579405125⟩), (false, ⟨false, 55598665911643709⟩), (false, ⟨false, 55468736744703355⟩), (false, ⟨false, 55403772161233178⟩), (false, ⟨false, 55371289869498089⟩), (false, ⟨false, 55355048723630545⟩), (true, ⟨false, 33261866736730591⟩), (true, ⟨false, 16630933368365295⟩), (true, ⟨false, 12473200026273971⟩), (true, ⟨false, 10394333355228309⟩), (true, ⟨false, 9354900019705478⟩), (true, ⟨false, 8835183351944062⟩), (true, ⟨false, 8770218768473885⟩), (true, ⟨false, 8737736476738796⟩), (true, ⟨false, 8721495330871252⟩)], [(false, ⟨false, 54956633114067350⟩), (false, ⟨false, 54757425309285753⟩), (false, ⟨false, 54657821406894954⟩), (false, ⟨false, 54632920431297254⟩), (false, ⟨false, 54620469943498404⟩), (false, ⟨false, 54614244699598979⟩), (false, ⟨false, 54611132077649267⟩), (false, ⟨false, 54599408070950008⟩), (false, ⟨false, 54593546067600378⟩), (false, ⟨false, 54590615065925563⟩)], (.coupledZero 12)⟩, [], [3], 3, true⟩)) .leafJointInward) .leafJointInward)) (.split 3 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76191516843504277⟩), (false, ⟨false, 59722533919721663⟩), (false, ⟨false, 57663911054248836⟩), (false, ⟨false, 56634599621512422⟩), (false, ⟨false, 56505935692420370⟩), (false, ⟨false, 56473769710147357⟩), (true, ⟨false, 32937965847565227⟩), (true, ⟨false, 16468982923782613⟩), (true, ⟨false, 12351737192836959⟩), (true, ⟨false, 10293114327364132⟩), (true, ⟨false, 9263802894627719⟩), (true, ⟨false, 9135138965535667⟩)], [(false, ⟨false, 56060637875328347⟩), (false, ⟨false, 55854071957918842⟩), (false, ⟨false, 55802430478566465⟩), (false, ⟨false, 55776609738890277⟩), (false, ⟨false, 55763699369052183⟩), (false, ⟨false, 55757244184133136⟩), (false, ⟨false, 55754016591673612⟩), (false, ⟨false, 55747912848706944⟩), (false, ⟨false, 55744860977223610⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75168358827374462⟩), (false, ⟨false, 60916033723267032⟩), (false, ⟨false, 53789871171213317⟩), (false, ⟨false, 50226789895186460⟩), (false, ⟨false, 49336019576179745⟩), (false, ⟨false, 48890634416676388⟩), (false, ⟨false, 48667941836924709⟩), (false, ⟨false, 48612268691986789⟩), (true, ⟨false, 28504650208214859⟩), (true, ⟨false, 14252325104107429⟩), (true, ⟨false, 7126162552053714⟩), (true, ⟨false, 3563081276026857⟩), (true, ⟨false, 1781540638013428⟩), (true, ⟨false, 1336155478510071⟩), (true, ⟨false, 1224809188634231⟩), (true, ⟨false, 1210890902399751⟩)], [(false, ⟨false, 47637988655573196⟩), (false, ⟨false, 47150848637366399⟩), (false, ⟨false, 46907278628263001⟩), (false, ⟨false, 46785493623711302⟩), (false, ⟨false, 46724601121435452⟩), (false, ⟨false, 46694154870297527⟩), (false, ⟨false, 46678931744728565⟩), (false, ⟨false, 46671320181944084⟩), (false, ⟨false, 46667514400551843⟩), (false, ⟨false, 46665611509855723⟩), (false, ⟨false, 46664660064507663⟩), (false, ⟨false, 46664184341833633⟩), (true, ⟨false, 605445451199875⟩), (true, ⟨false, 302722725599937⟩), (true, ⟨false, 151361362799968⟩), (true, ⟨false, 75680681399984⟩), (true, ⟨false, 37840340699992⟩), (true, ⟨false, 18920170349996⟩), (true, ⟨false, 9460085174998⟩), (true, ⟨false, 4730042587499⟩), (true, ⟨false, 2365021293749⟩), (true, ⟨false, 1182510646874⟩), (true, ⟨false, 591255323437⟩), (true, ⟨false, 295627661718⟩), (false, ⟨false, 46663946480496618⟩), (false, ⟨false, 46663827549828110⟩), (false, ⟨false, 46663768084493856⟩), (false, ⟨false, 46663738351826729⟩), (false, ⟨false, 46663723485493166⟩), (false, ⟨false, 46663716052326384⟩), (false, ⟨false, 46663712335742993⟩), (false, ⟨false, 46663710477451298⟩), (false, ⟨false, 46663709548305450⟩), (false, ⟨false, 46663709083732526⟩), (false, ⟨false, 46663708851446064⟩), (false, ⟨false, 46663708735302833⟩), (true, ⟨false, 147813830859⟩), (true, ⟨false, 73906915429⟩), (true, ⟨false, 36953457714⟩), (true, ⟨false, 18476728857⟩), (true, ⟨false, 9238364428⟩), (true, ⟨false, 4619182214⟩), (true, ⟨false, 2309591107⟩), (true, ⟨false, 1154795553⟩), (true, ⟨false, 577397776⟩), (true, ⟨false, 288698888⟩), (true, ⟨false, 144349444⟩), (true, ⟨false, 72174722⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76191516843504277⟩), (false, ⟨false, 59722533919721663⟩), (false, ⟨false, 57663911054248836⟩), (false, ⟨false, 56634599621512422⟩), (false, ⟨false, 56505935692420370⟩), (false, ⟨false, 56473769710147357⟩), (true, ⟨false, 32937965847565227⟩), (true, ⟨false, 16468982923782613⟩), (true, ⟨false, 12351737192836959⟩), (true, ⟨false, 10293114327364132⟩), (true, ⟨false, 9263802894627719⟩), (true, ⟨false, 9135138965535667⟩)], [(false, ⟨false, 56060637875328347⟩), (false, ⟨false, 55854071957918842⟩), (false, ⟨false, 55802430478566465⟩), (false, ⟨false, 55776609738890277⟩), (false, ⟨false, 55763699369052183⟩), (false, ⟨false, 55757244184133136⟩), (false, ⟨false, 55754016591673612⟩), (false, ⟨false, 55747912848706944⟩), (false, ⟨false, 55744860977223610⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75168358827374462⟩), (false, ⟨false, 60916033723267032⟩), (false, ⟨false, 53789871171213317⟩), (false, ⟨false, 50226789895186460⟩), (false, ⟨false, 49336019576179745⟩), (false, ⟨false, 48890634416676388⟩), (false, ⟨false, 48667941836924709⟩), (false, ⟨false, 48612268691986789⟩), (true, ⟨false, 28504650208214859⟩), (true, ⟨false, 14252325104107429⟩), (true, ⟨false, 7126162552053714⟩), (true, ⟨false, 3563081276026857⟩), (true, ⟨false, 1781540638013428⟩), (true, ⟨false, 1336155478510071⟩), (true, ⟨false, 1224809188634231⟩), (true, ⟨false, 1210890902399751⟩)], [(false, ⟨false, 47637988655573196⟩), (false, ⟨false, 47150848637366399⟩), (false, ⟨false, 46907278628263001⟩), (false, ⟨false, 46785493623711302⟩), (false, ⟨false, 46724601121435452⟩), (false, ⟨false, 46694154870297527⟩), (false, ⟨false, 46678931744728565⟩), (false, ⟨false, 46671320181944084⟩), (false, ⟨false, 46667514400551843⟩), (false, ⟨false, 46665611509855723⟩), (false, ⟨false, 46664660064507663⟩), (false, ⟨false, 46664184341833633⟩), (true, ⟨false, 605445451199875⟩), (true, ⟨false, 302722725599937⟩), (true, ⟨false, 151361362799968⟩), (true, ⟨false, 75680681399984⟩), (true, ⟨false, 37840340699992⟩), (true, ⟨false, 18920170349996⟩), (true, ⟨false, 9460085174998⟩), (true, ⟨false, 4730042587499⟩), (true, ⟨false, 2365021293749⟩), (true, ⟨false, 1182510646874⟩), (true, ⟨false, 591255323437⟩), (true, ⟨false, 295627661718⟩), (false, ⟨false, 46663946480496618⟩), (false, ⟨false, 46663827549828110⟩), (false, ⟨false, 46663768084493856⟩), (false, ⟨false, 46663738351826729⟩), (false, ⟨false, 46663723485493166⟩), (false, ⟨false, 46663716052326384⟩), (false, ⟨false, 46663712335742993⟩), (false, ⟨false, 46663710477451298⟩), (false, ⟨false, 46663709548305450⟩), (false, ⟨false, 46663709083732526⟩), (false, ⟨false, 46663708851446064⟩), (false, ⟨false, 46663708735302833⟩), (true, ⟨false, 147813830859⟩), (true, ⟨false, 73906915429⟩), (true, ⟨false, 36953457714⟩), (true, ⟨false, 18476728857⟩), (true, ⟨false, 9238364428⟩), (true, ⟨false, 4619182214⟩), (true, ⟨false, 2309591107⟩), (true, ⟨false, 1154795553⟩), (true, ⟨false, 577397776⟩), (true, ⟨false, 288698888⟩), (true, ⟨false, 144349444⟩), (true, ⟨false, 72174722⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) .leafJointInward)))

private theorem ok_bn_p37_251 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_251 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_252 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_252 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨86807, 400000⟩, lamU := ⟨99208, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_252 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_253 : SlimCountTreeJ := .split 1 t_bn_p37_251 t_bn_p37_252

private theorem ok_bn_p37_253 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_253 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨86807, 400000⟩, lamU := ⟨99208, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_251 ok_bn_p37_252

private def t_bn_p37_254 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 75867615954338914⟩), (false, ⟨false, 59236682585973618⟩), (false, ⟨false, 57157815914927956⟩), (false, ⟨false, 56118382579405125⟩), (false, ⟨false, 55598665911643709⟩), (false, ⟨false, 55468736744703355⟩), (false, ⟨false, 55403772161233178⟩), (false, ⟨false, 55371289869498089⟩), (false, ⟨false, 55355048723630545⟩), (true, ⟨false, 33261866736730591⟩), (true, ⟨false, 16630933368365295⟩), (true, ⟨false, 12473200026273971⟩), (true, ⟨false, 10394333355228309⟩), (true, ⟨false, 9354900019705478⟩), (true, ⟨false, 8835183351944062⟩), (true, ⟨false, 8770218768473885⟩), (true, ⟨false, 8737736476738796⟩), (true, ⟨false, 8721495330871252⟩)], [(false, ⟨false, 54956633114067350⟩), (false, ⟨false, 54757425309285753⟩), (false, ⟨false, 54657821406894954⟩), (false, ⟨false, 54632920431297254⟩), (false, ⟨false, 54620469943498404⟩), (false, ⟨false, 54614244699598979⟩), (false, ⟨false, 54611132077649267⟩), (false, ⟨false, 54599408070950008⟩), (false, ⟨false, 54593546067600378⟩), (false, ⟨false, 54590615065925563⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 18382742], [0, 0, 0, 17303413], [0, 0, 0, 16224084], [0, 0, 0, 15144755], [0, 0, 0, 14065426]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 75918159327576736⟩), (false, ⟨false, 59312497645830352⟩), (false, ⟨false, 55161082225393756⟩), (false, ⟨false, 54123228370284607⟩), (false, ⟨false, 53604301442730032⟩), (false, ⟨false, 53588084976243951⟩), (true, ⟨false, 33211323363492768⟩), (true, ⟨false, 16605661681746384⟩), (true, ⟨false, 8302830840873192⟩), (true, ⟨false, 7783903913318617⟩), (true, ⟨false, 7524440449541330⟩), (true, ⟨false, 7394708717652686⟩), (true, ⟨false, 7329842851708364⟩)], [(false, ⟨false, 53248045944613951⟩), (false, ⟨false, 53078026428798951⟩), (false, ⟨false, 52993016670891451⟩), (false, ⟨false, 52950511791937701⟩), (false, ⟨false, 52929259352460826⟩), (false, ⟨false, 52918633132722389⟩), (false, ⟨false, 52913320022853170⟩), (false, ⟨false, 52910663467918561⟩), (false, ⟨false, 52751228663171145⟩), (false, ⟨false, 52671511260797437⟩), (false, ⟨false, 52631652559610583⟩), (false, ⟨false, 52611723209017156⟩), (false, ⟨false, 52606740871368799⟩), (false, ⟨false, 52604249702544620⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76078142132706618⟩), (false, ⟨false, 59552471853525175⟩), (false, ⟨false, 55421054283729814⟩), (false, ⟨false, 54388199891280973⟩), (false, ⟨false, 54259093092224868⟩), (false, ⟨false, 54226816392460841⟩), (true, ⟨false, 33051340558362886⟩), (true, ⟨false, 16525670279181443⟩), (true, ⟨false, 8262835139590721⟩), (true, ⟨false, 7746407943366300⟩), (true, ⟨false, 7617301144310195⟩), (true, ⟨false, 7601162794428181⟩)], [(false, ⟨false, 53876815929394681⟩), (false, ⟨false, 53701815697861601⟩), (false, ⟨false, 53614315582095061⟩), (false, ⟨false, 53570565524211791⟩), (false, ⟨false, 53548690495270156⟩), (false, ⟨false, 53537752980799338⟩), (false, ⟨false, 53532284223563929⟩), (false, ⟨false, 53529549844946225⟩), (false, ⟨false, 53365444403218061⟩), (false, ⟨false, 53324418042786020⟩), (false, ⟨false, 53303904862569999⟩), (false, ⟨false, 53293648272461989⟩), (false, ⟨false, 53288519977407984⟩), (false, ⟨false, 53285955829880981⟩)], (.coupledZero 13)⟩, [], [4], 4, true⟩))) .leafJointInward) .leafJointInward))

private theorem ok_bn_p37_254 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_254 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_255 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76191516843504277⟩), (false, ⟨false, 59722533919721663⟩), (false, ⟨false, 57663911054248836⟩), (false, ⟨false, 56634599621512422⟩), (false, ⟨false, 56505935692420370⟩), (false, ⟨false, 56473769710147357⟩), (true, ⟨false, 32937965847565227⟩), (true, ⟨false, 16468982923782613⟩), (true, ⟨false, 12351737192836959⟩), (true, ⟨false, 10293114327364132⟩), (true, ⟨false, 9263802894627719⟩), (true, ⟨false, 9135138965535667⟩)], [(false, ⟨false, 56060637875328347⟩), (false, ⟨false, 55854071957918842⟩), (false, ⟨false, 55802430478566465⟩), (false, ⟨false, 55776609738890277⟩), (false, ⟨false, 55763699369052183⟩), (false, ⟨false, 55757244184133136⟩), (false, ⟨false, 55754016591673612⟩), (false, ⟨false, 55747912848706944⟩), (false, ⟨false, 55744860977223610⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 13183219], [0, 0, 0, 12414652], [0, 0, 0, 11646085], [0, 0, 0, 10877519], [0, 0, 0, 10108952]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75168358827374462⟩), (false, ⟨false, 60916033723267032⟩), (false, ⟨false, 53789871171213317⟩), (false, ⟨false, 50226789895186460⟩), (false, ⟨false, 49336019576179745⟩), (false, ⟨false, 48890634416676388⟩), (false, ⟨false, 48667941836924709⟩), (false, ⟨false, 48612268691986789⟩), (true, ⟨false, 28504650208214859⟩), (true, ⟨false, 14252325104107429⟩), (true, ⟨false, 7126162552053714⟩), (true, ⟨false, 3563081276026857⟩), (true, ⟨false, 1781540638013428⟩), (true, ⟨false, 1336155478510071⟩), (true, ⟨false, 1224809188634231⟩), (true, ⟨false, 1210890902399751⟩)], [(false, ⟨false, 47637988655573196⟩), (false, ⟨false, 47150848637366399⟩), (false, ⟨false, 46907278628263001⟩), (false, ⟨false, 46785493623711302⟩), (false, ⟨false, 46724601121435452⟩), (false, ⟨false, 46694154870297527⟩), (false, ⟨false, 46678931744728565⟩), (false, ⟨false, 46671320181944084⟩), (false, ⟨false, 46667514400551843⟩), (false, ⟨false, 46665611509855723⟩), (false, ⟨false, 46664660064507663⟩), (false, ⟨false, 46664184341833633⟩), (true, ⟨false, 605445451199875⟩), (true, ⟨false, 302722725599937⟩), (true, ⟨false, 151361362799968⟩), (true, ⟨false, 75680681399984⟩), (true, ⟨false, 37840340699992⟩), (true, ⟨false, 18920170349996⟩), (true, ⟨false, 9460085174998⟩), (true, ⟨false, 4730042587499⟩), (true, ⟨false, 2365021293749⟩), (true, ⟨false, 1182510646874⟩), (true, ⟨false, 591255323437⟩), (true, ⟨false, 295627661718⟩), (false, ⟨false, 46663946480496618⟩), (false, ⟨false, 46663827549828110⟩), (false, ⟨false, 46663768084493856⟩), (false, ⟨false, 46663738351826729⟩), (false, ⟨false, 46663723485493166⟩), (false, ⟨false, 46663716052326384⟩), (false, ⟨false, 46663712335742993⟩), (false, ⟨false, 46663710477451298⟩), (false, ⟨false, 46663709548305450⟩), (false, ⟨false, 46663709083732526⟩), (false, ⟨false, 46663708851446064⟩), (false, ⟨false, 46663708735302833⟩), (true, ⟨false, 147813830859⟩), (true, ⟨false, 73906915429⟩), (true, ⟨false, 36953457714⟩), (true, ⟨false, 18476728857⟩), (true, ⟨false, 9238364428⟩), (true, ⟨false, 4619182214⟩), (true, ⟨false, 2309591107⟩), (true, ⟨false, 1154795553⟩), (true, ⟨false, 577397776⟩), (true, ⟨false, 288698888⟩), (true, ⟨false, 144349444⟩), (true, ⟨false, 72174722⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 76241021502553964⟩), (false, ⟨false, 59796790908296194⟩), (false, ⟨false, 55685733259731751⟩), (false, ⟨false, 55171851053661195⟩), (false, ⟨false, 54914909950625917⟩), (false, ⟨false, 54850674674867097⟩), (false, ⟨false, 54818557036987687⟩), (true, ⟨false, 32888461188515540⟩), (true, ⟨false, 16444230594257770⟩), (true, ⟨false, 8222115297128885⟩), (true, ⟨false, 7965174194093607⟩), (true, ⟨false, 7836703642575968⟩)], [(false, ⟨false, 54460244639395522⟩), (false, ⟨false, 54281088440599440⟩), (false, ⟨false, 54191510341201399⟩), (false, ⟨false, 54146721291502378⟩), (false, ⟨false, 54124326766652868⟩), (false, ⟨false, 54113129504228113⟩), (false, ⟨false, 54107530873015735⟩), (false, ⟨false, 54104731557409546⟩), (false, ⟨false, 54020730219570709⟩), (false, ⟨false, 53978729550651290⟩), (false, ⟨false, 53957729216191581⟩), (false, ⟨false, 53947229048961726⟩), (false, ⟨false, 53941978965346799⟩), (false, ⟨false, 53939353923539335⟩)], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76406857292206858⟩), (false, ⟨false, 60045544592775534⟩), (false, ⟨false, 55955216417917703⟩), (false, ⟨false, 55443925396060474⟩), (false, ⟨false, 55380014018328320⟩), (false, ⟨false, 55364036173895281⟩), (true, ⟨false, 32722625398862647⟩), (true, ⟨false, 16361312699431323⟩), (true, ⟨false, 8180656349715661⟩), (true, ⟨false, 8052833594251353⟩), (true, ⟨false, 8020877905385276⟩)], [(false, ⟨false, 54999042290128060⟩), (false, ⟨false, 54816545348244449⟩), (false, ⟨false, 54725296877302644⟩), (false, ⟨false, 54679672641831741⟩), (false, ⟨false, 54656860524096290⟩), (false, ⟨false, 54645454465228564⟩), (false, ⟨false, 54639751435794701⟩), (false, ⟨false, 54636899921077770⟩), (false, ⟨false, 54551332202111101⟩), (false, ⟨false, 54508548342627767⟩), (false, ⟨false, 54487156412886100⟩), (false, ⟨false, 54476460448015266⟩), (false, ⟨false, 54471112465579849⟩), (false, ⟨false, 54468438474362141⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 10087435], [0, 0, 0, 9321405], [0, 0, 0, 8555375], [0, 0, 0, 7789345], [0, 0, 0, 7023315]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 75168358827374462⟩), (false, ⟨false, 60916033723267032⟩), (false, ⟨false, 53789871171213317⟩), (false, ⟨false, 50226789895186460⟩), (false, ⟨false, 49336019576179745⟩), (false, ⟨false, 48890634416676388⟩), (false, ⟨false, 48667941836924709⟩), (false, ⟨false, 48612268691986789⟩), (true, ⟨false, 28504650208214859⟩), (true, ⟨false, 14252325104107429⟩), (true, ⟨false, 7126162552053714⟩), (true, ⟨false, 3563081276026857⟩), (true, ⟨false, 1781540638013428⟩), (true, ⟨false, 1336155478510071⟩), (true, ⟨false, 1224809188634231⟩), (true, ⟨false, 1210890902399751⟩)], [(false, ⟨false, 47637988655573196⟩), (false, ⟨false, 47150848637366399⟩), (false, ⟨false, 46907278628263001⟩), (false, ⟨false, 46785493623711302⟩), (false, ⟨false, 46724601121435452⟩), (false, ⟨false, 46694154870297527⟩), (false, ⟨false, 46678931744728565⟩), (false, ⟨false, 46671320181944084⟩), (false, ⟨false, 46667514400551843⟩), (false, ⟨false, 46665611509855723⟩), (false, ⟨false, 46664660064507663⟩), (false, ⟨false, 46664184341833633⟩), (true, ⟨false, 605445451199875⟩), (true, ⟨false, 302722725599937⟩), (true, ⟨false, 151361362799968⟩), (true, ⟨false, 75680681399984⟩), (true, ⟨false, 37840340699992⟩), (true, ⟨false, 18920170349996⟩), (true, ⟨false, 9460085174998⟩), (true, ⟨false, 4730042587499⟩), (true, ⟨false, 2365021293749⟩), (true, ⟨false, 1182510646874⟩), (true, ⟨false, 591255323437⟩), (true, ⟨false, 295627661718⟩), (false, ⟨false, 46663946480496618⟩), (false, ⟨false, 46663827549828110⟩), (false, ⟨false, 46663768084493856⟩), (false, ⟨false, 46663738351826729⟩), (false, ⟨false, 46663723485493166⟩), (false, ⟨false, 46663716052326384⟩), (false, ⟨false, 46663712335742993⟩), (false, ⟨false, 46663710477451298⟩), (false, ⟨false, 46663709548305450⟩), (false, ⟨false, 46663709083732526⟩), (false, ⟨false, 46663708851446064⟩), (false, ⟨false, 46663708735302833⟩), (true, ⟨false, 147813830859⟩), (true, ⟨false, 73906915429⟩), (true, ⟨false, 36953457714⟩), (true, ⟨false, 18476728857⟩), (true, ⟨false, 9238364428⟩), (true, ⟨false, 4619182214⟩), (true, ⟨false, 2309591107⟩), (true, ⟨false, 1154795553⟩), (true, ⟨false, 577397776⟩), (true, ⟨false, 288698888⟩), (true, ⟨false, 144349444⟩), (true, ⟨false, 72174722⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) .leafJointInward))

private theorem ok_bn_p37_255 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_255 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_256 : SlimCountTreeJ := .split 0 t_bn_p37_254 t_bn_p37_255

private theorem ok_bn_p37_256 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_256 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_254 ok_bn_p37_255

private def t_bn_p37_257 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_257 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨86807, 400000⟩, lamU := ⟨99208, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_257 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_258 : SlimCountTreeJ := .split 1 t_bn_p37_256 t_bn_p37_257

private theorem ok_bn_p37_258 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_258 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨86807, 400000⟩, lamU := ⟨99208, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_256 ok_bn_p37_257

private def t_bn_p37_259 : SlimCountTreeJ := .split 3 t_bn_p37_253 t_bn_p37_258

private theorem ok_bn_p37_259 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_259 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_253 ok_bn_p37_258

private def t_bn_p37_260 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_260 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_260 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_261 : SlimCountTreeJ := .split 2 t_bn_p37_259 t_bn_p37_260

private theorem ok_bn_p37_261 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_261 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_259 ok_bn_p37_260

private def t_bn_p37_262 : SlimCountTreeJ := .split 1 t_bn_p37_250 t_bn_p37_261

private theorem ok_bn_p37_262 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_262 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_250 ok_bn_p37_261

private def t_bn_p37_263 : SlimCountTreeJ := .split 3 t_bn_p37_197 t_bn_p37_262

private theorem ok_bn_p37_263 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_263 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_197 ok_bn_p37_262

private def t_bn_p37_264 : SlimCountTreeJ := .split 1 t_bn_p37_148 t_bn_p37_263

private theorem ok_bn_p37_264 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_264 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_148 ok_bn_p37_263

private def t_bn_p37_265 : SlimCountTreeJ :=
  (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩)))

private theorem ok_bn_p37_265 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_265 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_266 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩)) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))

private theorem ok_bn_p37_266 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_266 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_267 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 125499252771345265⟩), (false, ⟨false, 122771008145881237⟩), (false, ⟨false, 121406885833149223⟩), (false, ⟨false, 120724824676783216⟩), (false, ⟨false, 120682195854510340⟩), (false, ⟨false, 120671538648942121⟩), (false, ⟨false, 120666210046158011⟩), (true, ⟨false, 27282217113655126⟩), (true, ⟨false, 13641108556827563⟩), (true, ⟨false, 11935969987224117⟩), (true, ⟨false, 11083400702422394⟩), (true, ⟨false, 10657116060021533⟩), (true, ⟨false, 10443973738821102⟩), (true, ⟨false, 10337402578220887⟩), (true, ⟨false, 10310759788070833⟩)], [(true, ⟨false, 10305725237393064⟩), (true, ⟨false, 10303207962054179⟩)], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))

private theorem ok_bn_p37_267 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ } t_bn_p37_267 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_268 : SlimCountTreeJ := .split 4 t_bn_p37_266 t_bn_p37_267

private theorem ok_bn_p37_268 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_268 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_266 ok_bn_p37_267

private def t_bn_p37_269 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p37_269 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_269 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_270 : SlimCountTreeJ := .split 3 t_bn_p37_268 t_bn_p37_269

private theorem ok_bn_p37_270 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_270 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_268 ok_bn_p37_269

private def t_bn_p37_271 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 3, true⟩)) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))

private theorem ok_bn_p37_271 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_271 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_272 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 125499252771345265⟩), (false, ⟨false, 122771008145881237⟩), (false, ⟨false, 122429977567698233⟩), (false, ⟨false, 122259462278606731⟩), (false, ⟨false, 122238147867470293⟩), (false, ⟨false, 122232819264686183⟩), (true, ⟨false, 27282217113655126⟩), (true, ⟨false, 13641108556827563⟩), (true, ⟨false, 11935969987224117⟩), (true, ⟨false, 11722827666023686⟩), (true, ⟨false, 11709506270948659⟩)], [(false, ⟨false, 122229620281715937⟩), (true, ⟨false, 11698071206230935⟩)], (.coupledZero 12)⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))

private theorem ok_bn_p37_272 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ } t_bn_p37_272 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_273 : SlimCountTreeJ := .split 4 t_bn_p37_271 t_bn_p37_272

private theorem ok_bn_p37_273 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_273 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_271 ok_bn_p37_272

private def t_bn_p37_274 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p37_274 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_274 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_275 : SlimCountTreeJ := .split 3 t_bn_p37_273 t_bn_p37_274

private theorem ok_bn_p37_275 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_275 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_273 ok_bn_p37_274

private def t_bn_p37_276 : SlimCountTreeJ := .split 0 t_bn_p37_270 t_bn_p37_275

private theorem ok_bn_p37_276 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_276 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_270 ok_bn_p37_275

private def t_bn_p37_277 : SlimCountTreeJ := .split 1 t_bn_p37_265 t_bn_p37_276

private theorem ok_bn_p37_277 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨12401, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_277 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨12401, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 400000⟩, lamU := ⟨24802, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_265 ok_bn_p37_276

private def t_bn_p37_278 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p37_278 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨12401, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_278 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_279 : SlimCountTreeJ := .split 3 t_bn_p37_277 t_bn_p37_278

private theorem ok_bn_p37_279 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨12401, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_279 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨12401, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨12401, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_277 ok_bn_p37_278

private def t_bn_p37_280 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.split 4 (.split 3 (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 132319555713285319⟩), (false, ⟨false, 124816934430212579⟩), (false, ⟨false, 122941279109444394⟩), (false, ⟨false, 122706822194348370⟩), (false, ⟨false, 122677515079961367⟩), (false, ⟨false, 122662861522767865⟩), (true, ⟨false, 45015727698436439⟩), (true, ⟨false, 37513106415363699⟩), (true, ⟨false, 33761795773827329⟩), (true, ⟨false, 32823968113443236⟩), (true, ⟨false, 32355054283251190⟩), (true, ⟨false, 32296440054477184⟩), (true, ⟨false, 32267132940090181⟩)], [(false, ⟨false, 122654228946227845⟩), (true, ⟨false, 32259255222087229⟩)], (.coupledZero 14)⟩, [], [4], 5, true⟩))))

private theorem ok_bn_p37_280 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_280 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_281 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))

private theorem ok_bn_p37_281 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_281 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_282 : SlimCountTreeJ := .split 3 t_bn_p37_280 t_bn_p37_281

private theorem ok_bn_p37_282 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_282 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_280 ok_bn_p37_281

private def t_bn_p37_283 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩))

private theorem ok_bn_p37_283 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 800000⟩, lamU := ⟨62005, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_283 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_284 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p37_284 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 800000⟩, lamU := ⟨74406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ } t_bn_p37_284 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_285 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 191536], [0, 0, 201549], [0, 0, 211561], [0, 0, 221574], [0, 0, 231586]⟩)⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p37_285 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 800000⟩, lamU := ⟨74406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ } t_bn_p37_285 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_286 : SlimCountTreeJ := .split 4 t_bn_p37_284 t_bn_p37_285

private theorem ok_bn_p37_286 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 800000⟩, lamU := ⟨74406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_286 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 800000⟩, lamU := ⟨74406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨18931, 250000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 800000⟩, lamU := ⟨74406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨18931, 250000⟩, a0U := ⟨37862, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_284 ok_bn_p37_285

private def t_bn_p37_287 : SlimCountTreeJ := .split 1 t_bn_p37_283 t_bn_p37_286

private theorem ok_bn_p37_287 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_287 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 800000⟩, lamU := ⟨62005, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 800000⟩, lamU := ⟨74406, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_283 ok_bn_p37_286

private def t_bn_p37_288 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))

private theorem ok_bn_p37_288 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_288 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_289 : SlimCountTreeJ := .split 3 t_bn_p37_287 t_bn_p37_288

private theorem ok_bn_p37_289 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_289 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_287 ok_bn_p37_288

private def t_bn_p37_290 : SlimCountTreeJ := .split 0 t_bn_p37_282 t_bn_p37_289

private theorem ok_bn_p37_290 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_290 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_282 ok_bn_p37_289

private def t_bn_p37_291 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩))) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5461471], [0, 0, 0, 5853229], [0, 0, 0, 7527866], [0, 0, 0, 9202502], [0, 0, 0, 10877138]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩))) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4055347], [0, 0, 0, 2912540], [0, 0, 0, 1769734], [0, 0, 0, 626927], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 477416], [0, 0, 0, 1620222], [0, 0, 0, 2763029], [0, 0, 0, 3905836]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p37_291 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_291 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_292 : SlimCountTreeJ := .split 1 t_bn_p37_290 t_bn_p37_291

private theorem ok_bn_p37_292 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 200000⟩, lamU := ⟨24802, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_292 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 400000⟩, lamU := ⟨37203, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 400000⟩, lamU := ⟨49604, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_290 ok_bn_p37_291

private def t_bn_p37_293 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p37_293 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 200000⟩, lamU := ⟨24802, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_293 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_294 : SlimCountTreeJ := .split 3 t_bn_p37_292 t_bn_p37_293

private theorem ok_bn_p37_294 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 200000⟩, lamU := ⟨24802, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_294 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 200000⟩, lamU := ⟨24802, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 200000⟩, lamU := ⟨24802, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_292 ok_bn_p37_293

private def t_bn_p37_295 : SlimCountTreeJ := .split 1 t_bn_p37_279 t_bn_p37_294

private theorem ok_bn_p37_295 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_295 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨12401, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 200000⟩, lamU := ⟨24802, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_279 ok_bn_p37_294

private def t_bn_p37_296 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p37_296 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_296 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_297 : SlimCountTreeJ := .split 3 t_bn_p37_295 t_bn_p37_296

private theorem ok_bn_p37_297 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_297 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_295 ok_bn_p37_296

private def t_bn_p37_298 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3052184], [0, 0, 0, 3675009], [0, 0, 0, 4297834], [0, 0, 0, 4920659], [0, 0, 0, 5543483]⟩) (.active ⟨[0, 0, 0, 353412], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 103078824714991679⟩), (false, ⟨false, 99594255640241858⟩), (false, ⟨false, 97851971102866947⟩), (false, ⟨false, 96980828834179492⟩), (false, ⟨false, 96763043267007628⟩), (false, ⟨false, 96654150483421696⟩), (false, ⟨false, 96626927287525213⟩), (true, ⟨false, 83629657793995695⟩), (true, ⟨false, 69691381494996412⟩), (true, ⟨false, 67949096957621501⟩), (true, ⟨false, 67840204174035569⟩), (true, ⟨false, 67812980978139086⟩)], [(false, ⟨false, 96608085060873228⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 3339345], [0, 0, 0, 3963106], [0, 0, 0, 4586865], [0, 0, 0, 5210626], [0, 0, 0, 5834386]⟩) (.active ⟨[0, 0, 0, 53062], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 78967811013660197⟩), (false, ⟨false, 76059617723419580⟩), (false, ⟨false, 74605521078299272⟩), (false, ⟨false, 73878472755739118⟩), (false, ⟨false, 73833032235579108⟩), (false, ⟨false, 73810311975499103⟩), (true, ⟨false, 46531092643849862⟩), (true, ⟨false, 34898319482887396⟩), (true, ⟨false, 31990126192646779⟩), (true, ⟨false, 31944685672486769⟩), (true, ⟨false, 31921965412406764⟩)], [(false, ⟨false, 73800211000497714⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 4990982], [0, 0, 0, 4404972], [0, 0, 0, 4809711], [0, 0, 0, 5432536], [0, 0, 0, 6055361]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8162338], [0, 0, 0, 7149359], [0, 0, 0, 8303219], [0, 0, 0, 9457080], [0, 0, 0, 10610940]⟩) (.active ⟨[2612980, 0, 0, 0], [3694163, 0, 0, 0], [2608507, 0, 0, 0], [1522851, 0, 0, 0], [437196, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6042014], [0, 0, 0, 5651514], [0, 0, 0, 5261014], [0, 0, 0, 5437717], [0, 0, 0, 5857211]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5857211], [0, 0, 0, 6276706], [0, 0, 0, 6696201], [0, 0, 0, 7115695], [0, 0, 0, 7535190]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8159421], [0, 0, 0, 7129693], [0, 0, 0, 8285286], [0, 0, 0, 9440879], [0, 0, 0, 10596472]⟩) (.active ⟨[2604621, 0, 0, 0], [3714223, 0, 0, 0], [2638504, 0, 0, 0], [1562785, 0, 0, 0], [487065, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p37_298 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_298 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_299 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5543484], [0, 0, 0, 6166309], [0, 0, 0, 6789134], [0, 0, 0, 7411959], [0, 0, 0, 8034784]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4201714], [0, 0, 0, 4675045], [0, 0, 0, 5148376], [0, 0, 0, 5621707], [0, 0, 0, 6095038]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7543728], [0, 0, 0, 8381459], [0, 0, 0, 9219190], [0, 0, 0, 10056921], [0, 0, 0, 10894653]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 3357368], [0, 0, 0, 3722456], [0, 0, 0, 4087545], [0, 0, 0, 4452634], [0, 0, 0, 4817722]⟩) (.active ⟨[0, 0, 0, 25151], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7535190], [0, 0, 0, 8374180], [0, 0, 0, 9213169], [0, 0, 0, 10052159], [0, 0, 0, 10891148]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66853116382857024⟩), (false, ⟨false, 55586613334677489⟩), (false, ⟨false, 55564608445911513⟩), (true, ⟨false, 58645787274653036⟩), (true, ⟨false, 47379284226473501⟩), (true, ⟨false, 44562658464428617⟩), (true, ⟨false, 43858502023917396⟩), (true, ⟨false, 43682462913789590⟩), (true, ⟨false, 43638453136257638⟩), (true, ⟨false, 43616448247491662⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 6207540], [0, 0, 0, 6831301], [0, 0, 0, 7455061], [0, 0, 0, 8078821], [0, 0, 0, 8702582]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p37_299 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_299 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_300 : SlimCountTreeJ := .split 3 t_bn_p37_298 t_bn_p37_299

private theorem ok_bn_p37_300 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_300 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_298 ok_bn_p37_299

private def t_bn_p37_301 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_301 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_301 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_302 : SlimCountTreeJ := .split 2 t_bn_p37_300 t_bn_p37_301

private theorem ok_bn_p37_302 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_302 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_300 ok_bn_p37_301

private def t_bn_p37_303 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5614455], [0, 0, 0, 6771378], [0, 0, 0, 7928301], [0, 0, 0, 9085225], [0, 0, 0, 10242148]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4059052], [0, 0, 0, 4899682], [0, 0, 0, 5740311], [0, 0, 0, 6580940], [0, 0, 0, 7421569]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6036939], [0, 0, 0, 5650138], [0, 0, 0, 5263337], [0, 0, 0, 5423797], [0, 0, 0, 5843775]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5843775], [0, 0, 0, 6263753], [0, 0, 0, 6683730], [0, 0, 0, 7103708], [0, 0, 0, 7523686]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5919099], [0, 0, 0, 5159961], [0, 0, 0, 5999916], [0, 0, 0, 6839871], [0, 0, 0, 7679827]⟩) (.active ⟨[963228, 0, 0, 0], [1788719, 0, 0, 0], [1015117, 0, 0, 0], [241514, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4146723], [0, 0, 0, 4567038], [0, 0, 0, 4987352], [0, 0, 0, 5407667], [0, 0, 0, 5827981]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5827981], [0, 0, 0, 6248296], [0, 0, 0, 6668611], [0, 0, 0, 7088925], [0, 0, 0, 7509240]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5911559], [0, 0, 0, 5145529], [0, 0, 0, 5982143], [0, 0, 0, 6822773], [0, 0, 0, 7663402]⟩) (.active ⟨[956474, 0, 0, 0], [1797104, 0, 0, 0], [1035089, 0, 0, 0], [269059, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p37_303 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_303 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_304 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4195184], [0, 0, 0, 4669060], [0, 0, 0, 5142936], [0, 0, 0, 5616811], [0, 0, 0, 6090687]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 3234367], [0, 0, 0, 3600718], [0, 0, 0, 3967070], [0, 0, 0, 4333421], [0, 0, 0, 4699773]⟩) (.active ⟨[0, 0, 0, 132688], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5593606], [0, 0, 0, 6218085], [0, 0, 0, 6842563], [0, 0, 0, 7467042], [0, 0, 0, 8091520]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67028351038476846⟩), (false, ⟨false, 61393894523814228⟩), (false, ⟨false, 58576666266482919⟩), (false, ⟨false, 57168052137817264⟩), (false, ⟨false, 56815898605650850⟩), (false, ⟨false, 56639821839567643⟩), (false, ⟨false, 56551783456526040⟩), (false, ⟨false, 56529773860765639⟩), (true, ⟨false, 58470552619033213⟩), (true, ⟨false, 47201639589707977⟩), (true, ⟨false, 44384411332376668⟩), (true, ⟨false, 44296372949335064⟩), (true, ⟨false, 44252353757814262⟩), (true, ⟨false, 44230344162053861⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 4698187], [0, 0, 0, 5172063], [0, 0, 0, 5645939], [0, 0, 0, 6119815], [0, 0, 0, 6593691]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5582867], [0, 0, 0, 6207846], [0, 0, 0, 6832826], [0, 0, 0, 7457805], [0, 0, 0, 8082785]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67202855247988530⟩), (false, ⟨false, 61567663947016930⟩), (false, ⟨false, 58750068296531130⟩), (false, ⟨false, 58045669383909680⟩), (false, ⟨false, 57693469927598955⟩), (false, ⟨false, 57517370199443592⟩), (false, ⟨false, 57429320335365911⟩), (true, ⟨false, 58296048409521530⟩), (true, ⟨false, 47025665807578331⟩), (true, ⟨false, 45616867982335431⟩), (true, ⟨false, 44912469069713981⟩), (true, ⟨false, 44824419205636299⟩), (true, ⟨false, 44802406739616878⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3618650], [0, 0, 0, 3985002], [0, 0, 0, 4351353], [0, 0, 0, 4717705], [0, 0, 0, 5084056]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p37_304 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_304 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_305 : SlimCountTreeJ := .split 3 t_bn_p37_303 t_bn_p37_304

private theorem ok_bn_p37_305 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_305 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_303 ok_bn_p37_304

private def t_bn_p37_306 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7718817], [0, 0, 0, 7159811], [0, 0, 0, 8315338], [0, 0, 0, 9470864], [0, 0, 0, 10626391]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward))

private theorem ok_bn_p37_306 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_306 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_307 : SlimCountTreeJ := .split 2 t_bn_p37_305 t_bn_p37_306

private theorem ok_bn_p37_307 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_307 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_305 ok_bn_p37_306

private def t_bn_p37_308 : SlimCountTreeJ := .split 0 t_bn_p37_302 t_bn_p37_307

private theorem ok_bn_p37_308 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_308 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_302 ok_bn_p37_307

private def t_bn_p37_309 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6175606], [0, 0, 0, 5781499], [0, 0, 0, 5387393], [0, 0, 0, 5536804], [0, 0, 0, 5955670]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5955670], [0, 0, 0, 6374536], [0, 0, 0, 6793401], [0, 0, 0, 7212267], [0, 0, 0, 7631132]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4588912], [0, 0, 0, 4298589], [0, 0, 0, 4008265], [0, 0, 0, 4107816], [0, 0, 0, 4419696]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5944717], [0, 0, 0, 6364211], [0, 0, 0, 6783706], [0, 0, 0, 7203201], [0, 0, 0, 7622696]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4688662], [0, 0, 0, 4102652], [0, 0, 0, 4492782], [0, 0, 0, 5115607], [0, 0, 0, 5738432]⟩) (.active ⟨[0, 0, 0, 0], [532819, 0, 0, 0], [179504, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4685501], [0, 0, 0, 4104855], [0, 0, 0, 4484714], [0, 0, 0, 5108474], [0, 0, 0, 5732234]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p37_309 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_309 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_310 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5673490], [0, 0, 0, 6296315], [0, 0, 0, 6919139], [0, 0, 0, 7541964], [0, 0, 0, 8164789]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5667217], [0, 0, 0, 6290977], [0, 0, 0, 6914738], [0, 0, 0, 7538498], [0, 0, 0, 8162258]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4354521], [0, 0, 0, 4827142], [0, 0, 0, 5299763], [0, 0, 0, 5772384], [0, 0, 0, 6245005]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4349818], [0, 0, 0, 4823149], [0, 0, 0, 5296480], [0, 0, 0, 5769810], [0, 0, 0, 6243141]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p37_310 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_310 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_311 : SlimCountTreeJ := .split 3 t_bn_p37_309 t_bn_p37_310

private theorem ok_bn_p37_311 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_311 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_309 ok_bn_p37_310

private def t_bn_p37_312 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_312 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_312 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_313 : SlimCountTreeJ := .split 2 t_bn_p37_311 t_bn_p37_312

private theorem ok_bn_p37_313 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_313 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_311 ok_bn_p37_312

private def t_bn_p37_314 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4584398], [0, 0, 0, 4009251], [0, 0, 0, 4409759], [0, 0, 0, 5034238], [0, 0, 0, 5658716]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6035871], [0, 0, 0, 5649070], [0, 0, 0, 5264072], [0, 0, 0, 5684050], [0, 0, 0, 6104027]⟩) (.active ⟨[1089869, 0, 0, 0], [1509847, 0, 0, 0], [1928022, 0, 0, 0], [1541221, 0, 0, 0], [1154420, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6104027], [0, 0, 0, 6524005], [0, 0, 0, 6943983], [0, 0, 0, 7363960], [0, 0, 0, 7783938]⟩) (.active ⟨[1154420, 0, 0, 0], [767618, 0, 0, 0], [380817, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4577840], [0, 0, 0, 4008323], [0, 0, 0, 4398048], [0, 0, 0, 5023027], [0, 0, 0, 5648007]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6027337], [0, 0, 0, 5644321], [0, 0, 0, 5261306], [0, 0, 0, 5665778], [0, 0, 0, 6086093]⟩) (.active ⟨[1082816, 0, 0, 0], [1503131, 0, 0, 0], [1923445, 0, 0, 0], [1556274, 0, 0, 0], [1173259, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6086093], [0, 0, 0, 6506407], [0, 0, 0, 6926722], [0, 0, 0, 7347037], [0, 0, 0, 7767351]⟩) (.active ⟨[1173259, 0, 0, 0], [790244, 0, 0, 0], [407228, 0, 0, 0], [24213, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4680248], [0, 0, 0, 4105101], [0, 0, 0, 4474829], [0, 0, 0, 5099308], [0, 0, 0, 5723786]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 77399321544682615⟩), (false, ⟨false, 68102662844215846⟩), (false, ⟨false, 63454333493982462⟩), (false, ⟨false, 62873292325203289⟩), (false, ⟨false, 62582771740813702⟩), (false, ⟨false, 62510141594716305⟩), (false, ⟨false, 62473826521667607⟩), (false, ⟨false, 62455668985143258⟩), (true, ⟨false, 37186634801867074⟩), (true, ⟨false, 18593317400933537⟩), (true, ⟨false, 16269152725816844⟩), (true, ⟨false, 16196522579719447⟩), (true, ⟨false, 16160207506670748⟩)], [(false, ⟨false, 62444808153970246⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 5133026], [0, 0, 0, 4563508], [0, 0, 0, 4915386], [0, 0, 0, 5540366], [0, 0, 0, 6165345]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p37_314 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_314 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_315 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5658716], [0, 0, 0, 6283195], [0, 0, 0, 6907673], [0, 0, 0, 7532151], [0, 0, 0, 8156630]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5787095], [0, 0, 0, 6411574], [0, 0, 0, 7036052], [0, 0, 0, 7660531], [0, 0, 0, 8285009]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5648007], [0, 0, 0, 6272986], [0, 0, 0, 6897966], [0, 0, 0, 7522945], [0, 0, 0, 8147925]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5774764], [0, 0, 0, 6399743], [0, 0, 0, 7024723], [0, 0, 0, 7649702], [0, 0, 0, 8274682]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4343407], [0, 0, 0, 4817283], [0, 0, 0, 5291158], [0, 0, 0, 5765034], [0, 0, 0, 6238910]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4335303], [0, 0, 0, 4809559], [0, 0, 0, 5283815], [0, 0, 0, 5758072], [0, 0, 0, 6232328]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p37_315 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_315 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_316 : SlimCountTreeJ := .split 3 t_bn_p37_314 t_bn_p37_315

private theorem ok_bn_p37_316 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_316 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_314 ok_bn_p37_315

private def t_bn_p37_317 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_317 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_317 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_318 : SlimCountTreeJ := .split 2 t_bn_p37_316 t_bn_p37_317

private theorem ok_bn_p37_318 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_318 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_316 ok_bn_p37_317

private def t_bn_p37_319 : SlimCountTreeJ := .split 0 t_bn_p37_313 t_bn_p37_318

private theorem ok_bn_p37_319 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_319 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_313 ok_bn_p37_318

private def t_bn_p37_320 : SlimCountTreeJ := .split 1 t_bn_p37_308 t_bn_p37_319

private theorem ok_bn_p37_320 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_320 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_308 ok_bn_p37_319

private def t_bn_p37_321 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99517251891621224⟩), (false, ⟨false, 96269545420885119⟩), (false, ⟨false, 94645692185517067⟩), (false, ⟨false, 94442710531096060⟩), (false, ⟨false, 94391965117490808⟩), (true, ⟨false, 77944955297666506⟩), (true, ⟨false, 64954129414722088⟩), (true, ⟨false, 63330276179354035⟩), (true, ⟨false, 62924312870512022⟩)], [(false, ⟨false, 94374186878105179⟩)], (.normalized 17 (.active ⟨[0, 0, 0, 3852070], [0, 0, 0, 4138401], [0, 0, 0, 4424732], [0, 0, 0, 4711063], [0, 0, 0, 4997393]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 99612352473426520⟩), (false, ⟨false, 96376533575416077⟩), (false, ⟨false, 94758624126410856⟩), (false, ⟨false, 94354146764159550⟩), (true, ⟨false, 77659653552250618⟩), (true, ⟨false, 64716377960208848⟩), (true, ⟨false, 63098468511203626⟩), (true, ⟨false, 62693991148952320⟩), (true, ⟨false, 62643431478670906⟩), (true, ⟨false, 62618151643530199⟩)], [(false, ⟨false, 94336470629432259⟩)], (.coupledZero 17)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [6], 5, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p37_321 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_321 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_322 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6245005], [0, 0, 0, 6717626], [0, 0, 0, 7190247], [0, 0, 0, 7662868], [0, 0, 0, 8135489]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6243141], [0, 0, 0, 6716472], [0, 0, 0, 7189803], [0, 0, 0, 7663134], [0, 0, 0, 8136465]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 18 (.active ⟨[0, 0, 0, 3923364], [0, 0, 0, 4151287], [0, 0, 0, 4379210], [0, 0, 0, 4607133], [0, 0, 0, 4835056]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 19 (.active ⟨[0, 0, 0, 3160722], [0, 0, 0, 3344594], [0, 0, 0, 3528466], [0, 0, 0, 3712338], [0, 0, 0, 3896210]⟩) (.active ⟨[0, 0, 0, 163665], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))) .leafJointInward)

private theorem ok_bn_p37_322 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_322 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_323 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 5, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6238910], [0, 0, 0, 6712786], [0, 0, 0, 7186662], [0, 0, 0, 7660538], [0, 0, 0, 8134413]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6232328], [0, 0, 0, 6706584], [0, 0, 0, 7180840], [0, 0, 0, 7655096], [0, 0, 0, 8129352]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward))) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.slim (.leaf ⟨⟨[(false, ⟨false, 92590628939162752⟩), (false, ⟨false, 89841213013239384⟩), (false, ⟨false, 88466505050277700⟩), (false, ⟨false, 88294666554907489⟩), (false, ⟨false, 88208747307222384⟩), (false, ⟨false, 88187267495301107⟩), (true, ⟨false, 65985982222160812⟩), (true, ⟨false, 54988318518467343⟩), (true, ⟨false, 52238902592543976⟩), (true, ⟨false, 51551548611063134⟩), (true, ⟨false, 51530068799141857⟩)], [(false, ⟨false, 88172232675775155⟩)], (.normalized 20 (.active ⟨[0, 0, 0, 2628740], [0, 0, 0, 2778678], [0, 0, 0, 2928615], [0, 0, 0, 3078552], [0, 0, 0, 3228489]⟩) (.active ⟨[0, 0, 0, 683227], [0, 0, 0, 533290], [0, 0, 0, 383353], [0, 0, 0, 233415], [0, 0, 0, 83478]⟩))⟩, [], [6], 5, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward))))

private theorem ok_bn_p37_323 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_323 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_324 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_324 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_324 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_325 : SlimCountTreeJ := .split 2 t_bn_p37_323 t_bn_p37_324

private theorem ok_bn_p37_325 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_325 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_323 ok_bn_p37_324

private def t_bn_p37_326 : SlimCountTreeJ := .split 0 t_bn_p37_322 t_bn_p37_325

private theorem ok_bn_p37_326 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_326 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_322 ok_bn_p37_325

private def t_bn_p37_327 : SlimCountTreeJ := .split 1 t_bn_p37_321 t_bn_p37_326

private theorem ok_bn_p37_327 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_327 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_321 ok_bn_p37_326

private def t_bn_p37_328 : SlimCountTreeJ := .split 3 t_bn_p37_320 t_bn_p37_327

private theorem ok_bn_p37_328 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_328 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_320 ok_bn_p37_327

private def t_bn_p37_329 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 75867615954338914⟩), (false, ⟨false, 59236682585973618⟩), (false, ⟨false, 57157815914927956⟩), (false, ⟨false, 56118382579405125⟩), (false, ⟨false, 55598665911643709⟩), (false, ⟨false, 55468736744703355⟩), (false, ⟨false, 55403772161233178⟩), (false, ⟨false, 55371289869498089⟩), (false, ⟨false, 55355048723630545⟩), (true, ⟨false, 33261866736730591⟩), (true, ⟨false, 16630933368365295⟩), (true, ⟨false, 12473200026273971⟩), (true, ⟨false, 10394333355228309⟩), (true, ⟨false, 9354900019705478⟩), (true, ⟨false, 8835183351944062⟩), (true, ⟨false, 8770218768473885⟩), (true, ⟨false, 8737736476738796⟩), (true, ⟨false, 8721495330871252⟩)], [(false, ⟨false, 54956633114067350⟩), (false, ⟨false, 54757425309285753⟩), (false, ⟨false, 54657821406894954⟩), (false, ⟨false, 54632920431297254⟩), (false, ⟨false, 54620469943498404⟩), (false, ⟨false, 54614244699598979⟩), (false, ⟨false, 54611132077649267⟩), (false, ⟨false, 54599408070950008⟩), (false, ⟨false, 54593546067600378⟩), (false, ⟨false, 54590615065925563⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 5261787], [0, 0, 0, 4679192], [0, 0, 0, 5036699], [0, 0, 0, 5659217], [0, 0, 0, 6281735]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 75867615954338914⟩), (false, ⟨false, 59236682585973618⟩), (false, ⟨false, 57157815914927956⟩), (false, ⟨false, 56118382579405125⟩), (false, ⟨false, 55598665911643709⟩), (false, ⟨false, 55468736744703355⟩), (false, ⟨false, 55403772161233178⟩), (false, ⟨false, 55371289869498089⟩), (false, ⟨false, 55355048723630545⟩), (true, ⟨false, 33261866736730591⟩), (true, ⟨false, 16630933368365295⟩), (true, ⟨false, 12473200026273971⟩), (true, ⟨false, 10394333355228309⟩), (true, ⟨false, 9354900019705478⟩), (true, ⟨false, 8835183351944062⟩), (true, ⟨false, 8770218768473885⟩), (true, ⟨false, 8737736476738796⟩), (true, ⟨false, 8721495330871252⟩)], [(false, ⟨false, 54956633114067350⟩), (false, ⟨false, 54757425309285753⟩), (false, ⟨false, 54657821406894954⟩), (false, ⟨false, 54632920431297254⟩), (false, ⟨false, 54620469943498404⟩), (false, ⟨false, 54614244699598979⟩), (false, ⟨false, 54611132077649267⟩), (false, ⟨false, 54599408070950008⟩), (false, ⟨false, 54593546067600378⟩), (false, ⟨false, 54590615065925563⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 4766798], [0, 0, 0, 5239186], [0, 0, 0, 5711574], [0, 0, 0, 6183962], [0, 0, 0, 6656350]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward))

private theorem ok_bn_p37_329 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_329 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_330 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.slim (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 76241021502553964⟩), (false, ⟨false, 59796790908296194⟩), (false, ⟨false, 55685733259731751⟩), (false, ⟨false, 55171851053661195⟩), (false, ⟨false, 54914909950625917⟩), (false, ⟨false, 54850674674867097⟩), (false, ⟨false, 54818557036987687⟩), (true, ⟨false, 32888461188515540⟩), (true, ⟨false, 16444230594257770⟩), (true, ⟨false, 8222115297128885⟩), (true, ⟨false, 7965174194093607⟩), (true, ⟨false, 7836703642575968⟩)], [(false, ⟨false, 54460244639395522⟩), (false, ⟨false, 54281088440599440⟩), (false, ⟨false, 54191510341201399⟩), (false, ⟨false, 54146721291502378⟩), (false, ⟨false, 54124326766652868⟩), (false, ⟨false, 54113129504228113⟩), (false, ⟨false, 54107530873015735⟩), (false, ⟨false, 54104731557409546⟩), (false, ⟨false, 54020730219570709⟩), (false, ⟨false, 53978729550651290⟩), (false, ⟨false, 53957729216191581⟩), (false, ⟨false, 53947229048961726⟩), (false, ⟨false, 53941978965346799⟩), (false, ⟨false, 53939353923539335⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 5238280], [0, 0, 0, 4663133], [0, 0, 0, 5018158], [0, 0, 0, 5642637], [0, 0, 0, 6267115]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76406857292206858⟩), (false, ⟨false, 60045544592775534⟩), (false, ⟨false, 55955216417917703⟩), (false, ⟨false, 55443925396060474⟩), (false, ⟨false, 55380014018328320⟩), (false, ⟨false, 55364036173895281⟩), (true, ⟨false, 32722625398862647⟩), (true, ⟨false, 16361312699431323⟩), (true, ⟨false, 8180656349715661⟩), (true, ⟨false, 8052833594251353⟩), (true, ⟨false, 8020877905385276⟩)], [(false, ⟨false, 54999042290128060⟩), (false, ⟨false, 54816545348244449⟩), (false, ⟨false, 54725296877302644⟩), (false, ⟨false, 54679672641831741⟩), (false, ⟨false, 54656860524096290⟩), (false, ⟨false, 54645454465228564⟩), (false, ⟨false, 54639751435794701⟩), (false, ⟨false, 54636899921077770⟩), (false, ⟨false, 54551332202111101⟩), (false, ⟨false, 54508548342627767⟩), (false, ⟨false, 54487156412886100⟩), (false, ⟨false, 54476460448015266⟩), (false, ⟨false, 54471112465579849⟩), (false, ⟨false, 54468438474362141⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 5221598], [0, 0, 0, 4652080], [0, 0, 0, 5002303], [0, 0, 0, 5627282], [0, 0, 0, 6252262]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 75168358827374462⟩), (false, ⟨false, 60916033723267032⟩), (false, ⟨false, 53789871171213317⟩), (false, ⟨false, 50226789895186460⟩), (false, ⟨false, 49336019576179745⟩), (false, ⟨false, 48890634416676388⟩), (false, ⟨false, 48667941836924709⟩), (false, ⟨false, 48612268691986789⟩), (true, ⟨false, 28504650208214859⟩), (true, ⟨false, 14252325104107429⟩), (true, ⟨false, 7126162552053714⟩), (true, ⟨false, 3563081276026857⟩), (true, ⟨false, 1781540638013428⟩), (true, ⟨false, 1336155478510071⟩), (true, ⟨false, 1224809188634231⟩), (true, ⟨false, 1210890902399751⟩)], [(false, ⟨false, 47637988655573196⟩), (false, ⟨false, 47150848637366399⟩), (false, ⟨false, 46907278628263001⟩), (false, ⟨false, 46785493623711302⟩), (false, ⟨false, 46724601121435452⟩), (false, ⟨false, 46694154870297527⟩), (false, ⟨false, 46678931744728565⟩), (false, ⟨false, 46671320181944084⟩), (false, ⟨false, 46667514400551843⟩), (false, ⟨false, 46665611509855723⟩), (false, ⟨false, 46664660064507663⟩), (false, ⟨false, 46664184341833633⟩), (true, ⟨false, 605445451199875⟩), (true, ⟨false, 302722725599937⟩), (true, ⟨false, 151361362799968⟩), (true, ⟨false, 75680681399984⟩), (true, ⟨false, 37840340699992⟩), (true, ⟨false, 18920170349996⟩), (true, ⟨false, 9460085174998⟩), (true, ⟨false, 4730042587499⟩), (true, ⟨false, 2365021293749⟩), (true, ⟨false, 1182510646874⟩), (true, ⟨false, 591255323437⟩), (true, ⟨false, 295627661718⟩), (false, ⟨false, 46663946480496618⟩), (false, ⟨false, 46663827549828110⟩), (false, ⟨false, 46663768084493856⟩), (false, ⟨false, 46663738351826729⟩), (false, ⟨false, 46663723485493166⟩), (false, ⟨false, 46663716052326384⟩), (false, ⟨false, 46663712335742993⟩), (false, ⟨false, 46663710477451298⟩), (false, ⟨false, 46663709548305450⟩), (false, ⟨false, 46663709083732526⟩), (false, ⟨false, 46663708851446064⟩), (false, ⟨false, 46663708735302833⟩), (true, ⟨false, 147813830859⟩), (true, ⟨false, 73906915429⟩), (true, ⟨false, 36953457714⟩), (true, ⟨false, 18476728857⟩), (true, ⟨false, 9238364428⟩), (true, ⟨false, 4619182214⟩), (true, ⟨false, 2309591107⟩), (true, ⟨false, 1154795553⟩), (true, ⟨false, 577397776⟩), (true, ⟨false, 288698888⟩), (true, ⟨false, 144349444⟩), (true, ⟨false, 72174722⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 76241021502553964⟩), (false, ⟨false, 59796790908296194⟩), (false, ⟨false, 55685733259731751⟩), (false, ⟨false, 55171851053661195⟩), (false, ⟨false, 54914909950625917⟩), (false, ⟨false, 54850674674867097⟩), (false, ⟨false, 54818557036987687⟩), (true, ⟨false, 32888461188515540⟩), (true, ⟨false, 16444230594257770⟩), (true, ⟨false, 8222115297128885⟩), (true, ⟨false, 7965174194093607⟩), (true, ⟨false, 7836703642575968⟩)], [(false, ⟨false, 54460244639395522⟩), (false, ⟨false, 54281088440599440⟩), (false, ⟨false, 54191510341201399⟩), (false, ⟨false, 54146721291502378⟩), (false, ⟨false, 54124326766652868⟩), (false, ⟨false, 54113129504228113⟩), (false, ⟨false, 54107530873015735⟩), (false, ⟨false, 54104731557409546⟩), (false, ⟨false, 54020730219570709⟩), (false, ⟨false, 53978729550651290⟩), (false, ⟨false, 53957729216191581⟩), (false, ⟨false, 53947229048961726⟩), (false, ⟨false, 53941978965346799⟩), (false, ⟨false, 53939353923539335⟩)], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76406857292206858⟩), (false, ⟨false, 60045544592775534⟩), (false, ⟨false, 55955216417917703⟩), (false, ⟨false, 55443925396060474⟩), (false, ⟨false, 55380014018328320⟩), (false, ⟨false, 55364036173895281⟩), (true, ⟨false, 32722625398862647⟩), (true, ⟨false, 16361312699431323⟩), (true, ⟨false, 8180656349715661⟩), (true, ⟨false, 8052833594251353⟩), (true, ⟨false, 8020877905385276⟩)], [(false, ⟨false, 54999042290128060⟩), (false, ⟨false, 54816545348244449⟩), (false, ⟨false, 54725296877302644⟩), (false, ⟨false, 54679672641831741⟩), (false, ⟨false, 54656860524096290⟩), (false, ⟨false, 54645454465228564⟩), (false, ⟨false, 54639751435794701⟩), (false, ⟨false, 54636899921077770⟩), (false, ⟨false, 54551332202111101⟩), (false, ⟨false, 54508548342627767⟩), (false, ⟨false, 54487156412886100⟩), (false, ⟨false, 54476460448015266⟩), (false, ⟨false, 54471112465579849⟩), (false, ⟨false, 54468438474362141⟩)], (.coupledZero 15)⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 75168358827374462⟩), (false, ⟨false, 60916033723267032⟩), (false, ⟨false, 53789871171213317⟩), (false, ⟨false, 50226789895186460⟩), (false, ⟨false, 49336019576179745⟩), (false, ⟨false, 48890634416676388⟩), (false, ⟨false, 48667941836924709⟩), (false, ⟨false, 48612268691986789⟩), (true, ⟨false, 28504650208214859⟩), (true, ⟨false, 14252325104107429⟩), (true, ⟨false, 7126162552053714⟩), (true, ⟨false, 3563081276026857⟩), (true, ⟨false, 1781540638013428⟩), (true, ⟨false, 1336155478510071⟩), (true, ⟨false, 1224809188634231⟩), (true, ⟨false, 1210890902399751⟩)], [(false, ⟨false, 47637988655573196⟩), (false, ⟨false, 47150848637366399⟩), (false, ⟨false, 46907278628263001⟩), (false, ⟨false, 46785493623711302⟩), (false, ⟨false, 46724601121435452⟩), (false, ⟨false, 46694154870297527⟩), (false, ⟨false, 46678931744728565⟩), (false, ⟨false, 46671320181944084⟩), (false, ⟨false, 46667514400551843⟩), (false, ⟨false, 46665611509855723⟩), (false, ⟨false, 46664660064507663⟩), (false, ⟨false, 46664184341833633⟩), (true, ⟨false, 605445451199875⟩), (true, ⟨false, 302722725599937⟩), (true, ⟨false, 151361362799968⟩), (true, ⟨false, 75680681399984⟩), (true, ⟨false, 37840340699992⟩), (true, ⟨false, 18920170349996⟩), (true, ⟨false, 9460085174998⟩), (true, ⟨false, 4730042587499⟩), (true, ⟨false, 2365021293749⟩), (true, ⟨false, 1182510646874⟩), (true, ⟨false, 591255323437⟩), (true, ⟨false, 295627661718⟩), (false, ⟨false, 46663946480496618⟩), (false, ⟨false, 46663827549828110⟩), (false, ⟨false, 46663768084493856⟩), (false, ⟨false, 46663738351826729⟩), (false, ⟨false, 46663723485493166⟩), (false, ⟨false, 46663716052326384⟩), (false, ⟨false, 46663712335742993⟩), (false, ⟨false, 46663710477451298⟩), (false, ⟨false, 46663709548305450⟩), (false, ⟨false, 46663709083732526⟩), (false, ⟨false, 46663708851446064⟩), (false, ⟨false, 46663708735302833⟩), (true, ⟨false, 147813830859⟩), (true, ⟨false, 73906915429⟩), (true, ⟨false, 36953457714⟩), (true, ⟨false, 18476728857⟩), (true, ⟨false, 9238364428⟩), (true, ⟨false, 4619182214⟩), (true, ⟨false, 2309591107⟩), (true, ⟨false, 1154795553⟩), (true, ⟨false, 577397776⟩), (true, ⟨false, 288698888⟩), (true, ⟨false, 144349444⟩), (true, ⟨false, 72174722⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) .leafJointInward))

private theorem ok_bn_p37_330 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_330 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_331 : SlimCountTreeJ := .split 0 t_bn_p37_329 t_bn_p37_330

private theorem ok_bn_p37_331 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_331 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_329 ok_bn_p37_330

private def t_bn_p37_332 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_332 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨86807, 400000⟩, lamU := ⟨99208, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_332 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_333 : SlimCountTreeJ := .split 1 t_bn_p37_331 t_bn_p37_332

private theorem ok_bn_p37_333 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_333 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨74406, 400000⟩, lamU := ⟨86807, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨86807, 400000⟩, lamU := ⟨99208, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_331 ok_bn_p37_332

private def t_bn_p37_334 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 75779689838173491⟩), (false, ⟨false, 59104793411725484⟩), (false, ⟨false, 57020431358419483⟩), (false, ⟨false, 56955295044253670⟩), (true, ⟨false, 33349792852896013⟩), (true, ⟨false, 16674896426448006⟩), (true, ⟨false, 12506172319836004⟩), (true, ⟨false, 10421810266530003⟩), (true, ⟨false, 10161265009866753⟩), (true, ⟨false, 10030992381535128⟩), (true, ⟨false, 10014708302993674⟩)], [(false, ⟨false, 56501376354910664⟩), (false, ⟨false, 56274417010239161⟩), (false, ⟨false, 56160937337903409⟩), (false, ⟨false, 56104197501735533⟩), (false, ⟨false, 56075827583651595⟩), (false, ⟨false, 56061642624609626⟩), (false, ⟨false, 56054550145088642⟩), (false, ⟨false, 56051003905328150⟩), (false, ⟨false, 55944589007515254⟩), (false, ⟨false, 55891381558608806⟩), (false, ⟨false, 55878079696382194⟩), (false, ⟨false, 55871428765268888⟩), (false, ⟨false, 55868103299712235⟩)], (.normalized 17 (.active ⟨[0, 0, 0, 4037698], [0, 0, 0, 4324029], [0, 0, 0, 4610359], [0, 0, 0, 4896690], [0, 0, 0, 5183021]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 75779689838173491⟩), (false, ⟨false, 59104793411725484⟩), (false, ⟨false, 57020431358419483⟩), (false, ⟨false, 56955295044253670⟩), (true, ⟨false, 33349792852896013⟩), (true, ⟨false, 16674896426448006⟩), (true, ⟨false, 12506172319836004⟩), (true, ⟨false, 10421810266530003⟩), (true, ⟨false, 10161265009866753⟩), (true, ⟨false, 10030992381535128⟩), (true, ⟨false, 10014708302993674⟩)], [(false, ⟨false, 56501376354910664⟩), (false, ⟨false, 56274417010239161⟩), (false, ⟨false, 56160937337903409⟩), (false, ⟨false, 56104197501735533⟩), (false, ⟨false, 56075827583651595⟩), (false, ⟨false, 56061642624609626⟩), (false, ⟨false, 56054550145088642⟩), (false, ⟨false, 56051003905328150⟩), (false, ⟨false, 55944589007515254⟩), (false, ⟨false, 55891381558608806⟩), (false, ⟨false, 55878079696382194⟩), (false, ⟨false, 55871428765268888⟩), (false, ⟨false, 55868103299712235⟩)], (.coupledZero 18)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 3 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 3811387], [0, 0, 0, 4098273], [0, 0, 0, 4385159], [0, 0, 0, 4672045], [0, 0, 0, 4958931]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75168358827374462⟩), (false, ⟨false, 60916033723267032⟩), (false, ⟨false, 53789871171213317⟩), (false, ⟨false, 50226789895186460⟩), (false, ⟨false, 49336019576179745⟩), (false, ⟨false, 48890634416676388⟩), (false, ⟨false, 48667941836924709⟩), (false, ⟨false, 48612268691986789⟩), (true, ⟨false, 28504650208214859⟩), (true, ⟨false, 14252325104107429⟩), (true, ⟨false, 7126162552053714⟩), (true, ⟨false, 3563081276026857⟩), (true, ⟨false, 1781540638013428⟩), (true, ⟨false, 1336155478510071⟩), (true, ⟨false, 1224809188634231⟩), (true, ⟨false, 1210890902399751⟩)], [(false, ⟨false, 47637988655573196⟩), (false, ⟨false, 47150848637366399⟩), (false, ⟨false, 46907278628263001⟩), (false, ⟨false, 46785493623711302⟩), (false, ⟨false, 46724601121435452⟩), (false, ⟨false, 46694154870297527⟩), (false, ⟨false, 46678931744728565⟩), (false, ⟨false, 46671320181944084⟩), (false, ⟨false, 46667514400551843⟩), (false, ⟨false, 46665611509855723⟩), (false, ⟨false, 46664660064507663⟩), (false, ⟨false, 46664184341833633⟩), (true, ⟨false, 605445451199875⟩), (true, ⟨false, 302722725599937⟩), (true, ⟨false, 151361362799968⟩), (true, ⟨false, 75680681399984⟩), (true, ⟨false, 37840340699992⟩), (true, ⟨false, 18920170349996⟩), (true, ⟨false, 9460085174998⟩), (true, ⟨false, 4730042587499⟩), (true, ⟨false, 2365021293749⟩), (true, ⟨false, 1182510646874⟩), (true, ⟨false, 591255323437⟩), (true, ⟨false, 295627661718⟩), (false, ⟨false, 46663946480496618⟩), (false, ⟨false, 46663827549828110⟩), (false, ⟨false, 46663768084493856⟩), (false, ⟨false, 46663738351826729⟩), (false, ⟨false, 46663723485493166⟩), (false, ⟨false, 46663716052326384⟩), (false, ⟨false, 46663712335742993⟩), (false, ⟨false, 46663710477451298⟩), (false, ⟨false, 46663709548305450⟩), (false, ⟨false, 46663709083732526⟩), (false, ⟨false, 46663708851446064⟩), (false, ⟨false, 46663708735302833⟩), (true, ⟨false, 147813830859⟩), (true, ⟨false, 73906915429⟩), (true, ⟨false, 36953457714⟩), (true, ⟨false, 18476728857⟩), (true, ⟨false, 9238364428⟩), (true, ⟨false, 4619182214⟩), (true, ⟨false, 2309591107⟩), (true, ⟨false, 1154795553⟩), (true, ⟨false, 577397776⟩), (true, ⟨false, 288698888⟩), (true, ⟨false, 144349444⟩), (true, ⟨false, 72174722⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 76101837631300721⟩), (false, ⟨false, 59588015101416329⟩), (false, ⟨false, 58555901193298554⟩), (false, ⟨false, 58297872716269110⟩), (false, ⟨false, 58168858477754388⟩), (false, ⟨false, 58104351358497027⟩), (false, ⟨false, 58072097798868347⟩), (false, ⟨false, 58055971019054007⟩), (true, ⟨false, 33027645059768784⟩), (true, ⟨false, 16513822529884392⟩), (true, ⟨false, 12385366897413294⟩), (true, ⟨false, 11353252989295519⟩), (true, ⟨false, 10837196035236632⟩), (true, ⟨false, 10579167558207188⟩), (true, ⟨false, 10450153319692466⟩), (true, ⟨false, 10434026539878125⟩)], [(false, ⟨false, 57587790442568942⟩), (false, ⟨false, 57353700154326409⟩), (false, ⟨false, 57236655010205143⟩), (false, ⟨false, 57178132438144510⟩), (false, ⟨false, 57148871152114193⟩), (false, ⟨false, 57134240509099035⟩), (false, ⟨false, 57126925187591456⟩), (false, ⟨false, 57123267526837666⟩), (false, ⟨false, 57068388327793502⟩), (false, ⟨false, 57040948728271420⟩), (false, ⟨false, 57027228928510379⟩), (false, ⟨false, 57020369028629859⟩), (false, ⟨false, 57016939078689599⟩)], (.normalized 17 (.active ⟨[0, 0, 0, 5174532], [0, 0, 0, 5461418], [0, 0, 0, 5748304], [0, 0, 0, 6035190], [0, 0, 0, 6322076]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p37_334 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_334 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_335 : SlimCountTreeJ := .split 3 t_bn_p37_333 t_bn_p37_334

private theorem ok_bn_p37_335 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_335 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_333 ok_bn_p37_334

private def t_bn_p37_336 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_336 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_336 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_337 : SlimCountTreeJ := .split 2 t_bn_p37_335 t_bn_p37_336

private theorem ok_bn_p37_337 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_337 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_335 ok_bn_p37_336

private def t_bn_p37_338 : SlimCountTreeJ := .split 1 t_bn_p37_328 t_bn_p37_337

private theorem ok_bn_p37_338 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_338 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_328 ok_bn_p37_337

private def t_bn_p37_339 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p37_339 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_339 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_340 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4], 3, true⟩)))) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p37_340 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_340 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_341 : SlimCountTreeJ := .split 1 t_bn_p37_339 t_bn_p37_340

private theorem ok_bn_p37_341 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_341 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_339 ok_bn_p37_340

private def t_bn_p37_342 : SlimCountTreeJ := .split 3 t_bn_p37_338 t_bn_p37_341

private theorem ok_bn_p37_342 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_342 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_338 ok_bn_p37_341

private def t_bn_p37_343 : SlimCountTreeJ := .split 1 t_bn_p37_297 t_bn_p37_342

private theorem ok_bn_p37_343 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_343 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_297 ok_bn_p37_342

private def t_bn_p37_344 : SlimCountTreeJ := .split 3 t_bn_p37_264 t_bn_p37_343

private theorem ok_bn_p37_344 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_344 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_264 ok_bn_p37_343

private def t_bn_p37_345 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_345 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 50000⟩, lamU := ⟨24802, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_345 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_346 : SlimCountTreeJ := .split 1 t_bn_p37_344 t_bn_p37_345

private theorem ok_bn_p37_346 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 5
      spec_bn_p37.rootBoxShift t_bn_p37_346 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 50000⟩, lamU := ⟨24802, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_344 ok_bn_p37_345

private def t_bn_p37_347 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))))

private theorem ok_bn_p37_347 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_347 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_348 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 2, true⟩)) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 14360748], [0, 0, 0, 13123299], [0, 0, 0, 11885849], [0, 0, 0, 10648400], [0, 0, 0, 9410950]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 88333796097752726⟩), (false, ⟨false, 73611496748127271⟩), (false, ⟨false, 73496478784458322⟩), (false, ⟨false, 73467724293541084⟩), (true, ⟨false, 106119902179379780⟩), (true, ⟨false, 98758752504567052⟩), (true, ⟨false, 97838608795215461⟩), (true, ⟨false, 97378536940539665⟩), (true, ⟨false, 97148501013201767⟩), (true, ⟨false, 97033483049532818⟩), (true, ⟨false, 96975974067698344⟩), (true, ⟨false, 96947219576781107⟩)], [(true, ⟨false, 96927893133056704⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 11175760], [0, 0, 0, 10233486], [0, 0, 0, 9291213], [0, 0, 0, 8348940], [0, 0, 0, 7406666]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 4, true⟩))))

private theorem ok_bn_p37_348 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_348 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_349 : SlimCountTreeJ := .split 3 t_bn_p37_347 t_bn_p37_348

private theorem ok_bn_p37_349 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_349 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_347 ok_bn_p37_348

private def t_bn_p37_350 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward)))

private theorem ok_bn_p37_350 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_350 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_351 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward))))

private theorem ok_bn_p37_351 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_351 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_352 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.slim (.leaf ⟨⟨[(false, ⟨false, 83152241455164265⟩), (false, ⟨false, 78406878065676818⟩), (false, ⟨false, 77220537218304956⟩), (false, ⟨false, 76627366794619025⟩), (false, ⟨false, 76479074188697542⟩), (false, ⟨false, 76404927885736801⟩), (false, ⟨false, 76367854734256430⟩), (true, ⟨false, 56944360673849358⟩), (true, ⟨false, 47453633894874465⟩), (true, ⟨false, 42708270505387018⟩), (true, ⟨false, 41521929658015156⟩), (true, ⟨false, 41484856506534785⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p37_352 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_30 spec_bn_p37 6
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_352 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_353 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p37_353 :
    checkJointSubtreeFast sqN_bn_p37 pc_bn_p37_31 spec_bn_p37 6
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_353 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_354 : SlimCountTreeJ := .split 0 t_bn_p37_352 t_bn_p37_353

private theorem ok_bn_p37_354 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_354 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p37_30_eq pc_bn_p37_31_eq ok_bn_p37_352 ok_bn_p37_353

private def t_bn_p37_355 : SlimCountTreeJ := .split 1 t_bn_p37_351 t_bn_p37_354

private theorem ok_bn_p37_355 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_355 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨49604, 400000⟩, lamU := ⟨62005, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨62005, 400000⟩, lamU := ⟨74406, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_351 ok_bn_p37_354

private def t_bn_p37_356 : SlimCountTreeJ := .split 3 t_bn_p37_350 t_bn_p37_355

private theorem ok_bn_p37_356 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_356 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_350 ok_bn_p37_355

private def t_bn_p37_357 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 76101837631300721⟩), (false, ⟨false, 59588015101416329⟩), (false, ⟨false, 58555901193298554⟩), (false, ⟨false, 58297872716269110⟩), (false, ⟨false, 58168858477754388⟩), (false, ⟨false, 58104351358497027⟩), (false, ⟨false, 58072097798868347⟩), (false, ⟨false, 58055971019054007⟩), (true, ⟨false, 33027645059768784⟩), (true, ⟨false, 16513822529884392⟩), (true, ⟨false, 12385366897413294⟩), (true, ⟨false, 11353252989295519⟩), (true, ⟨false, 10837196035236632⟩), (true, ⟨false, 10579167558207188⟩), (true, ⟨false, 10450153319692466⟩), (true, ⟨false, 10434026539878125⟩)], [(false, ⟨false, 57587790442568942⟩), (false, ⟨false, 57353700154326409⟩), (false, ⟨false, 57236655010205143⟩), (false, ⟨false, 57178132438144510⟩), (false, ⟨false, 57148871152114193⟩), (false, ⟨false, 57134240509099035⟩), (false, ⟨false, 57126925187591456⟩), (false, ⟨false, 57123267526837666⟩), (false, ⟨false, 57068388327793502⟩), (false, ⟨false, 57040948728271420⟩), (false, ⟨false, 57027228928510379⟩), (false, ⟨false, 57020369028629859⟩), (false, ⟨false, 57016939078689599⟩)], .fast⟩, [], [4], 2, true⟩)) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p37_357 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_357 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_358 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 75779689838173491⟩), (false, ⟨false, 59104793411725484⟩), (false, ⟨false, 57020431358419483⟩), (false, ⟨false, 56955295044253670⟩), (true, ⟨false, 33349792852896013⟩), (true, ⟨false, 16674896426448006⟩), (true, ⟨false, 12506172319836004⟩), (true, ⟨false, 10421810266530003⟩), (true, ⟨false, 10161265009866753⟩), (true, ⟨false, 10030992381535128⟩), (true, ⟨false, 10014708302993674⟩)], [(false, ⟨false, 56501376354910664⟩), (false, ⟨false, 56274417010239161⟩), (false, ⟨false, 56160937337903409⟩), (false, ⟨false, 56104197501735533⟩), (false, ⟨false, 56075827583651595⟩), (false, ⟨false, 56061642624609626⟩), (false, ⟨false, 56054550145088642⟩), (false, ⟨false, 56051003905328150⟩), (false, ⟨false, 55944589007515254⟩), (false, ⟨false, 55891381558608806⟩), (false, ⟨false, 55878079696382194⟩), (false, ⟨false, 55871428765268888⟩), (false, ⟨false, 55868103299712235⟩)], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 72412007355339400⟩), (false, ⟨false, 57420952170308439⟩), (false, ⟨false, 53673188374050698⟩), (false, ⟨false, 51799306475921828⟩), (false, ⟨false, 50862365526857393⟩), (false, ⟨false, 50628130289591284⟩), (false, ⟨false, 50511012670958229⟩), (false, ⟨false, 50452453861641702⟩), (false, ⟨false, 50423174456983438⟩), (true, ⟨false, 29982110370061922⟩), (true, ⟨false, 14991055185030961⟩), (true, ⟨false, 7495527592515480⟩), (true, ⟨false, 5621645694386610⟩), (true, ⟨false, 5387410457120501⟩), (true, ⟨false, 5270292838487446⟩), (true, ⟨false, 5255653136158314⟩)], [(false, ⟨false, 49424014773020193⟩), (false, ⟨false, 48924434931038570⟩), (false, ⟨false, 48674645010047759⟩), (false, ⟨false, 48549750049552353⟩), (false, ⟨false, 48487302569304650⟩), (false, ⟨false, 48471690699242724⟩), (false, ⟨false, 48463884764211761⟩), (false, ⟨false, 48459981796696280⟩), (false, ⟨false, 48458030312938539⟩), (false, ⟨false, 48452143463985744⟩), (false, ⟨false, 48449200039509347⟩), (false, ⟨false, 48447728327271148⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 76101837631300721⟩), (false, ⟨false, 59588015101416329⟩), (false, ⟨false, 58555901193298554⟩), (false, ⟨false, 58297872716269110⟩), (false, ⟨false, 58168858477754388⟩), (false, ⟨false, 58104351358497027⟩), (false, ⟨false, 58072097798868347⟩), (false, ⟨false, 58055971019054007⟩), (true, ⟨false, 33027645059768784⟩), (true, ⟨false, 16513822529884392⟩), (true, ⟨false, 12385366897413294⟩), (true, ⟨false, 11353252989295519⟩), (true, ⟨false, 10837196035236632⟩), (true, ⟨false, 10579167558207188⟩), (true, ⟨false, 10450153319692466⟩), (true, ⟨false, 10434026539878125⟩)], [(false, ⟨false, 57587790442568942⟩), (false, ⟨false, 57353700154326409⟩), (false, ⟨false, 57236655010205143⟩), (false, ⟨false, 57178132438144510⟩), (false, ⟨false, 57148871152114193⟩), (false, ⟨false, 57134240509099035⟩), (false, ⟨false, 57126925187591456⟩), (false, ⟨false, 57123267526837666⟩), (false, ⟨false, 57068388327793502⟩), (false, ⟨false, 57040948728271420⟩), (false, ⟨false, 57027228928510379⟩), (false, ⟨false, 57020369028629859⟩), (false, ⟨false, 57016939078689599⟩)], (.coupledZero 12)⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p37_358 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_358 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_359 : SlimCountTreeJ := .split 3 t_bn_p37_357 t_bn_p37_358

private theorem ok_bn_p37_359 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_359 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_357 ok_bn_p37_358

private def t_bn_p37_360 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_360 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_360 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_361 : SlimCountTreeJ := .split 2 t_bn_p37_359 t_bn_p37_360

private theorem ok_bn_p37_361 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_361 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_359 ok_bn_p37_360

private def t_bn_p37_362 : SlimCountTreeJ := .split 1 t_bn_p37_356 t_bn_p37_361

private theorem ok_bn_p37_362 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_362 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_356 ok_bn_p37_361

private def t_bn_p37_363 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 11013733], [0, 0, 0, 10542597], [0, 0, 0, 10071460], [0, 0, 0, 9600323], [0, 0, 0, 9129187]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) .leafJointInward)))

private theorem ok_bn_p37_363 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_363 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_364 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 4, true⟩))))

private theorem ok_bn_p37_364 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_364 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_365 : SlimCountTreeJ := .split 3 t_bn_p37_363 t_bn_p37_364

private theorem ok_bn_p37_365 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_365 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_363 ok_bn_p37_364

private def t_bn_p37_366 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 0 (.slim (.leaf ⟨⟨[(false, ⟨false, 76737251392798490⟩), (false, ⟨false, 72699696942580697⟩), (false, ⟨false, 72195002636303473⟩), (false, ⟨false, 72068829059734167⟩), (false, ⟨false, 72053057362663003⟩), (true, ⟨false, 48450653402613506⟩), (true, ⟨false, 40375544502177921⟩), (true, ⟨false, 36337990051960129⟩), (true, ⟨false, 35833295745682905⟩), (true, ⟨false, 35770208957398252⟩)], [(false, ⟨false, 72042372191917769⟩)], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [3], 2, true⟩)) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p37_366 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_366 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_367 : SlimCountTreeJ := .split 1 t_bn_p37_365 t_bn_p37_366

private theorem ok_bn_p37_367 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_367 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨24802, 200000⟩, lamU := ⟨37203, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨37203, 200000⟩, lamU := ⟨49604, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_365 ok_bn_p37_366

private def t_bn_p37_368 : SlimCountTreeJ := .split 3 t_bn_p37_362 t_bn_p37_367

private theorem ok_bn_p37_368 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_368 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_362 ok_bn_p37_367

private def t_bn_p37_369 : SlimCountTreeJ := .split 1 t_bn_p37_349 t_bn_p37_368

private theorem ok_bn_p37_369 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_369 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨12401, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 100000⟩, lamU := ⟨24802, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_349 ok_bn_p37_368

private def t_bn_p37_370 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 48565583811462326⟩), (false, ⟨false, 45126339417297874⟩), (false, ⟨false, 44266528318756761⟩), (false, ⟨false, 44051575544121482⟩), (false, ⟨false, 43944099156803843⟩), (false, ⟨false, 43917230059974433⟩), (false, ⟨false, 43910512785767080⟩), (true, ⟨false, 13756977576657805⟩), (true, ⟨false, 12037355379575579⟩), (true, ⟨false, 11929878992257939⟩), (true, ⟨false, 11876140798599119⟩), (true, ⟨false, 11849271701769709⟩), (true, ⟨false, 11835837153355004⟩)], [(false, ⟨false, 43411125431414221⟩), (false, ⟨false, 43286278592826006⟩), (false, ⟨false, 43223855173531899⟩), (false, ⟨false, 43192643463884845⟩), (false, ⟨false, 43177037609061318⟩), (false, ⟨false, 43169234681649555⟩), (false, ⟨false, 43165333217943673⟩), (false, ⟨false, 43161613682843216⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))

private theorem ok_bn_p37_370 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_370 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_371 : SlimCountTreeJ := .split 3 t_bn_p37_369 t_bn_p37_370

private theorem ok_bn_p37_371 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_371 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_369 ok_bn_p37_370

private def t_bn_p37_372 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p37_372 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 50000⟩, lamU := ⟨24802, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ } t_bn_p37_372 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_373 : SlimCountTreeJ := .split 1 t_bn_p37_371 t_bn_p37_372

private theorem ok_bn_p37_373 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 6
      spec_bn_p37.rootBoxShift t_bn_p37_373 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 50000⟩, lamU := ⟨12401, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨12401, 50000⟩, lamU := ⟨24802, 50000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨18931, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p37_371 ok_bn_p37_372

private def t_bn_p37_374 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p37_374 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 7
      spec_bn_p37.rootBoxShift t_bn_p37_374 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_375 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p37_375 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 8
      spec_bn_p37.rootBoxShift t_bn_p37_375 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_376 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p37_376 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 9
      spec_bn_p37.rootBoxShift t_bn_p37_376 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_377 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p37_377 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 10
      spec_bn_p37.rootBoxShift t_bn_p37_377 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_378 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p37_378 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 11
      spec_bn_p37.rootBoxShift t_bn_p37_378 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_379 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p37_379 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 12
      spec_bn_p37.rootBoxShift t_bn_p37_379 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_380 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p37_380 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 13
      spec_bn_p37.rootBoxShift t_bn_p37_380 = true := by
  prawitz_kernel_rfl

private def t_bn_p37_381 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p37_381 :
    checkJointSubtreeFast sqN_bn_p37 rc0_bn_p37 spec_bn_p37 14
      spec_bn_p37.rootBoxShift t_bn_p37_381 = true := by
  prawitz_kernel_rfl

private def roots_bn_p37 : List SlimCountTreeJ :=
  [t_bn_p37_1, t_bn_p37_2, t_bn_p37_3, t_bn_p37_4, t_bn_p37_27, t_bn_p37_346, t_bn_p37_373, t_bn_p37_374, t_bn_p37_375, t_bn_p37_376, t_bn_p37_377, t_bn_p37_378, t_bn_p37_379, t_bn_p37_380, t_bn_p37_381]

private theorem roots_bn_p37_ok :
    checkJointCountForestFast spec_bn_p37 roots_bn_p37 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p37_eq rc0_bn_p37_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p37_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p37_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p37_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p37_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p37_27
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p37_346
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p37_373
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p37_374
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p37_375
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p37_376
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p37_377
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p37_378
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p37_379
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p37_380
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_bn_p37_381
    (by decide))))))))))))))))

theorem bn_p37_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p37 P H) :
    Real.sqrt (spec_bn_p37.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p37.n H - gaussianCDF (H / Real.sqrt (spec_bn_p37.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p37_ok

end BerryEsseen.Data.Finite12To14.N14

end
