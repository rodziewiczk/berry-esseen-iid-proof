module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p52 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨52, 100⟩, pU := ⟨53, 100⟩,
    lamMax := ⟨168591, 1000000⟩, d0 := ⟨27637, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨211547, 200000⟩,
    rNeg := ⟨9, 5⟩, rPos := ⟨17, 10⟩,
    outer0 := ⟨6103, 15625⟩, outer1 := ⟨97501, 250000⟩,
    hMinus := ⟨285693, 200000⟩, hPlus := ⟨285693, 200000⟩,
    dCap := ⟨402793, 500000⟩,
    bCharge := ⟨243051, 1000000⟩, gCharge := ⟨318041, 31250⟩, hCharge := ⟨1668341, 500000⟩,
    gapA := ⟨229633, 250000⟩, gapB := ⟨820627, 1000000⟩,
    quads := [
    { a := ⟨false, 20143, 31250⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 8321, 100000⟩, ⟨true, 14321, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p52 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_b0_p52_eq :
    sqN_b0_p52 = sqrtCheckedF (DInterval.ofNat spec_b0_p52.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p52 : ProbSlabCache :=
  { n := 12, pL := ⟨52, 100⟩, pU := ⟨53, 100⟩,
    massTbl := [(⟨false, 133959659528469⟩, ⟨false, 172462464674789⟩), (⟨false, 1812730711917156⟩, ⟨false, 2242012040772252⟩), (⟨false, 11242787287741548⟩, ⟨false, 13358655076267974⟩), (⟨false, 42260122429099520⟩, ⟨false, 48239587775412220⟩), (⟨false, 107223821269577100⟩, ⟨false, 117583995202567245⟩), (⟨false, 193459149865109304⟩, ⟨false, 203812258351116096⟩), (⟨false, 254515406382820968⟩, ⟨false, 257596048749327288⟩), (⟨false, 239196330981517536⟩, ⟨false, 246005772734764152⟩), (⟨false, 161955849102069330⟩, ⟨false, 173381728124235015⟩), (⟨false, 77978742160255640⟩, ⟨false, 86895807003162740⟩), (⟨false, 25343091202083072⟩, ⟨false, 29396666624474226⟩), (⟨false, 4991820994349688⟩, ⟨false, 6027169559369952⟩), (⟨false, 450650506434347⟩, ⟨false, 566382955047176⟩)],
    cumHiTbl := [⟨false, 172462464674789⟩, ⟨false, 2414474505447041⟩, ⟨false, 15773129581715015⟩, ⟨false, 64012717357127235⟩, ⟨false, 181596712559694480⟩, ⟨false, 385408970910810576⟩, ⟨false, 643005019660137864⟩, ⟨false, 882201350641656192⟩, ⟨false, 1044157199743726017⟩, ⟨false, 1122135941903981877⟩, ⟨false, 1147479033106065015⟩, ⟨false, 1152470854100414727⟩, ⟨false, 1152921504606849075⟩],
    cdfMidTbl := [⟨⟨false, 152097843090208⟩, ⟨false, 152097843090209⟩⟩, ⟨⟨false, 2169395551444540⟩, ⟨false, 2169395551444565⟩⟩, ⟨⟨false, 14432442146967010⟩, ⟨false, 14432442146967101⟩⟩, ⟨⟨false, 59612087498891830⟩, ⟨false, 59612087498892141⟩⟩, ⟨⟨false, 171966731860915630⟩, ⟨false, 171966731860916436⟩⟩, ⟨⟨false, 370657050311651830⟩, ⟨false, 370657050311653428⟩⟩, ⟨⟨false, 626862987261285886⟩, ⟨false, 626862987261288408⟩⟩, ⟨⟨false, 869584401213570406⟩, ⟨false, 869584401213574512⟩⟩, ⟨⟨false, 1037253799009556866⟩, ⟨false, 1037253799009561467⟩⟩, ⟨⟨false, 1119617713716357186⟩, ⟨false, 1119617713716362007⟩⟩, ⟨⟨false, 1146927853855980450⟩, ⟨false, 1146927853855985337⟩⟩, ⟨⟨false, 1152416015989301862⟩, ⟨false, 1152416015989306773⟩⟩, ⟨⟨false, 1152921504606844624⟩, ⟨false, 1152921504606849537⟩⟩] }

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
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_b0_p52_7 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168591, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ } t_b0_p52_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_8 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [10], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p52_8 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨168591, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ } t_b0_p52_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_9 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p52_9 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨168591, 4000000⟩, lamU := ⟨337182, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ } t_b0_p52_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_10 : SlimCountTreeJ := .split 1 t_b0_p52_8 t_b0_p52_9

private theorem ok_b0_p52_10 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168591, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ } t_b0_p52_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨168591, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨168591, 4000000⟩, lamU := ⟨337182, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p52_8 ok_b0_p52_9

private def t_b0_p52_11 : SlimCountTreeJ := .split 3 t_b0_p52_7 t_b0_p52_10

private theorem ok_b0_p52_11 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168591, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ } t_b0_p52_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168591, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168591, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p52_7 ok_b0_p52_10

private def t_b0_p52_12 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p52_12 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨168591, 2000000⟩, lamU := ⟨337182, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ } t_b0_p52_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_13 : SlimCountTreeJ := .split 1 t_b0_p52_11 t_b0_p52_12

private theorem ok_b0_p52_13 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168591, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ } t_b0_p52_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168591, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨168591, 2000000⟩, lamU := ⟨337182, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p52_11 ok_b0_p52_12

private def t_b0_p52_14 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward)

private theorem ok_b0_p52_14 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168591, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ } t_b0_p52_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_15 : SlimCountTreeJ := .split 3 t_b0_p52_13 t_b0_p52_14

private theorem ok_b0_p52_15 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 6
      spec_b0_p52.rootBoxShift t_b0_p52_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168591, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168591, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨27637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p52_13 ok_b0_p52_14

private def t_b0_p52_16 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 2, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward))

private theorem ok_b0_p52_16 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 7
      spec_b0_p52.rootBoxShift t_b0_p52_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_17 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_17 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 8
      spec_b0_p52.rootBoxShift t_b0_p52_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_18 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_18 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 9
      spec_b0_p52.rootBoxShift t_b0_p52_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_19 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_19 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 10
      spec_b0_p52.rootBoxShift t_b0_p52_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_20 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_20 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 11
      spec_b0_p52.rootBoxShift t_b0_p52_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_21 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p52_21 :
    checkJointSubtreeFast sqN_b0_p52 rc0_b0_p52 spec_b0_p52 12
      spec_b0_p52.rootBoxShift t_b0_p52_21 = true := by
  prawitz_kernel_rfl

private def roots_b0_p52 : List SlimCountTreeJ :=
  [t_b0_p52_1, t_b0_p52_2, t_b0_p52_3, t_b0_p52_4, t_b0_p52_5, t_b0_p52_6, t_b0_p52_15, t_b0_p52_16, t_b0_p52_17, t_b0_p52_18, t_b0_p52_19, t_b0_p52_20, t_b0_p52_21]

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
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p52_15
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p52_16
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p52_17
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p52_18
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p52_19
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p52_20
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p52_21
    (by decide))))))))))))))

theorem b0_p52_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p52 P H) :
    Real.sqrt (spec_b0_p52.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p52.n H - gaussianCDF (H / Real.sqrt (spec_b0_p52.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p52_ok

end BerryEsseen.Data.Finite12To14.N12

end
