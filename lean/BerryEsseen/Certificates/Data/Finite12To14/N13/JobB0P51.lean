module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p51 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨51, 100⟩, pU := ⟨52, 100⟩,
    lamMax := ⟨44271, 500000⟩, d0 := ⟨1373, 50000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨10249, 10000⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨8, 5⟩,
    outer0 := ⟨8617, 25000⟩, outer1 := ⟨64881, 200000⟩,
    hMinus := ⟨705831, 500000⟩, hPlus := ⟨705831, 500000⟩,
    dCap := ⟨100873, 200000⟩,
    bCharge := ⟨50329, 250000⟩, gCharge := ⟨137953, 12500⟩, hCharge := ⟨1711327, 500000⟩,
    gapA := ⟨959763, 1000000⟩, gapB := ⟨180133, 200000⟩,
    quads := [
    { a := ⟨false, 437797, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 25433, 500000⟩, ⟨true, 1691, 200000⟩)),
    useAlloc := false }

private def sqN_b0_p51 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_b0_p51_eq :
    sqN_b0_p51 = sqrtCheckedF (DInterval.ofNat spec_b0_p51.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p51 : ProbSlabCache :=
  { n := 13, pL := ⟨51, 100⟩, pU := ⟨52, 100⟩,
    massTbl := [(⟨false, 82781983043897⟩, ⟨false, 108230279553481⟩), (⟨false, 1165846261201557⟩, ⟨false, 1464421945795068⟩), (⟨false, 7578000697810140⟩, ⟨false, 9145165620679374⟩), (⟨false, 30101502771856802⟩, ⟨false, 34900938185041500⟩), (⟨false, 81524903340446280⟩, ⟨false, 90813665685567110⟩), (⟨false, 158973561513870246⟩, ⟨false, 170136622651736169⟩), (⟨false, 229628477742256164⟩, ⟨false, 236107966128940620⟩), (⟨false, 245745025970935920⟩, ⟨false, 248764184220780228⟩), (⟨false, 191831576395679649⟩, ⟨false, 202120899679383399⟩), (⟨false, 110923020364848835⟩, ⟨false, 121646837769998970⟩), (⟨false, 46180196233528786⟩, ⟨false, 52713629700333030⟩), (⟨false, 13108664236975710⟩, ⟨false, 15574481502371142⟩), (⟨false, 2273951959475378⟩, ⟨false, 2812059160150344⟩), (⟨false, 182058948089865⟩, ⟨false, 234338263345861⟩)],
    cumHiTbl := [⟨false, 108230279553481⟩, ⟨false, 1572652225348549⟩, ⟨false, 10717817846027923⟩, ⟨false, 45618756031069423⟩, ⟨false, 136432421716636533⟩, ⟨false, 306569044368372702⟩, ⟨false, 542677010497313322⟩, ⟨false, 788422036468250958⟩, ⟨false, 980253612863931894⟩, ⟨false, 1091176633228781444⟩, ⟨false, 1137356829462310516⟩, ⟨false, 1150465493699286304⟩, ⟨false, 1152739445658761708⟩, ⟨false, 1152921504606851575⟩],
    cdfMidTbl := [⟨⟨false, 94720142264997⟩, ⟨false, 94720142264999⟩⟩, ⟨⟨false, 1402248704046764⟩, ⟨false, 1402248704046779⟩⟩, ⟨⟨false, 9732688406945012⟩, ⟨false, 9732688406945183⟩⟩, ⟨⟨false, 42167012061184662⟩, ⟨false, 42167012061185119⟩⟩, ⟨⟨false, 128268438256717982⟩, ⟨false, 128268438256719154⟩⟩, ⟨⟨false, 292837555954160297⟩, ⟨false, 292837555954162756⟩⟩, ⟨⟨false, 525835756955348777⟩, ⟨false, 525835756955354668⟩⟩, ⟨⟨false, 773246217812281865⟩, ⟨false, 773246217812289472⟩⟩, ⟨⟨false, 970281868340097107⟩, ⟨false, 970281868340106001⟩⟩, ⟨⟨false, 1086517103187548112⟩, ⟨false, 1086517103187557721⟩⟩, ⟨⟨false, 1135887120462960374⟩, ⟨false, 1135887120462970269⟩⟩, ⟨⟨false, 1150184529402137816⟩, ⟨false, 1150184529402147867⟩⟩, ⟨⟨false, 1152714826860445864⟩, ⟨false, 1152714826860455928⟩⟩, ⟨⟨false, 1152921504606842159⟩, ⟨false, 1152921504606852225⟩⟩] }

private theorem rc0_b0_p51_eq :
    rc0_b0_p51 = buildProbSlabCache spec_b0_p51.n
      spec_b0_p51.rootBoxShift.pL spec_b0_p51.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p51_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_1 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 0
      spec_b0_p51.rootBoxShift t_b0_p51_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_2 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 1
      spec_b0_p51.rootBoxShift t_b0_p51_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_3 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 2
      spec_b0_p51.rootBoxShift t_b0_p51_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_4 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 3
      spec_b0_p51.rootBoxShift t_b0_p51_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_5 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 4
      spec_b0_p51.rootBoxShift t_b0_p51_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_6 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 5
      spec_b0_p51.rootBoxShift t_b0_p51_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_7 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))))) .leafJointInward))

private theorem ok_b0_p51_7 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨44271, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1373, 50000⟩ } t_b0_p51_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_8 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))))) .leafJointInward))

private theorem ok_b0_p51_8 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨44271, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1373, 50000⟩ } t_b0_p51_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_9 : SlimCountTreeJ := .split 2 t_b0_p51_7 t_b0_p51_8

private theorem ok_b0_p51_9 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨44271, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1373, 50000⟩ } t_b0_p51_9 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨44271, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1373, 50000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨44271, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1373, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_7 ok_b0_p51_8

private def t_b0_p51_10 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p51_10 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨44271, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1373, 50000⟩ } t_b0_p51_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_11 : SlimCountTreeJ := .split 3 t_b0_p51_9 t_b0_p51_10

private theorem ok_b0_p51_11 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      spec_b0_p51.rootBoxShift t_b0_p51_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨44271, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1373, 50000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨44271, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1373, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_9 ok_b0_p51_10

private def t_b0_p51_12 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 2, true⟩))) .leafJointInward)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩))))) .leafJointInward)))

private theorem ok_b0_p51_12 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨44271, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1373, 50000⟩ } t_b0_p51_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_13 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))))

private theorem ok_b0_p51_13 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨44271, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1373, 50000⟩ } t_b0_p51_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_14 : SlimCountTreeJ := .split 3 t_b0_p51_12 t_b0_p51_13

private theorem ok_b0_p51_14 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      spec_b0_p51.rootBoxShift t_b0_p51_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨44271, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1373, 50000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨44271, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 50000⟩, a0U := ⟨1373, 50000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_12 ok_b0_p51_13

private def t_b0_p51_15 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_15 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 8
      spec_b0_p51.rootBoxShift t_b0_p51_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_16 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_16 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 9
      spec_b0_p51.rootBoxShift t_b0_p51_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_17 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_17 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 10
      spec_b0_p51.rootBoxShift t_b0_p51_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_18 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_18 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 11
      spec_b0_p51.rootBoxShift t_b0_p51_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_19 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_19 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 12
      spec_b0_p51.rootBoxShift t_b0_p51_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_20 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_20 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 13
      spec_b0_p51.rootBoxShift t_b0_p51_20 = true := by
  prawitz_kernel_rfl

private def roots_b0_p51 : List SlimCountTreeJ :=
  [t_b0_p51_1, t_b0_p51_2, t_b0_p51_3, t_b0_p51_4, t_b0_p51_5, t_b0_p51_6, t_b0_p51_11, t_b0_p51_14, t_b0_p51_15, t_b0_p51_16, t_b0_p51_17, t_b0_p51_18, t_b0_p51_19, t_b0_p51_20]

private theorem roots_b0_p51_ok :
    checkJointCountForestFast spec_b0_p51 roots_b0_p51 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p51_eq rc0_b0_p51_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p51_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p51_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p51_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p51_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p51_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p51_6
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p51_11
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p51_14
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p51_15
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p51_16
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p51_17
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p51_18
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p51_19
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p51_20
    (by decide)))))))))))))))

theorem b0_p51_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p51 P H) :
    Real.sqrt (spec_b0_p51.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p51.n H - gaussianCDF (H / Real.sqrt (spec_b0_p51.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p51_ok

end BerryEsseen.Data.Finite12To14.N13

end
