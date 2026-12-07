module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p38 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨38, 100⟩, pU := ⟨39, 100⟩,
    lamMax := ⟨84453, 250000⟩, d0 := ⟨29369, 250000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨3, 2⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨187373, 500000⟩, outer1 := ⟨496961, 1000000⟩,
    hMinus := ⟨413529, 250000⟩, hPlus := ⟨392789, 250000⟩,
    dCap := ⟨1013993, 1000000⟩,
    bCharge := ⟨19171, 1000000⟩, gCharge := ⟨8468353, 1000000⟩, hCharge := ⟨1472451, 500000⟩,
    gapA := ⟨8192, 15625⟩, gapB := ⟨488859, 500000⟩,
    quads := [
    { a := ⟨false, 12816, 15625⟩, fPlus := ⟨false, 310129, 1000000⟩, fMinus := ⟨false, 644699, 1000000⟩, qBudget := ⟨232573, 500000⟩ },
    { a := ⟨false, 847003, 1000000⟩, fPlus := ⟨false, 310129, 1000000⟩, fMinus := ⟨false, 644699, 1000000⟩, qBudget := ⟨50019, 100000⟩ },
    { a := ⟨false, 820539, 1000000⟩, fPlus := ⟨false, 77507, 250000⟩, fMinus := ⟨false, 40309, 62500⟩, qBudget := ⟨465403, 1000000⟩ },
    { a := ⟨false, 169467, 200000⟩, fPlus := ⟨false, 77507, 250000⟩, fMinus := ⟨false, 40309, 62500⟩, qBudget := ⟨250227, 500000⟩ },
    { a := ⟨false, 706303, 1000000⟩, fPlus := ⟨false, 9569, 31250⟩, fMinus := ⟨false, 3271, 5000⟩, qBudget := ⟨475107, 1000000⟩ },
    { a := ⟨false, 730279, 1000000⟩, fPlus := ⟨false, 9569, 31250⟩, fMinus := ⟨false, 3271, 5000⟩, qBudget := ⟨25521, 50000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 146397, 1000000⟩, ⟨false, 253257, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p38 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_b0_p38_eq :
    sqN_b0_p38 = sqrtCheckedF (DInterval.ofNat spec_b0_p38.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p38 : ProbSlabCache :=
  { n := 13, pL := ⟨38, 100⟩, pU := ⟨39, 100⟩,
    massTbl := [(⟨false, 1866756168051275⟩, ⟨false, 2306172044579446⟩), (⟨false, 15515497986917981⟩, ⟨false, 18374983710036239⟩), (⟨false, 59518467687521388⟩, ⟨false, 67572520740133266⟩), (⟨false, 139526899660910762⟩, ⟨false, 151856525104170458⟩), (⟨false, 223014306835061885⟩, ⟨false, 232683385240261670⟩), (⟨false, 256649251472481582⟩, ⟨false, 256852989232069230⟩), (⟨false, 209778236183311224⟩, ⟨false, 218782968468345996⟩), (⟨false, 128573757660737532⟩, ⟨false, 139877635578123300⟩), (⟨false, 59102453118241962⟩, ⟨false, 67072472797707234⟩), (⟨false, 20124491205136175⟩, ⟨false, 23823555911754170⟩), (⟨false, 4933746230936666⟩, ⟨false, 6092581511858556⟩), (⟨false, 824702449159446⟩, ⟨false, 1062342826955982⟩), (⟨false, 84243798570048⟩, ⟨false, 113200465167439⟩), (⟨false, 3971791992136⟩, ⟨false, 5567235991842⟩)],
    cumHiTbl := [⟨false, 2306172044579446⟩, ⟨false, 20681155754615685⟩, ⟨false, 88253676494748951⟩, ⟨false, 240110201598919409⟩, ⟨false, 472793586839181079⟩, ⟨false, 729495902168759626⟩, ⟨false, 939274138352072566⟩, ⟨false, 1067847896012813530⟩, ⟨false, 1126950349131056779⟩, ⟨false, 1147074840336193669⟩, ⟨false, 1152008586567130621⟩, ⟨false, 1152833289016290223⟩, ⟨false, 1152917532814860297⟩, ⟨false, 1152921504606852434⟩],
    cdfMidTbl := [⟨⟨false, 2075755727506519⟩, ⟨false, 2075755727506520⟩⟩, ⟨⟨false, 18968694615588022⟩, ⟨false, 18968694615588049⟩⟩, ⟨⟨false, 82420221170820994⟩, ⟨false, 82420221170821099⟩⟩, ⟨⟨false, 228066408141775664⟩, ⟨false, 228066408141776055⟩⟩, ⟨⟨false, 456008611328026074⟩, ⟨false, 456008611328027180⟩⟩, ⟨⟨false, 712860557357410065⟩, ⟨false, 712860557357412458⟩⟩, ⟨⟨false, 927251883582478629⟩, ⟨false, 927251883582482738⟩⟩, ⟨⟨false, 1061464339837194897⟩, ⟨false, 1061464339837202438⟩⟩, ⟨⟨false, 1124478724786055814⟩, ⟨false, 1124478724786064642⟩⟩, ⟨⟨false, 1146394296787240104⟩, ⟨false, 1146394296787250362⟩⟩, ⟨⟨false, 1151882098556642342⟩, ⟨false, 1151882098556652886⟩⟩, ⟨⟨false, 1152819040322150012⟩, ⟨false, 1152819040322160634⟩⟩, ⟨⟨false, 1152916797118822222⟩, ⟨false, 1152916797118832857⟩⟩, ⟨⟨false, 1152921504606842084⟩, ⟨false, 1152921504606852721⟩⟩] }

private theorem rc0_b0_p38_eq :
    rc0_b0_p38 = buildProbSlabCache spec_b0_p38.n
      spec_b0_p38.rootBoxShift.pL spec_b0_p38.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p38_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_1 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 0
      spec_b0_p38.rootBoxShift t_b0_p38_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_2 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 1
      spec_b0_p38.rootBoxShift t_b0_p38_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_3 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 2
      spec_b0_p38.rootBoxShift t_b0_p38_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_4 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 3
      spec_b0_p38.rootBoxShift t_b0_p38_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_5 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_6 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 3 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p38_6 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨84453, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_7 : SlimCountTreeJ :=
  (.split 3 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 4 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 4 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)) .leafJointInward)) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward)))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_b0_p38_7 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨168906, 2000000⟩, lamU := ⟨253359, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_8 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p38_8 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨253359, 2000000⟩, lamU := ⟨337812, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_9 : SlimCountTreeJ := .split 1 t_b0_p38_7 t_b0_p38_8

private theorem ok_b0_p38_9 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 1000000⟩, lamU := ⟨168906, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_9 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨168906, 2000000⟩, lamU := ⟨253359, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨253359, 2000000⟩, lamU := ⟨337812, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_7 ok_b0_p38_8

private def t_b0_p38_10 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) .leafJointInward)

private theorem ok_b0_p38_10 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 1000000⟩, lamU := ⟨168906, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_11 : SlimCountTreeJ := .split 3 t_b0_p38_9 t_b0_p38_10

private theorem ok_b0_p38_11 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 1000000⟩, lamU := ⟨168906, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 1000000⟩, lamU := ⟨168906, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 1000000⟩, lamU := ⟨168906, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_9 ok_b0_p38_10

private def t_b0_p38_12 : SlimCountTreeJ := .split 1 t_b0_p38_6 t_b0_p38_11

private theorem ok_b0_p38_12 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨84453, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 1000000⟩, lamU := ⟨168906, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_6 ok_b0_p38_11

private def t_b0_p38_13 : SlimCountTreeJ := .split 3 t_b0_p38_5 t_b0_p38_12

private theorem ok_b0_p38_13 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_5 ok_b0_p38_12

private def t_b0_p38_14 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p38_14 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 500000⟩, lamU := ⟨168906, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_15 : SlimCountTreeJ := .split 1 t_b0_p38_13 t_b0_p38_14

private theorem ok_b0_p38_15 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      spec_b0_p38.rootBoxShift t_b0_p38_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 500000⟩, lamU := ⟨168906, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_13 ok_b0_p38_14

private def t_b0_p38_16 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p38_16 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨84453, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_17 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))

private theorem ok_b0_p38_17 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨84453, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_17 = true := by
  prawitz_kernel_rfl

private def pc_b0_p38_18 : ProbSlabCache :=
  { n := 13, pL := ⟨76, 200⟩, pU := ⟨77, 200⟩,
    massTbl := [(⟨false, 2075755727506519⟩, ⟨false, 2306172044579446⟩), (⟨false, 16892938888081503⟩, ⟨false, 18374983710036239⟩), (⟨false, 63451526555232972⟩, ⟨false, 67572520740133266⟩), (⟨false, 145646186970954670⟩, ⟨false, 151856525104170458⟩), (⟨false, 227942203186250410⟩, ⟨false, 232683385240261670⟩), (⟨false, 256702315329577260⟩, ⟨false, 256852989232069230⟩), (⟨false, 209778236183311224⟩, ⟨false, 214391326225070280⟩), (⟨false, 128573757660737532⟩, ⟨false, 134212456254719700⟩), (⟨false, 59102453118241962⟩, ⟨false, 63014384948862204⟩), (⟨false, 20124491205136175⟩, ⟨false, 21915572001185720⟩), (⟨false, 4933746230936666⟩, ⟨false, 5487801769402524⟩), (⟨false, 824702449159446⟩, ⟨false, 936941765507748⟩), (⟨false, 84243798570048⟩, ⟨false, 97756796672223⟩), (⟨false, 3971791992136⟩, ⟨false, 4707488019864⟩)],
    cumHiTbl := [⟨false, 2306172044579446⟩, ⟨false, 20681155754615685⟩, ⟨false, 88253676494748951⟩, ⟨false, 240110201598919409⟩, ⟨false, 472793586839181079⟩, ⟨false, 729495902168759626⟩, ⟨false, 939274138352072566⟩, ⟨false, 1067847896012813530⟩, ⟨false, 1126950349131056779⟩, ⟨false, 1147074840336193669⟩, ⟨false, 1152008586567130621⟩, ⟨false, 1152833289016290223⟩, ⟨false, 1152917532814860297⟩, ⟨false, 1152921504606852434⟩],
    cdfMidTbl := [⟨⟨false, 2188165895823940⟩, ⟨false, 2188165895823942⟩⟩, ⟨⟨false, 19808659688511453⟩, ⟨false, 19808659688511468⟩⟩, ⟨⟨false, 85296972650807547⟩, ⟨false, 85296972650807640⟩⟩, ⟨⟨false, 234037634885010443⟩, ⟨false, 234037634885010822⟩⟩, ⟨⟨false, 464374895227449693⟩, ⟨false, 464374895227450787⟩⟩, ⟨⟨false, 721196277811691883⟩, ⟨false, 721196277811694264⟩⟩, ⟨⟨false, 933307865047259331⟩, ⟨false, 933307865047263428⟩⟩, ⟨⟨false, 1064696823942165615⟩, ⟨false, 1064696823942171428⟩⟩, ⟨⟨false, 1125736836222289206⟩, ⟨false, 1125736836222296306⟩⟩, ⟨⟨false, 1146742508464436656⟩, ⟨false, 1146742508464444471⟩⟩, ⟨⟨false, 1151947152760871382⟩, ⟨false, 1151947152760879769⟩⟩, ⟨⟨false, 1152826406250773286⟩, ⟨false, 1152826406250781829⟩⟩, ⟨⟨false, 1152917179384346161⟩, ⟨false, 1152917179384354717⟩⟩, ⟨⟨false, 1152921504606842781⟩, ⟨false, 1152921504606851339⟩⟩] }

private theorem pc_b0_p38_18_eq :
    pc_b0_p38_18 = buildProbSlabCache spec_b0_p38.n ⟨76, 200⟩ ⟨77, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p38_19 : ProbSlabCache :=
  { n := 13, pL := ⟨77, 200⟩, pU := ⟨78, 200⟩,
    massTbl := [(⟨false, 1866756168051275⟩, ⟨false, 2075755727506520⟩), (⟨false, 15515497986917981⟩, ⟨false, 16892938888081529⟩), (⟨false, 59518467687521388⟩, ⟨false, 63451526555233050⟩), (⟨false, 139526899660910762⟩, ⟨false, 145646186970954956⟩), (⟨false, 223014306835061885⟩, ⟨false, 227942203186251125⟩), (⟨false, 256649251472481582⟩, ⟨false, 256851946029385278⟩), (⟨false, 214391326225068564⟩, ⟨false, 218782968468345996⟩), (⟨false, 134212456254716268⟩, ⟨false, 139877635578123300⟩), (⟨false, 63014384948860917⟩, ⟨false, 67072472797707234⟩), (⟨false, 21915572001184290⟩, ⟨false, 23823555911754170⟩), (⟨false, 5487801769402238⟩, ⟨false, 6092581511858556⟩), (⟨false, 936941765507670⟩, ⟨false, 1062342826955982⟩), (⟨false, 97756796672210⟩, ⟨false, 113200465167439⟩), (⟨false, 4707488019862⟩, ⟨false, 5567235991842⟩)],
    cumHiTbl := [⟨false, 2075755727506520⟩, ⟨false, 18968694615588049⟩, ⟨false, 82420221170821099⟩, ⟨false, 228066408141776055⟩, ⟨false, 456008611328027180⟩, ⟨false, 712860557357412458⟩, ⟨false, 927251883582482738⟩, ⟨false, 1061464339837202438⟩, ⟨false, 1124478724786064642⟩, ⟨false, 1146394296787250362⟩, ⟨false, 1151882098556652886⟩, ⟨false, 1152819040322160634⟩, ⟨false, 1152916797118832857⟩, ⟨false, 1152921504606852721⟩],
    cdfMidTbl := [⟨⟨false, 1968697316505865⟩, ⟨false, 1968697316505867⟩⟩, ⟨⟨false, 18160228307360227⟩, ⟨false, 18160228307360255⟩⟩, ⟨⟨false, 79621958191011493⟩, ⟨false, 79621958191011599⟩⟩, ⟨⟨false, 222196447240841759⟩, ⟨false, 222196447240842151⟩⟩, ⟨⟨false, 447696914615573594⟩, ⟨false, 447696914615574701⟩⟩, ⟨⟨false, 704491324401492599⟩, ⟨false, 704491324401494993⟩⟩, ⟨⟨false, 921107017010022671⟩, ⟨false, 921107017010026781⟩⟩, ⟨⟨false, 1058149598048071643⟩, ⟨false, 1058149598048077469⟩⟩, ⟨⟨false, 1123174904356940978⟩, ⟨false, 1123174904356949378⟩⟩, ⟨⟨false, 1146029603853255378⟩, ⟨false, 1146029603853264493⟩⟩, ⟨⟨false, 1151813242093139168⟩, ⟨false, 1151813242093148569⟩⟩, ⟨⟨false, 1152811161121542062⟩, ⟨false, 1152811161121551619⟩⟩, ⟨⟨false, 1152916383876237601⟩, ⟨false, 1152916383876247171⟩⟩, ⟨⟨false, 1152921504606842878⟩, ⟨false, 1152921504606852450⟩⟩] }

private theorem pc_b0_p38_19_eq :
    pc_b0_p38_19 = buildProbSlabCache spec_b0_p38.n ⟨77, 200⟩ ⟨78, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p38_20 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16020134], [0, 0, 0, 14934303], [0, 0, 0, 13848471], [0, 0, 0, 12762640], [0, 0, 0, 11676808]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 10965659], [0, 0, 0, 10228511], [0, 0, 0, 9491364], [0, 0, 0, 8754216], [0, 0, 0, 8017068]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 111102916913604511⟩), (false, ⟨false, 107134955595261492⟩), (false, ⟨false, 105150974936089983⟩), (false, ⟨false, 104158984606504228⟩), (false, ⟨false, 103910987024107789⟩), (true, ⟨false, 111102916913604511⟩), (true, ⟨false, 107134955595261492⟩), (true, ⟨false, 105150974936089983⟩), (true, ⟨false, 104158984606504228⟩), (true, ⟨false, 103910987024107789⟩)], [(false, ⟨false, 103885618130791356⟩), (true, ⟨false, 103885618130791356⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 14730372], [0, 0, 0, 13251944], [0, 0, 0, 11773517], [0, 0, 0, 10295089], [0, 0, 0, 8816661]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p38_20 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_18 spec_b0_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨84453, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_21 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p38_21 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_19 spec_b0_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨84453, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_22 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16037506], [0, 0, 0, 14974552], [0, 0, 0, 13911598], [0, 0, 0, 12848644], [0, 0, 0, 11785690]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20540404], [0, 0, 0, 18411078], [0, 0, 0, 16281752], [0, 0, 0, 14152427], [0, 0, 0, 12023101]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_b0_p38_22 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_19 spec_b0_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨84453, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_23 : SlimCountTreeJ := .split 3 t_b0_p38_21 t_b0_p38_22

private theorem ok_b0_p38_23 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_19 spec_b0_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨84453, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨84453, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨84453, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_21 ok_b0_p38_22

private def t_b0_p38_24 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 29244908], [0, 0, 0, 27115582], [0, 0, 0, 24986256], [0, 0, 0, 22856930], [0, 0, 0, 20727605]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 29432003], [0, 0, 0, 27302678], [0, 0, 0, 25173352], [0, 0, 0, 23044026], [0, 0, 0, 20914700]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p38_24 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_19 spec_b0_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨84453, 4000000⟩, lamU := ⟨168906, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_25 : SlimCountTreeJ := .split 1 t_b0_p38_23 t_b0_p38_24

private theorem ok_b0_p38_25 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_19 spec_b0_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨84453, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨84453, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨84453, 4000000⟩, lamU := ⟨168906, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_23 ok_b0_p38_24

private def t_b0_p38_26 : SlimCountTreeJ := .split 0 t_b0_p38_20 t_b0_p38_25

private theorem ok_b0_p38_26 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨84453, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_26 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨84453, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨84453, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p38_18_eq pc_b0_p38_19_eq ok_b0_p38_20 ok_b0_p38_25

private def t_b0_p38_27 : SlimCountTreeJ := .split 3 t_b0_p38_17 t_b0_p38_26

private theorem ok_b0_p38_27 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨84453, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨84453, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨84453, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_17 ok_b0_p38_26

private def t_b0_p38_28 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩)))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) .leafJointInward)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 32525449], [0, 0, 0, 29607350], [0, 0, 0, 26689251], [0, 0, 0, 23771151], [0, 0, 0, 20853052]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) .leafJointInward)))

private theorem ok_b0_p38_28 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 2000000⟩, lamU := ⟨168906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_29 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21253514], [0, 0, 0, 19088948], [0, 0, 0, 16924382], [0, 0, 0, 14759816], [0, 0, 0, 12595250]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward))

private theorem ok_b0_p38_29 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_18 spec_b0_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨84453, 2000000⟩, lamU := ⟨168906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_30 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 29761412], [0, 0, 0, 27617092], [0, 0, 0, 25472772], [0, 0, 0, 23328452], [0, 0, 0, 21184132]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20272393], [0, 0, 0, 18818035], [0, 0, 0, 17363677], [0, 0, 0, 15909319], [0, 0, 0, 14454961]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 14501590], [0, 0, 0, 13042540], [0, 0, 0, 11583490], [0, 0, 0, 10124441], [0, 0, 0, 8665391]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward))

private theorem ok_b0_p38_30 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_19 spec_b0_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨84453, 2000000⟩, lamU := ⟨168906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_31 : SlimCountTreeJ := .split 0 t_b0_p38_29 t_b0_p38_30

private theorem ok_b0_p38_31 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 2000000⟩, lamU := ⟨168906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_31 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨84453, 2000000⟩, lamU := ⟨168906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨84453, 2000000⟩, lamU := ⟨168906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p38_18_eq pc_b0_p38_19_eq ok_b0_p38_29 ok_b0_p38_30

private def t_b0_p38_32 : SlimCountTreeJ := .split 3 t_b0_p38_28 t_b0_p38_31

private theorem ok_b0_p38_32 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 2000000⟩, lamU := ⟨168906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 2000000⟩, lamU := ⟨168906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 2000000⟩, lamU := ⟨168906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_28 ok_b0_p38_31

private def t_b0_p38_33 : SlimCountTreeJ := .split 1 t_b0_p38_27 t_b0_p38_32

private theorem ok_b0_p38_33 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨84453, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_33 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨84453, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 2000000⟩, lamU := ⟨168906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_27 ok_b0_p38_32

private def t_b0_p38_34 : SlimCountTreeJ := .split 3 t_b0_p38_16 t_b0_p38_33

private theorem ok_b0_p38_34 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨84453, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨84453, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨84453, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_16 ok_b0_p38_33

private def t_b0_p38_35 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩))) (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_b0_p38_35 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 1000000⟩, lamU := ⟨168906, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_36 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 23204995], [0, 0, 0, 21144622], [0, 0, 0, 19084249], [0, 0, 0, 17023876], [0, 0, 0, 14963504]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_b0_p38_36 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 1000000⟩, lamU := ⟨168906, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_36 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_37 : SlimCountTreeJ := .split 3 t_b0_p38_35 t_b0_p38_36

private theorem ok_b0_p38_37 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 1000000⟩, lamU := ⟨168906, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 1000000⟩, lamU := ⟨168906, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 1000000⟩, lamU := ⟨168906, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_35 ok_b0_p38_36

private def t_b0_p38_38 : SlimCountTreeJ := .split 1 t_b0_p38_34 t_b0_p38_37

private theorem ok_b0_p38_38 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨84453, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 1000000⟩, lamU := ⟨168906, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_34 ok_b0_p38_37

private def t_b0_p38_39 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3356390], [0, 0, 0, 3442077], [0, 0, 0, 4563257], [0, 0, 0, 5684436], [0, 0, 0, 6805616]⟩) (.active ⟨[0, 0, 0, 34845], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p38_39 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨84453, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_39 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_40 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 3 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4922187], [0, 0, 0, 4825476], [0, 0, 0, 6339675], [0, 0, 0, 7853874], [0, 0, 0, 9368073]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], (.normalized 18 (.active ⟨[0, 0, 0, 2548788], [0, 0, 0, 2960759], [0, 0, 0, 3372729], [0, 0, 0, 3784700], [0, 0, 0, 4196671]⟩) (.active ⟨[0, 0, 0, 775946], [0, 0, 0, 363975], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.split 3 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward))

private theorem ok_b0_p38_40 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 1000000⟩, lamU := ⟨168906, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_40 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_41 : SlimCountTreeJ := .split 1 t_b0_p38_39 t_b0_p38_40

private theorem ok_b0_p38_41 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨84453, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 1000000⟩, lamU := ⟨168906, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_39 ok_b0_p38_40

private def t_b0_p38_42 : SlimCountTreeJ := .split 3 t_b0_p38_38 t_b0_p38_41

private theorem ok_b0_p38_42 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_42 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_38 ok_b0_p38_41

private def t_b0_p38_43 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p38_43 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 500000⟩, lamU := ⟨168906, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_44 : SlimCountTreeJ := .split 1 t_b0_p38_42 t_b0_p38_43

private theorem ok_b0_p38_44 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      spec_b0_p38.rootBoxShift t_b0_p38_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 500000⟩, lamU := ⟨168906, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_42 ok_b0_p38_43

private def t_b0_p38_45 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))) (.split 3 (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [], 0, true⟩)) .leafJointInward)))

private theorem ok_b0_p38_45 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_46 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_46 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_46 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_47 : SlimCountTreeJ := .split 3 t_b0_p38_45 t_b0_p38_46

private theorem ok_b0_p38_47 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_45 ok_b0_p38_46

private def t_b0_p38_48 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p38_48 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 500000⟩, lamU := ⟨168906, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ } t_b0_p38_48 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_49 : SlimCountTreeJ := .split 1 t_b0_p38_47 t_b0_p38_48

private theorem ok_b0_p38_49 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 6
      spec_b0_p38.rootBoxShift t_b0_p38_49 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨84453, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨84453, 500000⟩, lamU := ⟨168906, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29369, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_47 ok_b0_p38_48

private def t_b0_p38_50 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_50 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 7
      spec_b0_p38.rootBoxShift t_b0_p38_50 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_51 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_51 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 8
      spec_b0_p38.rootBoxShift t_b0_p38_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_52 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_52 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 9
      spec_b0_p38.rootBoxShift t_b0_p38_52 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_53 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_53 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 10
      spec_b0_p38.rootBoxShift t_b0_p38_53 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_54 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_54 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 11
      spec_b0_p38.rootBoxShift t_b0_p38_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_55 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_55 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 12
      spec_b0_p38.rootBoxShift t_b0_p38_55 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_56 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_56 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 13
      spec_b0_p38.rootBoxShift t_b0_p38_56 = true := by
  prawitz_kernel_rfl

private def roots_b0_p38 : List SlimCountTreeJ :=
  [t_b0_p38_1, t_b0_p38_2, t_b0_p38_3, t_b0_p38_4, t_b0_p38_15, t_b0_p38_44, t_b0_p38_49, t_b0_p38_50, t_b0_p38_51, t_b0_p38_52, t_b0_p38_53, t_b0_p38_54, t_b0_p38_55, t_b0_p38_56]

private theorem roots_b0_p38_ok :
    checkJointCountForestFast spec_b0_p38 roots_b0_p38 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p38_eq rc0_b0_p38_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p38_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p38_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p38_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p38_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p38_15
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p38_44
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p38_49
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p38_50
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p38_51
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p38_52
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p38_53
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p38_54
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p38_55
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p38_56
    (by decide)))))))))))))))

theorem b0_p38_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p38 P H) :
    Real.sqrt (spec_b0_p38.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p38.n H - gaussianCDF (H / Real.sqrt (spec_b0_p38.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p38_ok

end BerryEsseen.Data.Finite12To14.N13

end
