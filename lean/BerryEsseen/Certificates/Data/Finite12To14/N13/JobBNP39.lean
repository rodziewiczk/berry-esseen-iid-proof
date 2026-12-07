module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p39 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨39, 100⟩, pU := ⟨40, 100⟩,
    lamMax := ⟨14501, 31250⟩, d0 := ⟨13553, 100000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨23, 10⟩,
    outer0 := ⟨477753, 1000000⟩, outer1 := ⟨574019, 1000000⟩,
    hMinus := ⟨1944769, 1000000⟩, hPlus := ⟨1416561, 1000000⟩,
    dCap := ⟨638309, 500000⟩,
    bCharge := ⟨7911, 1000000⟩, gCharge := ⟨9361109, 1000000⟩, hCharge := ⟨683523, 250000⟩,
    gapA := ⟨250471, 500000⟩, gapB := ⟨910153, 1000000⟩,
    quads := [
    { a := ⟨false, 458077, 500000⟩, fPlus := ⟨false, 208653, 1000000⟩, fMinus := ⟨false, 349877, 500000⟩, qBudget := ⟨600001, 1000000⟩ },
    { a := ⟨false, 483573, 500000⟩, fPlus := ⟨false, 208653, 1000000⟩, fMinus := ⟨false, 349877, 500000⟩, qBudget := ⟨78553, 125000⟩ },
    { a := ⟨false, 229053, 250000⟩, fPlus := ⟨false, 104321, 500000⟩, fMinus := ⟨false, 174949, 250000⟩, qBudget := ⟨120009, 200000⟩ },
    { a := ⟨false, 967209, 1000000⟩, fPlus := ⟨false, 104321, 500000⟩, fMinus := ⟨false, 174949, 250000⟩, qBudget := ⟨62847, 100000⟩ },
    { a := ⟨false, 211531, 250000⟩, fPlus := ⟨false, 51789, 250000⟩, fMinus := ⟨false, 352751, 500000⟩, qBudget := ⟨606051, 1000000⟩ },
    { a := ⟨false, 223563, 250000⟩, fPlus := ⟨false, 51789, 250000⟩, fMinus := ⟨false, 352751, 500000⟩, qBudget := ⟨634749, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 12971, 125000⟩, ⟨false, 283103, 1000000⟩)),
    useAlloc := false }

private def sqN_bn_p39 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_bn_p39_eq :
    sqN_bn_p39 = sqrtCheckedF (DInterval.ofNat spec_bn_p39.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p39 : ProbSlabCache :=
  { n := 13, pL := ⟨39, 100⟩, pU := ⟨40, 100⟩,
    massTbl := [(⟨false, 1505795499613635⟩, ⟨false, 1866756168051278⟩), (⟨false, 13050227663318170⟩, ⟨false, 15515497986917994⟩), (⟨false, 52200910653272706⟩, ⟨false, 59518467687521544⟩), (⟨false, 127602226041333186⟩, ⟨false, 139526899660911048⟩), (⟨false, 212670376735555310⟩, ⟨false, 223014306835063315⟩), (⟨false, 255204452082665943⟩, ⟨false, 256649251472482869⟩), (⟨false, 218782968468344280⟩, ⟨false, 226848401851259760⟩), (⟨false, 139877635578121584⟩, ⟨false, 151232267900840412⟩), (⟨false, 67072472797705947⟩, ⟨false, 75616133950421064⟩), (⟨false, 23823555911753455⟩, ⟨false, 28005975537193225⟩), (⟨false, 6092581511857984⟩, ⟨false, 7468260143251622⟩), (⟨false, 1062342826955904⟩, ⟨false, 1357865480591178⟩), (⟨false, 113200465167426⟩, ⟨false, 150873942287926⟩), (⟨false, 5567235991840⟩, ⟨false, 7737125245535⟩)],
    cumHiTbl := [⟨false, 1866756168051278⟩, ⟨false, 17382254154969272⟩, ⟨false, 76900721842490816⟩, ⟨false, 216427621503401864⟩, ⟨false, 439441928338465179⟩, ⟨false, 696091179810948048⟩, ⟨false, 914874148279294044⟩, ⟨false, 1054751783857417344⟩, ⟨false, 1121824256655124578⟩, ⟨false, 1145647812566878748⟩, ⟨false, 1151740394078737304⟩, ⟨false, 1152802736905693286⟩, ⟨false, 1152915937370860725⟩, ⟨false, 1152921504606852567⟩],
    cdfMidTbl := [⟨⟨false, 1677334231695126⟩, ⟨false, 1677334231695127⟩⟩, ⟨⟨false, 15913881801537217⟩, ⟨false, 15913881801537244⟩⟩, ⟨⟨false, 71683497901579789⟩, ⟨false, 71683497901579894⟩⟩, ⟨⟨false, 205192578868348439⟩, ⟨false, 205192578868348830⟩⟩, ⟨⟨false, 423110293669479069⟩, ⟨false, 423110293669480175⟩⟩, ⟨⟨false, 679208632882047207⟩, ⟨false, 679208632882049600⟩⟩, ⟨⟨false, 902148233959654335⟩, ⟨false, 902148233959658444⟩⟩, ⟨⟨false, 1047703841274786063⟩, ⟨false, 1047703841274791888⟩⟩, ⟨⟨false, 1118977971303063525⟩, ⟨false, 1118977971303070637⟩⟩, ⟨⟨false, 1144830387612676990⟩, ⟨false, 1144830387612684817⟩⟩, ⟨⟨false, 1151581927739815654⟩, ⟨false, 1151581927739823767⟩⟩, ⟨⟨false, 1152784117830072472⟩, ⟨false, 1152784117830080741⟩⟩, ⟨⟨false, 1152914934658075619⟩, ⟨false, 1152914934658083901⟩⟩, ⟨⟨false, 1152921504606843736⟩, ⟨false, 1152921504606852020⟩⟩] }

private theorem rc0_bn_p39_eq :
    rc0_bn_p39 = buildProbSlabCache spec_bn_p39.n
      spec_bn_p39.rootBoxShift.pL spec_bn_p39.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p39_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_1 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 0
      spec_bn_p39.rootBoxShift t_bn_p39_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_2 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 1
      spec_bn_p39.rootBoxShift t_bn_p39_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_3 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 2
      spec_bn_p39.rootBoxShift t_bn_p39_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_4 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 3
      spec_bn_p39.rootBoxShift t_bn_p39_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_5 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_6 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_bn_p39_6 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_7 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p39_7 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_8 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) .leafJointInward))))

private theorem ok_bn_p39_8 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_9 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_9 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_10 : SlimCountTreeJ := .split 2 t_bn_p39_8 t_bn_p39_9

private theorem ok_bn_p39_10 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_8 ok_bn_p39_9

private def t_bn_p39_11 : SlimCountTreeJ := .split 1 t_bn_p39_7 t_bn_p39_10

private theorem ok_bn_p39_11 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_7 ok_bn_p39_10

private def t_bn_p39_12 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p39_12 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_12 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_13 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p39_13 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_14 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, false⟩))))) (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 4, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, false⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 7, true⟩))))

private theorem ok_bn_p39_14 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_14 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_15 : SlimCountTreeJ := .split 1 t_bn_p39_13 t_bn_p39_14

private theorem ok_bn_p39_15 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_13 ok_bn_p39_14

private def t_bn_p39_16 : SlimCountTreeJ := .split 3 t_bn_p39_12 t_bn_p39_15

private theorem ok_bn_p39_16 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_12 ok_bn_p39_15

private def t_bn_p39_17 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p39_17 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_17 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_18 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 43057236683025031⟩), (false, ⟨false, 35049761812264592⟩), (false, ⟨false, 31046024376884372⟩), (false, ⟨false, 29044155659194262⟩), (false, ⟨false, 28543688479771734⟩), (false, ⟨false, 28293454890060470⟩), (false, ⟨false, 28262175691346562⟩), (false, ⟨false, 28246536091989608⟩), (false, ⟨false, 28238716292311131⟩), (true, ⟨false, 33597619072867586⟩), (true, ⟨false, 25590144202107147⟩), (true, ⟨false, 21586406766726927⟩), (true, ⟨false, 19584538049036817⟩), (true, ⟨false, 18583603690191762⟩), (true, ⟨false, 18521045292763946⟩), (true, ⟨false, 18489766094050038⟩), (true, ⟨false, 18474126494693084⟩), (true, ⟨false, 18466306695014607⟩)], [(false, ⟨false, 27640501616907642⟩), (false, ⟨false, 27341394279205897⟩), (false, ⟨false, 27191840610355025⟩), (false, ⟨false, 27117063775929589⟩), (false, ⟨false, 27079675358716871⟩), (false, ⟨false, 27060981150110512⟩), (false, ⟨false, 27051634045807332⟩), (false, ⟨false, 27046960493655742⟩), (false, ⟨false, 27044623717579947⟩), (false, ⟨false, 27043455329542050⟩), (false, ⟨false, 27042871135523101⟩), (false, ⟨false, 27042579038513627⟩), (true, ⟨false, 18024488013180657⟩), (true, ⟨false, 17803578672263682⟩), (true, ⟨false, 17693124001805195⟩), (true, ⟨false, 17637896666575951⟩), (true, ⟨false, 17610282998961329⟩), (true, ⟨false, 17596476165154018⟩), (true, ⟨false, 17589572748250363⟩), (true, ⟨false, 17586121039798535⟩), (true, ⟨false, 17584395185572621⟩), (true, ⟨false, 17583532258459664⟩), (true, ⟨false, 17583100794903186⟩), (true, ⟨false, 17582885063124947⟩), (false, ⟨false, 27042432990008890⟩), (false, ⟨false, 27042359965756521⟩), (false, ⟨false, 27042323453630337⟩), (false, ⟨false, 27042305197567245⟩), (false, ⟨false, 27042296069535699⟩), (false, ⟨false, 27042291505519926⟩), (false, ⟨false, 27042289223512039⟩), (false, ⟨false, 27042288082508096⟩), (false, ⟨false, 27042287512006124⟩), (false, ⟨false, 27042287226755138⟩), (false, ⟨false, 27042287084129645⟩), (false, ⟨false, 27042287012816899⟩), (true, ⟨false, 17582777197235827⟩), (true, ⟨false, 17582723264291267⟩), (true, ⟨false, 17582696297818987⟩), (true, ⟨false, 17582682814582847⟩), (true, ⟨false, 17582676072964777⟩), (true, ⟨false, 17582672702155742⟩), (true, ⟨false, 17582671016751225⟩), (true, ⟨false, 17582670174048966⟩), (true, ⟨false, 17582669752697837⟩), (true, ⟨false, 17582669542022272⟩), (true, ⟨false, 17582669436684490⟩), (true, ⟨false, 17582669384015599⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p39_18 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_18 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_19 : SlimCountTreeJ := .split 3 t_bn_p39_17 t_bn_p39_18

private theorem ok_bn_p39_19 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_17 ok_bn_p39_18

private def t_bn_p39_20 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_20 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_21 : SlimCountTreeJ := .split 2 t_bn_p39_19 t_bn_p39_20

private theorem ok_bn_p39_21 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_19 ok_bn_p39_20

private def t_bn_p39_22 : SlimCountTreeJ := .split 1 t_bn_p39_16 t_bn_p39_21

private theorem ok_bn_p39_22 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_16 ok_bn_p39_21

private def t_bn_p39_23 : SlimCountTreeJ := .split 3 t_bn_p39_11 t_bn_p39_22

private theorem ok_bn_p39_23 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_11 ok_bn_p39_22

private def t_bn_p39_24 : SlimCountTreeJ := .split 1 t_bn_p39_6 t_bn_p39_23

private theorem ok_bn_p39_24 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_6 ok_bn_p39_23

private def t_bn_p39_25 : SlimCountTreeJ := .split 3 t_bn_p39_5 t_bn_p39_24

private theorem ok_bn_p39_25 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_5 ok_bn_p39_24

private def t_bn_p39_26 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_26 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 62500⟩, lamU := ⟨29002, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_26 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_27 : SlimCountTreeJ := .split 1 t_bn_p39_25 t_bn_p39_26

private theorem ok_bn_p39_27 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 4
      spec_bn_p39.rootBoxShift t_bn_p39_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 62500⟩, lamU := ⟨29002, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_25 ok_bn_p39_26

private def t_bn_p39_28 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p39_28 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨14501, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_29 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p39_29 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_29 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_30 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p39_30 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_30 = true := by
  prawitz_kernel_rfl

private def pc_bn_p39_31 : ProbSlabCache :=
  { n := 13, pL := ⟨78, 200⟩, pU := ⟨79, 200⟩,
    massTbl := [(⟨false, 1677334231695126⟩, ⟨false, 1866756168051278⟩), (⟨false, 14236547569842091⟩, ⟨false, 15515497986917994⟩), (⟨false, 55769616100042572⟩, ⟨false, 59518467687521544⟩), (⟨false, 133509080966768650⟩, ⟨false, 139526899660911048⟩), (⟨false, 217917714801130630⟩, ⟨false, 223014306835063315⟩), (⟨false, 256098339212568138⟩, ⟨false, 256649251472482869⟩), (⟨false, 218782968468344280⟩, ⟨false, 222939601077608844⟩), (⟨false, 139877635578121584⟩, ⟨false, 145555607315133444⟩), (⟨false, 67072472797705947⟩, ⟨false, 71274130028278749⟩), (⟨false, 23823555911753455⟩, ⟨false, 25852416309614180⟩), (⟨false, 6092581511857984⟩, ⟨false, 6751540127138950⟩), (⟨false, 1062342826955904⟩, ⟨false, 1202190090256974⟩), (⟨false, 113200465167426⟩, ⟨false, 130816828003160⟩), (⟨false, 5567235991840⟩, ⟨false, 6569948768119⟩)],
    cumHiTbl := [⟨false, 1866756168051278⟩, ⟨false, 17382254154969272⟩, ⟨false, 76900721842490816⟩, ⟨false, 216427621503401864⟩, ⟨false, 439441928338465179⟩, ⟨false, 696091179810948048⟩, ⟨false, 914874148279294044⟩, ⟨false, 1054751783857417344⟩, ⟨false, 1121824256655124578⟩, ⟨false, 1145647812566878748⟩, ⟨false, 1151740394078737304⟩, ⟨false, 1152802736905693286⟩, ⟨false, 1152915937370860725⟩, ⟨false, 1152921504606852567⟩],
    cdfMidTbl := [⟨⟨false, 1769707165555281⟩, ⟨false, 1769707165555283⟩⟩, ⟨⟨false, 16633790807112184⟩, ⟨false, 16633790807112212⟩⟩, ⟨⟨false, 74255053318826566⟩, ⟨false, 74255053318826750⟩⟩, ⟨⟨false, 210759745167565494⟩, ⟨false, 210759745167566250⟩⟩, ⟨⟨false, 431245718626948554⟩, ⟨false, 431245718626950025⟩⟩, ⟨⟨false, 687662739613045668⟩, ⟨false, 687662739613048426⟩⟩, ⟨⟨false, 908554219968695772⟩, ⟨false, 908554219968700246⟩⟩, ⟨⟨false, 1051270114684073184⟩, ⟨false, 1051270114684081090⟩⟩, ⟨⟨false, 1120425656259117537⟩, ⟨false, 1120425656259126730⟩⟩, ⟨⟨false, 1145248290066346652⟩, ⟨false, 1145248290066356560⟩⟩, ⟨⟨false, 1151663357568790824⟩, ⟨false, 1151663357568801018⟩⟩, ⟨⟨false, 1152793734221858928⟩, ⟨false, 1152793734221869278⟩⟩, ⟨⟨false, 1152915455164610427⟩, ⟨false, 1152915455164620803⟩⟩, ⟨⟨false, 1152921504606842775⟩, ⟨false, 1152921504606853152⟩⟩] }

private theorem pc_bn_p39_31_eq :
    pc_bn_p39_31 = buildProbSlabCache spec_bn_p39.n ⟨78, 200⟩ ⟨79, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p39_32 : ProbSlabCache :=
  { n := 13, pL := ⟨79, 200⟩, pU := ⟨80, 200⟩,
    massTbl := [(⟨false, 1505795499613635⟩, ⟨false, 1677334231695127⟩), (⟨false, 13050227663318170⟩, ⟨false, 14236547569842117⟩), (⟨false, 52200910653272706⟩, ⟨false, 55769616100042650⟩), (⟨false, 127602226041333186⟩, ⟨false, 133509080966768936⟩), (⟨false, 212670376735555310⟩, ⟨false, 217917714801131345⟩), (⟨false, 255204452082665943⟩, ⟨false, 256098339212569425⟩), (⟨false, 222939601077607128⟩, ⟨false, 226848401851259760⟩), (⟨false, 145555607315131728⟩, ⟨false, 151232267900840412⟩), (⟨false, 71274130028277462⟩, ⟨false, 75616133950421064⟩), (⟨false, 25852416309613465⟩, ⟨false, 28005975537193225⟩), (⟨false, 6751540127138664⟩, ⟨false, 7468260143251622⟩), (⟨false, 1202190090256818⟩, ⟨false, 1357865480591178⟩), (⟨false, 130816828003147⟩, ⟨false, 150873942287926⟩), (⟨false, 6569948768117⟩, ⟨false, 7737125245535⟩)],
    cumHiTbl := [⟨false, 1677334231695127⟩, ⟨false, 15913881801537244⟩, ⟨false, 71683497901579894⟩, ⟨false, 205192578868348830⟩, ⟨false, 423110293669480175⟩, ⟨false, 679208632882049600⟩, ⟨false, 902148233959658444⟩, ⟨false, 1047703841274791888⟩, ⟨false, 1118977971303070637⟩, ⟨false, 1144830387612684817⟩, ⟨false, 1151581927739823767⟩, ⟨false, 1152784117830080741⟩, ⟨false, 1152914934658083901⟩, ⟨false, 1152921504606852020⟩],
    cdfMidTbl := [⟨⟨false, 1589430000425624⟩, ⟨false, 1589430000425625⟩⟩, ⟨⟨false, 15221595190798080⟩, ⟨false, 15221595190798107⟩⟩, ⟨⟨false, 69184605944388642⟩, ⟨false, 69184605944388747⟩⟩, ⟨⟨false, 199725831128385698⟩, ⟨false, 199725831128386089⟩⟩, ⟨⟨false, 415037602956762493⟩, ⟨false, 415037602956763599⟩⟩, ⟨⟨false, 670731499625979499⟩, ⟨false, 670731499625981892⟩⟩, ⟨⟨false, 895657251052842271⟩, ⟨false, 895657251052846380⟩⟩, ⟨⟨false, 1044052248882183391⟩, ⟨false, 1044052248882189216⟩⟩, ⟨⟨false, 1117480064198153077⟩, ⟨false, 1117480064198161476⟩⟩, ⟨⟨false, 1144393440489621887⟩, ⟨false, 1144393440489631001⟩⟩, ⟨⟨false, 1151495891660316481⟩, ⟨false, 1151495891660325881⟩⟩, ⟨⟨false, 1152773850622376521⟩, ⟨false, 1152773850622386077⟩⟩, ⟨⟨false, 1152914373080860305⟩, ⟨false, 1152914373080869887⟩⟩, ⟨⟨false, 1152921504606841448⟩, ⟨false, 1152921504606851031⟩⟩] }

private theorem pc_bn_p39_32_eq :
    pc_bn_p39_32 = buildProbSlabCache spec_bn_p39.n ⟨79, 200⟩ ⟨80, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p39_33 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_bn_p39_33 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_34 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_bn_p39_34 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_35 : SlimCountTreeJ := .split 0 t_bn_p39_33 t_bn_p39_34

private theorem ok_bn_p39_35 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_35 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_33 ok_bn_p39_34

private def t_bn_p39_36 : SlimCountTreeJ := .split 1 t_bn_p39_30 t_bn_p39_35

private theorem ok_bn_p39_36 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_30 ok_bn_p39_35

private def t_bn_p39_37 : SlimCountTreeJ := .split 3 t_bn_p39_29 t_bn_p39_36

private theorem ok_bn_p39_37 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_29 ok_bn_p39_36

private def t_bn_p39_38 : SlimCountTreeJ := .split 1 t_bn_p39_28 t_bn_p39_37

private theorem ok_bn_p39_38 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨14501, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_28 ok_bn_p39_37

private def t_bn_p39_39 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_39 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨14501, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_40 : SlimCountTreeJ :=
  (.leafRhoFloor ⟨23834764, 1000000000⟩ ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)

private theorem ok_bn_p39_40 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨14501, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_41 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))))

private theorem ok_bn_p39_41 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨14501, 500000⟩, lamU := ⟨29002, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_41 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_42 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))))

private theorem ok_bn_p39_42 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨14501, 500000⟩, lamU := ⟨29002, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_43 : SlimCountTreeJ := .split 0 t_bn_p39_41 t_bn_p39_42

private theorem ok_bn_p39_43 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 500000⟩, lamU := ⟨29002, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_43 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨14501, 500000⟩, lamU := ⟨29002, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨14501, 500000⟩, lamU := ⟨29002, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_41 ok_bn_p39_42

private def t_bn_p39_44 : SlimCountTreeJ := .split 1 t_bn_p39_40 t_bn_p39_43

private theorem ok_bn_p39_44 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨14501, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨14501, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 500000⟩, lamU := ⟨29002, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_40 ok_bn_p39_43

private def t_bn_p39_45 : SlimCountTreeJ := .split 3 t_bn_p39_39 t_bn_p39_44

private theorem ok_bn_p39_45 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨14501, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨14501, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨14501, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_39 ok_bn_p39_44

private def t_bn_p39_46 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p39_46 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_46 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_47 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_47 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 1000000⟩, lamU := ⟨72505, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_47 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_48 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))))))

private theorem ok_bn_p39_48 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 1000000⟩, lamU := ⟨87006, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_48 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_49 : SlimCountTreeJ := .split 1 t_bn_p39_47 t_bn_p39_48

private theorem ok_bn_p39_49 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_49 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 1000000⟩, lamU := ⟨72505, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 1000000⟩, lamU := ⟨87006, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_47 ok_bn_p39_48

private def t_bn_p39_50 : SlimCountTreeJ := .split 3 t_bn_p39_46 t_bn_p39_49

private theorem ok_bn_p39_50 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_46 ok_bn_p39_49

private def t_bn_p39_51 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p39_51 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_51 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_52 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_52 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 1000000⟩, lamU := ⟨72505, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_52 = true := by
  prawitz_kernel_rfl

private def pc_bn_p39_53 : ProbSlabCache :=
  { n := 13, pL := ⟨158, 400⟩, pU := ⟨159, 400⟩,
    massTbl := [(⟨false, 1589430000425624⟩, ⟨false, 1677334231695127⟩), (⟨false, 13632165190372456⟩, ⟨false, 14236547569842117⟩), (⟨false, 53963010753590562⟩, ⟨false, 55769616100042650⟩), (⟨false, 130541225183997056⟩, ⟨false, 133509080966768936⟩), (⟨false, 215311771828376795⟩, ⟨false, 217917714801131345⟩), (⟨false, 255693896669217006⟩, ⟨false, 256098339212569425⟩), (⟨false, 222939601077607128⟩, ⟨false, 224925751426864488⟩), (⟨false, 145555607315131728⟩, ⟨false, 148394997829342836⟩), (⟨false, 71274130028277462⟩, ⟨false, 73427815315972260⟩), (⟨false, 25852416309613465⟩, ⟨false, 26913376291469525⟩), (⟨false, 6751540127138664⟩, ⟨false, 7102451170694880⟩), (⟨false, 1202190090256818⟩, ⟨false, 1277958962060196⟩), (⟨false, 130816828003147⟩, ⟨false, 140522458483810⟩), (⟨false, 6569948768117⟩, ⟨false, 7131525981144⟩)],
    cumHiTbl := [⟨false, 1677334231695127⟩, ⟨false, 15913881801537244⟩, ⟨false, 71683497901579894⟩, ⟨false, 205192578868348830⟩, ⟨false, 423110293669480175⟩, ⟨false, 679208632882049600⟩, ⟨false, 902148233959658444⟩, ⟨false, 1047703841274791888⟩, ⟨false, 1118977971303070637⟩, ⟨false, 1144830387612684817⟩, ⟨false, 1151581927739823767⟩, ⟨false, 1152784117830080741⟩, ⟨false, 1152914934658083901⟩, ⟨false, 1152921504606852020⟩],
    cdfMidTbl := [⟨⟨false, 1632836157079321⟩, ⟨false, 1632836157079323⟩⟩, ⟨⟨false, 15564342996259199⟩, ⟨false, 15564342996259214⟩⟩, ⟨⟨false, 70425059369178695⟩, ⟨false, 70425059369178788⟩⟩, ⟨⟨false, 202446672890483345⟩, ⟨false, 202446672890483724⟩⟩, ⟨⟨false, 419065987001526045⟩, ⟨false, 419065987001527854⟩⟩, ⟨⟨false, 674972779199789394⟩, ⟨false, 674972779199792490⟩⟩, ⟨⟨false, 898913298528566502⟩, ⟨false, 898913298528571314⟩⟩, ⟨⟨false, 1045888753243312302⟩, ⟨false, 1045888753243318830⟩⟩, ⟨⟨false, 1118235366821843880⟩, ⟨false, 1118235366821851695⟩⟩, ⟨⟨false, 1144614336806194435⟩, ⟨false, 1144614336806202965⟩⟩, ⟨⟨false, 1151539499112644823⟩, ⟨false, 1151539499112653925⟩⟩, ⟨⟨false, 1152779067972692679⟩, ⟨false, 1152779067972701859⟩⟩, ⟨⟨false, 1152914659183401841⟩, ⟨false, 1152914659183411047⟩⟩, ⟨⟨false, 1152921504606844237⟩, ⟨false, 1152921504606853444⟩⟩] }

private theorem pc_bn_p39_53_eq :
    pc_bn_p39_53 = buildProbSlabCache spec_bn_p39.n ⟨158, 400⟩ ⟨159, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p39_54 : ProbSlabCache :=
  { n := 13, pL := ⟨159, 400⟩, pU := ⟨160, 400⟩,
    massTbl := [(⟨false, 1505795499613635⟩, ⟨false, 1589430000425625⟩), (⟨false, 13050227663318170⟩, ⟨false, 13632165190372482⟩), (⟨false, 52200910653272706⟩, ⟨false, 53963010753590640⟩), (⟨false, 127602226041333186⟩, ⟨false, 130541225183997342⟩), (⟨false, 212670376735555310⟩, ⟨false, 215311771828377510⟩), (⟨false, 255204452082665943⟩, ⟨false, 255693896669218293⟩), (⟨false, 224925751426862772⟩, ⟨false, 226848401851259760⟩), (⟨false, 148394997829341120⟩, ⟨false, 151232267900840412⟩), (⟨false, 73427815315969686⟩, ⟨false, 75616133950421064⟩), (⟨false, 26913376291468810⟩, ⟨false, 28005975537193225⟩), (⟨false, 7102451170694594⟩, ⟨false, 7468260143251622⟩), (⟨false, 1277958962060040⟩, ⟨false, 1357865480591178⟩), (⟨false, 140522458483784⟩, ⟨false, 150873942287926⟩), (⟨false, 7131525981143⟩, ⟨false, 7737125245535⟩)],
    cumHiTbl := [⟨false, 1589430000425625⟩, ⟨false, 15221595190798107⟩, ⟨false, 69184605944388747⟩, ⟨false, 199725831128386089⟩, ⟨false, 415037602956763599⟩, ⟨false, 670731499625981892⟩, ⟨false, 895657251052846380⟩, ⟨false, 1044052248882189216⟩, ⟨false, 1117480064198161476⟩, ⟨false, 1144393440489631001⟩, ⟨false, 1151495891660325881⟩, ⟨false, 1152773850622386077⟩, ⟨false, 1152914373080869887⟩, ⟨false, 1152921504606851031⟩],
    cdfMidTbl := [⟨⟨false, 1547091150048602⟩, ⟨false, 1547091150048603⟩⟩, ⟨⟨false, 14885525659927080⟩, ⟨false, 14885525659927107⟩⟩, ⟨⟨false, 67961957368674306⟩, ⟨false, 67961957368674411⟩⟩, ⟨⟨false, 197030009250860008⟩, ⟨false, 197030009250860399⟩⟩, ⟨⟨false, 411025375937020353⟩, ⟨false, 411025375937021459⟩⟩, ⟨⟨false, 666485125523699991⟩, ⟨false, 666485125523702384⟩⟩, ⟨⟨false, 892380233266320879⟩, ⟨false, 892380233266324988⟩⟩, ⟨⟨false, 1042194244430346087⟩, ⟨false, 1042194244430351912⟩⟩, ⟨⟨false, 1116711920461517031⟩, ⟨false, 1116711920461524143⟩⟩, ⟨⟨false, 1144167613062513691⟩, ⟨false, 1144167613062522233⟩⟩, ⟨⟨false, 1151451077461447557⟩, ⟨false, 1151451077461456385⟩⟩, ⟨⟨false, 1152768460835059239⟩, ⟨false, 1152768460835068223⟩⟩, ⟨⟨false, 1152914075975801479⟩, ⟨false, 1152914075975810489⟩⟩, ⟨⟨false, 1152921504606842064⟩, ⟨false, 1152921504606851075⟩⟩] }

private theorem pc_bn_p39_54_eq :
    pc_bn_p39_54 = buildProbSlabCache spec_bn_p39.n ⟨159, 400⟩ ⟨160, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p39_55 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))))

private theorem ok_bn_p39_55 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨72505, 1000000⟩, lamU := ⟨87006, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_55 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_56 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))))

private theorem ok_bn_p39_56 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨72505, 1000000⟩, lamU := ⟨87006, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_57 : SlimCountTreeJ := .split 0 t_bn_p39_55 t_bn_p39_56

private theorem ok_bn_p39_57 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 1000000⟩, lamU := ⟨87006, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_57 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨72505, 1000000⟩, lamU := ⟨87006, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨72505, 1000000⟩, lamU := ⟨87006, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_55 ok_bn_p39_56

private def t_bn_p39_58 : SlimCountTreeJ := .split 1 t_bn_p39_52 t_bn_p39_57

private theorem ok_bn_p39_58 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_58 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 1000000⟩, lamU := ⟨72505, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 1000000⟩, lamU := ⟨87006, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_52 ok_bn_p39_57

private def t_bn_p39_59 : SlimCountTreeJ := .split 3 t_bn_p39_51 t_bn_p39_58

private theorem ok_bn_p39_59 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_51 ok_bn_p39_58

private def t_bn_p39_60 : SlimCountTreeJ := .split 0 t_bn_p39_50 t_bn_p39_59

private theorem ok_bn_p39_60 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_60 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_50 ok_bn_p39_59

private def t_bn_p39_61 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p39_61 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_61 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_62 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_62 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_62 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_63 : SlimCountTreeJ := .split 3 t_bn_p39_61 t_bn_p39_62

private theorem ok_bn_p39_63 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_63 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_61 ok_bn_p39_62

private def t_bn_p39_64 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_bn_p39_64 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 1000000⟩, lamU := ⟨101507, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_64 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_65 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p39_65 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨101507, 1000000⟩, lamU := ⟨116008, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_65 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_66 : SlimCountTreeJ := .split 1 t_bn_p39_64 t_bn_p39_65

private theorem ok_bn_p39_66 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_66 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 1000000⟩, lamU := ⟨101507, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨101507, 1000000⟩, lamU := ⟨116008, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_64 ok_bn_p39_65

private def t_bn_p39_67 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩))) (.split 3 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p39_67 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 1000000⟩, lamU := ⟨101507, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_67 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_68 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14062790], [0, 0, 0, 13322688], [0, 0, 0, 12582585], [0, 0, 0, 11842483], [0, 0, 0, 11102381]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13979599], [0, 0, 0, 13239497], [0, 0, 0, 12499395], [0, 0, 0, 11759293], [0, 0, 0, 11019191]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13917383], [0, 0, 0, 13182894], [0, 0, 0, 12448405], [0, 0, 0, 11713916], [0, 0, 0, 10979427]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p39_68 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨101507, 1000000⟩, lamU := ⟨116008, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_68 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_69 : SlimCountTreeJ := .split 1 t_bn_p39_67 t_bn_p39_68

private theorem ok_bn_p39_69 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_69 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 1000000⟩, lamU := ⟨101507, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨101507, 1000000⟩, lamU := ⟨116008, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_67 ok_bn_p39_68

private def t_bn_p39_70 : SlimCountTreeJ := .split 3 t_bn_p39_66 t_bn_p39_69

private theorem ok_bn_p39_70 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_70 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_66 ok_bn_p39_69

private def t_bn_p39_71 : SlimCountTreeJ := .split 2 t_bn_p39_63 t_bn_p39_70

private theorem ok_bn_p39_71 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_71 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_63 ok_bn_p39_70

private def t_bn_p39_72 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p39_72 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_72 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_73 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_73 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_73 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_74 : SlimCountTreeJ := .split 3 t_bn_p39_72 t_bn_p39_73

private theorem ok_bn_p39_74 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_72 ok_bn_p39_73

private def t_bn_p39_75 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_bn_p39_75 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 1000000⟩, lamU := ⟨101507, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_75 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_76 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_76 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨101507, 1000000⟩, lamU := ⟨116008, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_76 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_77 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_77 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨101507, 1000000⟩, lamU := ⟨116008, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_77 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_78 : SlimCountTreeJ := .split 0 t_bn_p39_76 t_bn_p39_77

private theorem ok_bn_p39_78 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨101507, 1000000⟩, lamU := ⟨116008, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_78 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨101507, 1000000⟩, lamU := ⟨116008, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨101507, 1000000⟩, lamU := ⟨116008, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_76 ok_bn_p39_77

private def t_bn_p39_79 : SlimCountTreeJ := .split 1 t_bn_p39_75 t_bn_p39_78

private theorem ok_bn_p39_79 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 1000000⟩, lamU := ⟨101507, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨101507, 1000000⟩, lamU := ⟨116008, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_75 ok_bn_p39_78

private def t_bn_p39_80 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩))) (.split 3 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p39_80 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 1000000⟩, lamU := ⟨101507, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_80 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_81 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13850847], [0, 0, 0, 13122144], [0, 0, 0, 12393442], [0, 0, 0, 11664740], [0, 0, 0, 10936037]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13780071], [0, 0, 0, 13057324], [0, 0, 0, 12334576], [0, 0, 0, 11611829], [0, 0, 0, 10889081]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p39_81 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨101507, 1000000⟩, lamU := ⟨116008, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_81 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_82 : SlimCountTreeJ := .split 1 t_bn_p39_80 t_bn_p39_81

private theorem ok_bn_p39_82 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_82 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 1000000⟩, lamU := ⟨101507, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨101507, 1000000⟩, lamU := ⟨116008, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_80 ok_bn_p39_81

private def t_bn_p39_83 : SlimCountTreeJ := .split 3 t_bn_p39_79 t_bn_p39_82

private theorem ok_bn_p39_83 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_83 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_79 ok_bn_p39_82

private def t_bn_p39_84 : SlimCountTreeJ := .split 2 t_bn_p39_74 t_bn_p39_83

private theorem ok_bn_p39_84 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_84 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_74 ok_bn_p39_83

private def t_bn_p39_85 : SlimCountTreeJ := .split 0 t_bn_p39_71 t_bn_p39_84

private theorem ok_bn_p39_85 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_85 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_71 ok_bn_p39_84

private def t_bn_p39_86 : SlimCountTreeJ := .split 1 t_bn_p39_60 t_bn_p39_85

private theorem ok_bn_p39_86 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_86 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_60 ok_bn_p39_85

private def t_bn_p39_87 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))))))

private theorem ok_bn_p39_87 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_87 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_88 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p39_88 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_88 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_89 : SlimCountTreeJ := .split 3 t_bn_p39_87 t_bn_p39_88

private theorem ok_bn_p39_89 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_89 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_87 ok_bn_p39_88

private def t_bn_p39_90 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))))))

private theorem ok_bn_p39_90 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_90 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_91 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_91 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_91 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_92 : SlimCountTreeJ := .split 3 t_bn_p39_90 t_bn_p39_91

private theorem ok_bn_p39_92 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_92 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_90 ok_bn_p39_91

private def t_bn_p39_93 : SlimCountTreeJ := .split 0 t_bn_p39_89 t_bn_p39_92

private theorem ok_bn_p39_93 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_93 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_89 ok_bn_p39_92

private def t_bn_p39_94 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p39_94 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_94 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_95 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p39_95 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_95 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_96 : SlimCountTreeJ := .split 2 t_bn_p39_94 t_bn_p39_95

private theorem ok_bn_p39_96 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_96 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_94 ok_bn_p39_95

private def t_bn_p39_97 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p39_97 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_97 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_98 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p39_98 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_98 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_99 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩)))

private theorem ok_bn_p39_99 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_99 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_100 : SlimCountTreeJ := .split 3 t_bn_p39_98 t_bn_p39_99

private theorem ok_bn_p39_100 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_100 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_98 ok_bn_p39_99

private def t_bn_p39_101 : SlimCountTreeJ := .split 2 t_bn_p39_97 t_bn_p39_100

private theorem ok_bn_p39_101 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_101 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_97 ok_bn_p39_100

private def t_bn_p39_102 : SlimCountTreeJ := .split 0 t_bn_p39_96 t_bn_p39_101

private theorem ok_bn_p39_102 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_102 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_96 ok_bn_p39_101

private def t_bn_p39_103 : SlimCountTreeJ := .split 1 t_bn_p39_93 t_bn_p39_102

private theorem ok_bn_p39_103 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_103 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_93 ok_bn_p39_102

private def t_bn_p39_104 : SlimCountTreeJ := .split 3 t_bn_p39_86 t_bn_p39_103

private theorem ok_bn_p39_104 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_104 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_86 ok_bn_p39_103

private def t_bn_p39_105 : SlimCountTreeJ := .split 1 t_bn_p39_45 t_bn_p39_104

private theorem ok_bn_p39_105 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_105 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨14501, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_45 ok_bn_p39_104

private def t_bn_p39_106 : SlimCountTreeJ := .split 3 t_bn_p39_38 t_bn_p39_105

private theorem ok_bn_p39_106 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_106 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_38 ok_bn_p39_105

private def t_bn_p39_107 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_107 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_107 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_108 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_108 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 16⟩, uShiftU := ⟨1, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_108 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_109 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_bn_p39_109 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_109 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_110 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_110 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_110 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_111 : SlimCountTreeJ := .split 1 t_bn_p39_109 t_bn_p39_110

private theorem ok_bn_p39_111 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_111 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_109 ok_bn_p39_110

private def t_bn_p39_112 : SlimCountTreeJ := .split 3 t_bn_p39_108 t_bn_p39_111

private theorem ok_bn_p39_112 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_112 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 16⟩, uShiftU := ⟨1, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_108 ok_bn_p39_111

private def t_bn_p39_113 : SlimCountTreeJ :=
  (.split 4 (.split 2 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(true, ⟨false, 57154518883880060⟩), (true, ⟨false, 50259827539799930⟩), (true, ⟨false, 46812481867759865⟩), (true, ⟨false, 45088809031739832⟩), (true, ⟨false, 44226972613729816⟩), (true, ⟨false, 43796054404724808⟩), (true, ⟨false, 43742189628599182⟩)], [], (.ownSingle 10)⟩, [], [4], 1, false⟩)) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward) (.split 2 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward))

private theorem ok_bn_p39_113 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_113 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_114 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_114 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ } t_bn_p39_114 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_115 : SlimCountTreeJ := .split 4 t_bn_p39_113 t_bn_p39_114

private theorem ok_bn_p39_115 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_115 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_113 ok_bn_p39_114

private def t_bn_p39_116 : SlimCountTreeJ := .split 2 t_bn_p39_112 t_bn_p39_115

private theorem ok_bn_p39_116 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_116 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_112 ok_bn_p39_115

private def t_bn_p39_117 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_117 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 16⟩, uShiftU := ⟨1, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_117 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_118 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_bn_p39_118 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_118 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_119 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_119 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_119 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_120 : SlimCountTreeJ := .split 1 t_bn_p39_118 t_bn_p39_119

private theorem ok_bn_p39_120 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_120 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_118 ok_bn_p39_119

private def t_bn_p39_121 : SlimCountTreeJ := .split 3 t_bn_p39_117 t_bn_p39_120

private theorem ok_bn_p39_121 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_121 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 16⟩, uShiftU := ⟨1, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_117 ok_bn_p39_120

private def t_bn_p39_122 : SlimCountTreeJ :=
  (.split 2 (.split 0 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(true, ⟨false, 54470902971634945⟩), (true, ⟨false, 41832545225660691⟩), (true, ⟨false, 40252750507413909⟩), (true, ⟨false, 39462853148290518⟩), (true, ⟨false, 39364115978400094⟩), (true, ⟨false, 39339431685927488⟩)], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 29297897159881119⟩), (false, ⟨false, 28992710731132357⟩), (false, ⟨false, 28954562427538761⟩), (true, ⟨false, 53371661537794159⟩), (true, ⟨false, 41282924508740298⟩), (true, ⟨false, 38260740251476832⟩), (true, ⟨false, 38071853735397865⟩), (true, ⟨false, 38024632106378123⟩), (true, ⟨false, 38001021291868252⟩)], [], (.ownSingle 11)⟩, [], [4], 1, true⟩)) .leafJointInward)) (.slim (.split 4 (.split 2 (.leaf ⟨⟨[(true, ⟨false, 51432383710398397⟩), (true, ⟨false, 40126941100102720⟩), (true, ⟨false, 34474219794954881⟩), (true, ⟨false, 34120924713383141⟩), (true, ⟨false, 34076762828186673⟩), (true, ⟨false, 34054681885588439⟩)], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 17560255837537429⟩), (false, ⟨false, 17437026112388471⟩), (false, ⟨false, 17375411249813992⟩), (false, ⟨false, 17344603818526753⟩), (false, ⟨false, 17340752889615848⟩), (false, ⟨false, 17338827425160395⟩), (true, ⟨false, 57946378279221145⟩), (true, ⟨false, 46986625695739974⟩), (true, ⟨false, 41506749403999388⟩), (true, ⟨false, 41335503269882494⟩), (true, ⟨false, 41292691736353270⟩), (true, ⟨false, 41271285969588658⟩), (true, ⟨false, 41260583086206352⟩)], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29297897159881119⟩), (false, ⟨false, 24414914299900932⟩), (false, ⟨false, 24109727871152170⟩), (false, ⟨false, 23957134656777789⟩), (false, ⟨false, 23880838049590598⟩), (false, ⟨false, 23861763897793800⟩), (false, ⟨false, 23856995359844600⟩), (true, ⟨false, 50400339763228629⟩), (true, ⟨false, 39610919126517836⟩), (true, ⟨false, 34216208808162439⟩), (true, ⟨false, 32867531228573590⟩), (true, ⟨false, 32783238879849286⟩), (true, ⟨false, 32762165792668210⟩)], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_bn_p39_122 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_122 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_123 : SlimCountTreeJ :=
  (.split 2 (.split 0 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_bn_p39_123 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨13553, 400000⟩, a0U := ⟨27106, 400000⟩ } t_bn_p39_123 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_124 : SlimCountTreeJ := .split 4 t_bn_p39_122 t_bn_p39_123

private theorem ok_bn_p39_124 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_124 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨13553, 400000⟩, a0U := ⟨27106, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_122 ok_bn_p39_123

private def t_bn_p39_125 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_125 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ } t_bn_p39_125 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_126 : SlimCountTreeJ := .split 4 t_bn_p39_124 t_bn_p39_125

private theorem ok_bn_p39_126 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_126 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_124 ok_bn_p39_125

private def t_bn_p39_127 : SlimCountTreeJ := .split 2 t_bn_p39_121 t_bn_p39_126

private theorem ok_bn_p39_127 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_127 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_121 ok_bn_p39_126

private def t_bn_p39_128 : SlimCountTreeJ := .split 0 t_bn_p39_116 t_bn_p39_127

private theorem ok_bn_p39_128 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_128 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_116 ok_bn_p39_127

private def t_bn_p39_129 : SlimCountTreeJ := .split 1 t_bn_p39_107 t_bn_p39_128

private theorem ok_bn_p39_129 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_129 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_107 ok_bn_p39_128

private def t_bn_p39_130 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))))

private theorem ok_bn_p39_130 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_130 = true := by
  prawitz_kernel_rfl

private def pc_bn_p39_131 : ProbSlabCache :=
  { n := 13, pL := ⟨156, 400⟩, pU := ⟨157, 400⟩,
    massTbl := [(⟨false, 1769707165555281⟩, ⟨false, 1866756168051278⟩), (⟨false, 14864083641556903⟩, ⟨false, 15515497986917994⟩), (⟨false, 57621262511714382⟩, ⟨false, 59518467687521544⟩), (⟨false, 136504691848738928⟩, ⟨false, 139526899660911048⟩), (⟨false, 220485973459383060⟩, ⟨false, 223014306835063315⟩), (⟨false, 256417020986097114⟩, ⟨false, 256649251472482869⟩), (⟨false, 218782968468344280⟩, ⟨false, 220891480355651820⟩), (⟨false, 139877635578121584⟩, ⟨false, 142715894715380844⟩), (⟨false, 67072472797705947⟩, ⟨false, 69155541575045640⟩), (⟨false, 23823555911753455⟩, ⟨false, 24822633807229830⟩), (⟨false, 6092581511857984⟩, ⟨false, 6415067502444458⟩), (⟨false, 1062342826955904⟩, ⟨false, 1130376653068260⟩), (⟨false, 113200465167426⟩, ⟨false, 121720942751525⟩), (⟨false, 5567235991840⟩, ⟨false, 6049442232349⟩)],
    cumHiTbl := [⟨false, 1866756168051278⟩, ⟨false, 17382254154969272⟩, ⟨false, 76900721842490816⟩, ⟨false, 216427621503401864⟩, ⟨false, 439441928338465179⟩, ⟨false, 696091179810948048⟩, ⟨false, 914874148279294044⟩, ⟨false, 1054751783857417344⟩, ⟨false, 1121824256655124578⟩, ⟨false, 1145647812566878748⟩, ⟨false, 1151740394078737304⟩, ⟨false, 1152802736905693286⟩, ⟨false, 1152915937370860725⟩, ⟨false, 1152921504606852567⟩],
    cdfMidTbl := [⟨⟨false, 1817633861352682⟩, ⟨false, 1817633861352684⟩⟩, ⟨⟨false, 17004393988342549⟩, ⟨false, 17004393988342564⟩⟩, ⟨⟨false, 75568532629999561⟩, ⟨false, 75568532629999654⟩⟩, ⟨⟨false, 213581078381693603⟩, ⟨false, 213581078381693982⟩⟩, ⟨⟨false, 435336349533029668⟩, ⟨false, 435336349533030762⟩⟩, ⟨⟨false, 691880332626792604⟩, ⟨false, 691880332626794985⟩⟩, ⟨⟨false, 911725005339585160⟩, ⟨false, 911725005339589257⟩⟩, ⟨⟨false, 1053021478766903512⟩, ⟨false, 1053021478766909325⟩⟩, ⟨⟨false, 1121131021142802679⟩, ⟨false, 1121131021142809779⟩⟩, ⟨⟨false, 1145450307891212904⟩, ⟨false, 1145450307891220719⟩⟩, ⟨⟨false, 1151702411999838994⟩, ⟨false, 1151702411999847095⟩⟩, ⟨⟨false, 1152798310031946496⟩, ⟨false, 1152798310031954675⟩⟩, ⟨⟨false, 1152915700888910773⟩, ⟨false, 1152915700888918978⟩⟩, ⟨⟨false, 1152921504606843141⟩, ⟨false, 1152921504606851347⟩⟩] }

private theorem pc_bn_p39_131_eq :
    pc_bn_p39_131 = buildProbSlabCache spec_bn_p39.n ⟨156, 400⟩ ⟨157, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p39_132 : ProbSlabCache :=
  { n := 13, pL := ⟨157, 400⟩, pU := ⟨158, 400⟩,
    massTbl := [(⟨false, 1677334231695126⟩, ⟨false, 1769707165555283⟩), (⟨false, 14236547569842091⟩, ⟨false, 14864083641556916⟩), (⟨false, 55769616100042572⟩, ⟨false, 57621262511714538⟩), (⟨false, 133509080966768650⟩, ⟨false, 136504691848739214⟩), (⟨false, 217917714801130630⟩, ⟨false, 220485973459383775⟩), (⟨false, 256098339212568138⟩, ⟨false, 256417020986098401⟩), (⟨false, 220891480355650104⟩, ⟨false, 222939601077608844⟩), (⟨false, 142715894715377412⟩, ⟨false, 145555607315133444⟩), (⟨false, 69155541575044353⟩, ⟨false, 71274130028278749⟩), (⟨false, 24822633807229115⟩, ⟨false, 25852416309614180⟩), (⟨false, 6415067502444172⟩, ⟨false, 6751540127138950⟩), (⟨false, 1130376653068104⟩, ⟨false, 1202190090256974⟩), (⟨false, 121720942751499⟩, ⟨false, 130816828003160⟩), (⟨false, 6049442232348⟩, ⟨false, 6569948768119⟩)],
    cumHiTbl := [⟨false, 1769707165555283⟩, ⟨false, 16633790807112199⟩, ⟨false, 74255053318826737⟩, ⟨false, 210759745167565951⟩, ⟨false, 431245718626949726⟩, ⟨false, 687662739613048127⟩, ⟨false, 908554219968699947⟩, ⟨false, 1051270114684080791⟩, ⟨false, 1120425656259126431⟩, ⟨false, 1145248290066356261⟩, ⟨false, 1151663357568800719⟩, ⟨false, 1152793734221868979⟩, ⟨false, 1152915455164620504⟩, ⟨false, 1152921504606852853⟩],
    cdfMidTbl := [⟨⟨false, 1722949350823871⟩, ⟨false, 1722949350823873⟩⟩, ⟨⟨false, 16270325828398604⟩, ⟨false, 16270325828398632⟩⟩, ⟨⟨false, 72960102204926990⟩, ⟨false, 72960102204927096⟩⟩, ⟨⟨false, 207963590276865762⟩, ⟨false, 207963590276866154⟩⟩, ⟨⟨false, 427170284826663002⟩, ⟨false, 427170284826664109⟩⟩, ⟨⟨false, 683438729795188277⟩, ⟨false, 683438729795190671⟩⟩, ⟨⟨false, 905361919252468445⟩, ⟨false, 905361919252472555⟩⟩, ⟨⟨false, 1049497599003072701⟩, ⟨false, 1049497599003078527⟩⟩, ⟨⟨false, 1119708020324887475⟩, ⟨false, 1119708020324894588⟩⟩, ⟨⟨false, 1145041677502861620⟩, ⟨false, 1145041677502869448⟩⟩, ⟨⟨false, 1151623204934665230⟩, ⟨false, 1151623204934673344⟩⟩, ⟨⟨false, 1152789005013963084⟩, ⟨false, 1152789005013971354⟩⟩, ⟨⟨false, 1152915199867907698⟩, ⟨false, 1152915199867915994⟩⟩, ⟨⟨false, 1152921504606843868⟩, ⟨false, 1152921504606852165⟩⟩] }

private theorem pc_bn_p39_132_eq :
    pc_bn_p39_132 = buildProbSlabCache spec_bn_p39.n ⟨157, 400⟩ ⟨158, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p39_133 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))))

private theorem ok_bn_p39_133 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_133 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_134 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))))

private theorem ok_bn_p39_134 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_134 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_135 : SlimCountTreeJ := .split 0 t_bn_p39_133 t_bn_p39_134

private theorem ok_bn_p39_135 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_135 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_131_eq pc_bn_p39_132_eq ok_bn_p39_133 ok_bn_p39_134

private def t_bn_p39_136 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p39_136 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_136 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_137 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))

private theorem ok_bn_p39_137 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_137 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_138 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_138 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_138 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_139 : SlimCountTreeJ := .split 3 t_bn_p39_137 t_bn_p39_138

private theorem ok_bn_p39_139 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_139 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_137 ok_bn_p39_138

private def t_bn_p39_140 : SlimCountTreeJ := .split 2 t_bn_p39_136 t_bn_p39_139

private theorem ok_bn_p39_140 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_140 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_136 ok_bn_p39_139

private def t_bn_p39_141 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p39_141 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_141 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_142 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))

private theorem ok_bn_p39_142 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_142 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_143 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_143 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_143 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_144 : SlimCountTreeJ := .split 3 t_bn_p39_142 t_bn_p39_143

private theorem ok_bn_p39_144 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_144 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_142 ok_bn_p39_143

private def t_bn_p39_145 : SlimCountTreeJ := .split 2 t_bn_p39_141 t_bn_p39_144

private theorem ok_bn_p39_145 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_145 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_141 ok_bn_p39_144

private def t_bn_p39_146 : SlimCountTreeJ := .split 0 t_bn_p39_140 t_bn_p39_145

private theorem ok_bn_p39_146 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_146 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_131_eq pc_bn_p39_132_eq ok_bn_p39_140 ok_bn_p39_145

private def t_bn_p39_147 : SlimCountTreeJ := .split 1 t_bn_p39_135 t_bn_p39_146

private theorem ok_bn_p39_147 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_147 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_135 ok_bn_p39_146

private def t_bn_p39_148 : SlimCountTreeJ := .split 3 t_bn_p39_130 t_bn_p39_147

private theorem ok_bn_p39_148 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_148 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_130 ok_bn_p39_147

private def t_bn_p39_149 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) .leafJointInward)))

private theorem ok_bn_p39_149 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_149 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_150 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_150 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_150 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_151 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward))

private theorem ok_bn_p39_151 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_151 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_152 : SlimCountTreeJ := .split 1 t_bn_p39_150 t_bn_p39_151

private theorem ok_bn_p39_152 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_152 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_150 ok_bn_p39_151

private def t_bn_p39_153 : SlimCountTreeJ := .split 3 t_bn_p39_149 t_bn_p39_152

private theorem ok_bn_p39_153 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_153 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_149 ok_bn_p39_152

private def t_bn_p39_154 : SlimCountTreeJ := .split 2 t_bn_p39_148 t_bn_p39_153

private theorem ok_bn_p39_154 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_154 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_148 ok_bn_p39_153

private def t_bn_p39_155 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))))

private theorem ok_bn_p39_155 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_155 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_156 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_bn_p39_156 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_156 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_157 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p39_157 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_157 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_158 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))

private theorem ok_bn_p39_158 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_158 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_159 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_159 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_159 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_160 : SlimCountTreeJ := .split 3 t_bn_p39_158 t_bn_p39_159

private theorem ok_bn_p39_160 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_160 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_158 ok_bn_p39_159

private def t_bn_p39_161 : SlimCountTreeJ := .split 2 t_bn_p39_157 t_bn_p39_160

private theorem ok_bn_p39_161 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_161 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_157 ok_bn_p39_160

private def t_bn_p39_162 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p39_162 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_162 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_163 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))

private theorem ok_bn_p39_163 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_163 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_164 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_164 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_164 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_165 : SlimCountTreeJ := .split 3 t_bn_p39_163 t_bn_p39_164

private theorem ok_bn_p39_165 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_165 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_163 ok_bn_p39_164

private def t_bn_p39_166 : SlimCountTreeJ := .split 2 t_bn_p39_162 t_bn_p39_165

private theorem ok_bn_p39_166 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_166 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_162 ok_bn_p39_165

private def t_bn_p39_167 : SlimCountTreeJ := .split 0 t_bn_p39_161 t_bn_p39_166

private theorem ok_bn_p39_167 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_167 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_161 ok_bn_p39_166

private def t_bn_p39_168 : SlimCountTreeJ := .split 1 t_bn_p39_156 t_bn_p39_167

private theorem ok_bn_p39_168 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_168 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_156 ok_bn_p39_167

private def t_bn_p39_169 : SlimCountTreeJ := .split 3 t_bn_p39_155 t_bn_p39_168

private theorem ok_bn_p39_169 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_169 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_155 ok_bn_p39_168

private def t_bn_p39_170 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_170 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_170 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_171 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_171 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_171 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_172 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p39_172 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_172 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_173 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p39_173 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_173 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_174 : SlimCountTreeJ := .split 0 t_bn_p39_172 t_bn_p39_173

private theorem ok_bn_p39_174 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_174 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_172 ok_bn_p39_173

private def t_bn_p39_175 : SlimCountTreeJ := .split 1 t_bn_p39_171 t_bn_p39_174

private theorem ok_bn_p39_175 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_175 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_171 ok_bn_p39_174

private def t_bn_p39_176 : SlimCountTreeJ := .split 3 t_bn_p39_170 t_bn_p39_175

private theorem ok_bn_p39_176 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_176 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_170 ok_bn_p39_175

private def t_bn_p39_177 : SlimCountTreeJ := .split 2 t_bn_p39_169 t_bn_p39_176

private theorem ok_bn_p39_177 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_177 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_169 ok_bn_p39_176

private def t_bn_p39_178 : SlimCountTreeJ := .split 0 t_bn_p39_154 t_bn_p39_177

private theorem ok_bn_p39_178 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_178 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_154 ok_bn_p39_177

private def t_bn_p39_179 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))))

private theorem ok_bn_p39_179 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_179 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_180 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))))

private theorem ok_bn_p39_180 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_180 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_181 : SlimCountTreeJ := .split 0 t_bn_p39_179 t_bn_p39_180

private theorem ok_bn_p39_181 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_181 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_131_eq pc_bn_p39_132_eq ok_bn_p39_179 ok_bn_p39_180

private def t_bn_p39_182 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_182 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_182 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_183 : SlimCountTreeJ := .split 1 t_bn_p39_181 t_bn_p39_182

private theorem ok_bn_p39_183 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_183 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_181 ok_bn_p39_182

private def t_bn_p39_184 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p39_184 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_184 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_185 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_185 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_185 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_186 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_186 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_186 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_187 : SlimCountTreeJ := .split 3 t_bn_p39_185 t_bn_p39_186

private theorem ok_bn_p39_187 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_187 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_185 ok_bn_p39_186

private def t_bn_p39_188 : SlimCountTreeJ := .split 2 t_bn_p39_184 t_bn_p39_187

private theorem ok_bn_p39_188 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_188 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_184 ok_bn_p39_187

private def t_bn_p39_189 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p39_189 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_189 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_190 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_190 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_190 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_191 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_191 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_191 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_192 : SlimCountTreeJ := .split 3 t_bn_p39_190 t_bn_p39_191

private theorem ok_bn_p39_192 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_192 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_190 ok_bn_p39_191

private def t_bn_p39_193 : SlimCountTreeJ := .split 2 t_bn_p39_189 t_bn_p39_192

private theorem ok_bn_p39_193 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_193 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_189 ok_bn_p39_192

private def t_bn_p39_194 : SlimCountTreeJ := .split 0 t_bn_p39_188 t_bn_p39_193

private theorem ok_bn_p39_194 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_194 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_131_eq pc_bn_p39_132_eq ok_bn_p39_188 ok_bn_p39_193

private def t_bn_p39_195 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 86296200099059958⟩), (false, ⟨false, 82234664319606325⟩), (false, ⟨false, 80203896429879509⟩), (false, ⟨false, 79188512485016101⟩), (false, ⟨false, 79125050988462138⟩), (false, ⟨false, 79109185614323647⟩), (true, ⟨false, 32492286235629059⟩), (true, ⟨false, 30461518345902242⟩), (true, ⟨false, 30207672359686390⟩), (true, ⟨false, 30080749366578464⟩), (true, ⟨false, 30049018618301482⟩), (true, ⟨false, 30033153244162991⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p39_195 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_195 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_196 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p39_196 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_196 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_197 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70805209454731367⟩), (false, ⟨false, 63177426850677958⟩), (false, ⟨false, 59363535548651253⟩), (false, ⟨false, 58410062723144577⟩), (false, ⟨false, 58171694516767908⟩), (false, ⟨false, 58112102465173740⟩), (false, ⟨false, 58082306439376656⟩), (false, ⟨false, 58067408426478114⟩), (true, ⟨false, 46992698970249939⟩), (true, ⟨false, 45085753319236586⟩), (true, ⟨false, 44609016906483248⟩), (true, ⟨false, 44579220880686164⟩)], [], .fast⟩, [], [4, 6], 5, true⟩)) (.split 3 (.split 4 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 64855422777364967⟩), (false, ⟨false, 58219271286205958⟩), (false, ⟨false, 58115581419156598⟩), (false, ⟨false, 58063736485631918⟩), (true, ⟨false, 46992698970249939⟩), (true, ⟨false, 45085753319236586⟩), (true, ⟨false, 44609016906483248⟩), (true, ⟨false, 44579220880686164⟩)], [], .fast⟩, [], [4, 6], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65139951343619637⟩), (false, ⟨false, 58646064135587963⟩), (false, ⟨false, 55399120531572126⟩), (false, ⟨false, 53775648729564207⟩), (false, ⟨false, 53572714754313217⟩), (false, ⟨false, 53471247766687722⟩), (false, ⟨false, 53420514272874974⟩), (true, ⟨false, 45577481963920286⟩), (true, ⟨false, 42034138063559994⟩), (true, ⟨false, 40262466113379848⟩), (true, ⟨false, 40041007119607329⟩), (true, ⟨false, 40013324745385764⟩), (true, ⟨false, 39999483558274981⟩)], [], .fast⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17926227], [0, 0, 0, 17879970], [0, 0, 0, 17833714], [0, 0, 0, 17787457], [0, 0, 0, 17741201]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 53560218245407671⟩), (false, ⟨false, 53483921638220480⟩), (false, ⟨false, 53445773334626885⟩), (false, ⟨false, 53426699182830087⟩), (false, ⟨false, 53417162106931688⟩), (true, ⟨false, 39133864571714336⟩), (true, ⟨false, 33658081119045239⟩), (true, ⟨false, 30920189392710691⟩), (true, ⟨false, 30235716461127054⟩), (true, ⟨false, 30150157344679099⟩), (true, ⟨false, 30139462455123104⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18375939], [0, 0, 0, 18329683], [0, 0, 0, 18283426], [0, 0, 0, 18237170], [0, 0, 0, 18190913]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65139951343619637⟩), (false, ⟨false, 58646064135587963⟩), (false, ⟨false, 55399120531572126⟩), (false, ⟨false, 53775648729564207⟩), (false, ⟨false, 53572714754313217⟩), (false, ⟨false, 53471247766687722⟩), (false, ⟨false, 53420514272874974⟩), (true, ⟨false, 45577481963920286⟩), (true, ⟨false, 42034138063559994⟩), (true, ⟨false, 40262466113379848⟩), (true, ⟨false, 40041007119607329⟩), (true, ⟨false, 40013324745385764⟩), (true, ⟨false, 39999483558274981⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13449038], [0, 0, 0, 13414648], [0, 0, 0, 13380258], [0, 0, 0, 13345868], [0, 0, 0, 13311478]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_197 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_197 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_198 : SlimCountTreeJ := .split 3 t_bn_p39_196 t_bn_p39_197

private theorem ok_bn_p39_198 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_198 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_196 ok_bn_p39_197

private def t_bn_p39_199 : SlimCountTreeJ := .split 2 t_bn_p39_195 t_bn_p39_198

private theorem ok_bn_p39_199 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_199 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_195 ok_bn_p39_198

private def t_bn_p39_200 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 86367539253147650⟩), (false, ⟨false, 82323838262215940⟩), (false, ⟨false, 80301987766750085⟩), (false, ⟨false, 79796525142883621⟩), (false, ⟨false, 79543793830950389⟩), (false, ⟨false, 79417428174983773⟩), (false, ⟨false, 79354245347000465⟩), (true, ⟨false, 32349607927453675⟩), (true, ⟨false, 30327757431987820⟩), (true, ⟨false, 30075026120054588⟩)], [(false, ⟨false, 79344110796711150⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p39_200 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_200 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_201 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p39_201 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_201 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_202 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71013946984448746⟩), (false, ⟨false, 63383081082814748⟩), (false, ⟨false, 59567648131997749⟩), (false, ⟨false, 59090719013145624⟩), (false, ⟨false, 58852254453719561⟩), (false, ⟨false, 58792638313863045⟩), (false, ⟨false, 58777734278898916⟩), (true, ⟨false, 46790128035693737⟩), (true, ⟨false, 45836269797989487⟩), (true, ⟨false, 45359340679137362⟩), (true, ⟨false, 45120876119711299⟩), (true, ⟨false, 45001643839998268⟩), (true, ⟨false, 44942027700141752⟩), (true, ⟨false, 44912219630213494⟩)], [], .fast⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p39_202 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_202 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_203 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 4 (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 54933557174777098⟩), (false, ⟨false, 54323184317279575⟩), (false, ⟨false, 54170591102905194⟩), (false, ⟨false, 54151516951108396⟩), (false, ⟨false, 54141979875209997⟩), (true, ⟨false, 39021528324618728⟩), (true, ⟨false, 33517660810175729⟩), (true, ⟨false, 30765727052954230⟩), (true, ⟨false, 30593731193127886⟩)], [], .fast⟩, [], [4], 4, true⟩)))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17835978], [0, 0, 0, 17790072], [0, 0, 0, 17744167], [0, 0, 0, 17698261], [0, 0, 0, 17652356]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 54933557174777098⟩), (false, ⟨false, 54323184317279575⟩), (false, ⟨false, 54170591102905194⟩), (false, ⟨false, 54151516951108396⟩), (false, ⟨false, 54141979875209997⟩), (true, ⟨false, 39021528324618728⟩), (true, ⟨false, 33517660810175729⟩), (true, ⟨false, 30765727052954230⟩), (true, ⟨false, 30593731193127886⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18275622], [0, 0, 0, 18229716], [0, 0, 0, 18183811], [0, 0, 0, 18137905], [0, 0, 0, 18092000]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17652356], [0, 0, 0, 17606450], [0, 0, 0, 17560544], [0, 0, 0, 17514639], [0, 0, 0, 17468733]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 54933557174777098⟩), (false, ⟨false, 54323184317279575⟩), (false, ⟨false, 54170591102905194⟩), (false, ⟨false, 54151516951108396⟩), (false, ⟨false, 54141979875209997⟩), (true, ⟨false, 39021528324618728⟩), (true, ⟨false, 33517660810175729⟩), (true, ⟨false, 30765727052954230⟩), (true, ⟨false, 30593731193127886⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18092000], [0, 0, 0, 18046094], [0, 0, 0, 18000189], [0, 0, 0, 17954283], [0, 0, 0, 17908377]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_203 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_203 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_204 : SlimCountTreeJ := .split 3 t_bn_p39_202 t_bn_p39_203

private theorem ok_bn_p39_204 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_204 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_202 ok_bn_p39_203

private def t_bn_p39_205 : SlimCountTreeJ := .split 3 t_bn_p39_201 t_bn_p39_204

private theorem ok_bn_p39_205 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_205 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_201 ok_bn_p39_204

private def t_bn_p39_206 : SlimCountTreeJ := .split 2 t_bn_p39_200 t_bn_p39_205

private theorem ok_bn_p39_206 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_206 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_200 ok_bn_p39_205

private def t_bn_p39_207 : SlimCountTreeJ := .split 0 t_bn_p39_199 t_bn_p39_206

private theorem ok_bn_p39_207 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_207 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_131_eq pc_bn_p39_132_eq ok_bn_p39_199 ok_bn_p39_206

private def t_bn_p39_208 : SlimCountTreeJ := .split 1 t_bn_p39_194 t_bn_p39_207

private theorem ok_bn_p39_208 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_208 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_194 ok_bn_p39_207

private def t_bn_p39_209 : SlimCountTreeJ := .split 3 t_bn_p39_183 t_bn_p39_208

private theorem ok_bn_p39_209 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_209 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_183 ok_bn_p39_208

private def t_bn_p39_210 : SlimCountTreeJ :=
  (.split 2 (.split 0 .leafJointInward (.split 4 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 17209128], [0, 0, 0, 16116992], [0, 0, 0, 15024856], [0, 0, 0, 13932721], [0, 0, 0, 12840585]⟩) (.active ⟨[13955605, 0, 0, 0], [12863469, 0, 0, 0], [11771334, 0, 0, 0], [10679198, 0, 0, 0], [9587063, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[6418089, 0, 0], [6011313, 0, 0], [5604538, 0, 0], [5197762, 0, 0], [4790987, 0, 0]⟩)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 34180880019861306⟩), (false, ⟨false, 31739388589871212⟩), (false, ⟨false, 30518642874876165⟩), (false, ⟨false, 30366049660501784⟩), (false, ⟨false, 30289753053314593⟩), (false, ⟨false, 30270678901517795⟩), (false, ⟨false, 30261141825619396⟩), (false, ⟨false, 30256373287670197⟩), (false, ⟨false, 30253989018695597⟩), (true, ⟨false, 53920583240861246⟩), (true, ⟨false, 41817169878152911⟩), (true, ⟨false, 35765463196798743⟩), (true, ⟨false, 32739609856121659⟩), (true, ⟨false, 31226683185783117⟩), (true, ⟨false, 30848451518198481⟩), (true, ⟨false, 30659335684406163⟩), (true, ⟨false, 30635696205182123⟩)], [(false, ⟨false, 30224111148107644⟩), (false, ⟨false, 30209172212813668⟩), (false, ⟨false, 30201702745166680⟩), (false, ⟨false, 30199835378254933⟩), (false, ⟨false, 30198901694799059⟩), (false, ⟨false, 30198668273935090⟩), (true, ⟨false, 30621290897529973⟩), (true, ⟨false, 30614088243703898⟩), (true, ⟨false, 30610486916790861⟩), (true, ⟨false, 30609586585062601⟩), (true, ⟨false, 30609136419198471⟩), (false, ⟨false, 30195149636770816⟩), (false, ⟨false, 30193390318188679⟩), (false, ⟨false, 30192510658897611⟩), (false, ⟨false, 30192070829252077⟩), (false, ⟨false, 30191850914429310⟩), (true, ⟨false, 30608262024761211⟩), (true, ⟨false, 30607824827542581⟩), (true, ⟨false, 30607606228933266⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward))) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p39_210 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_210 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_211 : SlimCountTreeJ :=
  (.split 2 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p39_211 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 400000⟩, a0U := ⟨27106, 400000⟩ } t_bn_p39_211 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_212 : SlimCountTreeJ := .split 4 t_bn_p39_210 t_bn_p39_211

private theorem ok_bn_p39_212 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_212 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 400000⟩, a0U := ⟨27106, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_210 ok_bn_p39_211

private def t_bn_p39_213 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_213 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ } t_bn_p39_213 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_214 : SlimCountTreeJ := .split 4 t_bn_p39_212 t_bn_p39_213

private theorem ok_bn_p39_214 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_214 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_212 ok_bn_p39_213

private def t_bn_p39_215 : SlimCountTreeJ := .split 2 t_bn_p39_209 t_bn_p39_214

private theorem ok_bn_p39_215 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_215 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_209 ok_bn_p39_214

private def t_bn_p39_216 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))))

private theorem ok_bn_p39_216 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_216 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_217 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))))

private theorem ok_bn_p39_217 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_217 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_218 : SlimCountTreeJ := .split 0 t_bn_p39_216 t_bn_p39_217

private theorem ok_bn_p39_218 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_218 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_216 ok_bn_p39_217

private def t_bn_p39_219 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 82234541298682732⟩), (false, ⟨false, 74933660382282054⟩), (false, ⟨false, 73108440153181884⟩), (false, ⟨false, 73051402021022503⟩), (false, ⟨false, 73022882954942813⟩), (false, ⟨false, 73008623421902968⟩), (true, ⟨false, 29203523665602710⟩), (true, ⟨false, 25553083207402371⟩), (true, ⟨false, 25096778150127328⟩), (true, ⟨false, 24868625621489807⟩)], [(false, ⟨false, 73000181193479719⟩)], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p39_219 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_219 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_220 : SlimCountTreeJ := .split 1 t_bn_p39_218 t_bn_p39_219

private theorem ok_bn_p39_220 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_220 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_218 ok_bn_p39_219

private def t_bn_p39_221 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p39_221 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_221 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_222 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_222 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_222 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_223 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_223 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_223 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_224 : SlimCountTreeJ := .split 3 t_bn_p39_222 t_bn_p39_223

private theorem ok_bn_p39_224 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_224 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_222 ok_bn_p39_223

private def t_bn_p39_225 : SlimCountTreeJ := .split 2 t_bn_p39_221 t_bn_p39_224

private theorem ok_bn_p39_225 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_225 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_221 ok_bn_p39_224

private def t_bn_p39_226 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p39_226 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_226 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_227 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_227 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_227 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_228 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_228 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_228 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_229 : SlimCountTreeJ := .split 3 t_bn_p39_227 t_bn_p39_228

private theorem ok_bn_p39_229 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_229 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_227 ok_bn_p39_228

private def t_bn_p39_230 : SlimCountTreeJ := .split 2 t_bn_p39_226 t_bn_p39_229

private theorem ok_bn_p39_230 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_230 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_226 ok_bn_p39_229

private def t_bn_p39_231 : SlimCountTreeJ := .split 0 t_bn_p39_225 t_bn_p39_230

private theorem ok_bn_p39_231 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_231 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_225 ok_bn_p39_230

private def t_bn_p39_232 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 86440154127387413⟩), (false, ⟨false, 82414606855015644⟩), (false, ⟨false, 80401833218829759⟩), (false, ⟨false, 79898639809783288⟩), (false, ⟨false, 79647043105260052⟩), (false, ⟨false, 79584143929129243⟩), (false, ⟨false, 79552694341063838⟩), (false, ⟨false, 79536969547031136⟩), (true, ⟨false, 32204378178974150⟩), (true, ⟨false, 30191604542788265⟩), (true, ⟨false, 30065806190526647⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p39_232 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_232 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_233 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p39_233 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_233 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_234 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p39_234 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨319022, 2000000⟩, lamU := ⟨333523, 2000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_234 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_235 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 3 (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13324899], [0, 0, 0, 13291039], [0, 0, 0, 13257178], [0, 0, 0, 13223318], [0, 0, 0, 13189458]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 54933557174777098⟩), (false, ⟨false, 54857260567589907⟩), (false, ⟨false, 54819112263996312⟩), (true, ⟨false, 38911828091605211⟩), (true, ⟨false, 33380535518908833⟩), (true, ⟨false, 31997712375734738⟩), (true, ⟨false, 31306300804147691⟩), (true, ⟨false, 31133447911250929⟩), (true, ⟨false, 31047021464802548⟩), (true, ⟨false, 31003808241578357⟩), (true, ⟨false, 30993004935772309⟩)], [], .fast⟩, [], [4, 6], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17740492], [0, 0, 0, 17694948], [0, 0, 0, 17649404], [0, 0, 0, 17603860], [0, 0, 0, 17558317]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 54933557174777098⟩), (false, ⟨false, 54857260567589907⟩), (false, ⟨false, 54819112263996312⟩), (true, ⟨false, 38911828091605211⟩), (true, ⟨false, 33380535518908833⟩), (true, ⟨false, 31997712375734738⟩), (true, ⟨false, 31306300804147691⟩), (true, ⟨false, 31133447911250929⟩), (true, ⟨false, 31047021464802548⟩), (true, ⟨false, 31003808241578357⟩), (true, ⟨false, 30993004935772309⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13509219], [0, 0, 0, 13475359], [0, 0, 0, 13441498], [0, 0, 0, 13407638], [0, 0, 0, 13373778]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17558317], [0, 0, 0, 17512773], [0, 0, 0, 17467229], [0, 0, 0, 17421685], [0, 0, 0, 17376141]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 54933557174777098⟩), (false, ⟨false, 54857260567589907⟩), (false, ⟨false, 54819112263996312⟩), (true, ⟨false, 38911828091605211⟩), (true, ⟨false, 33380535518908833⟩), (true, ⟨false, 31997712375734738⟩), (true, ⟨false, 31306300804147691⟩), (true, ⟨false, 31133447911250929⟩), (true, ⟨false, 31047021464802548⟩), (true, ⟨false, 31003808241578357⟩), (true, ⟨false, 30993004935772309⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17988412], [0, 0, 0, 17942868], [0, 0, 0, 17897324], [0, 0, 0, 17851780], [0, 0, 0, 17806236]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_235 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨333523, 2000000⟩, lamU := ⟨348024, 2000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_235 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_236 : SlimCountTreeJ := .split 1 t_bn_p39_234 t_bn_p39_235

private theorem ok_bn_p39_236 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_236 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨319022, 2000000⟩, lamU := ⟨333523, 2000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨333523, 2000000⟩, lamU := ⟨348024, 2000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_234 ok_bn_p39_235

private def t_bn_p39_237 : SlimCountTreeJ := .split 3 t_bn_p39_233 t_bn_p39_236

private theorem ok_bn_p39_237 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_237 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_233 ok_bn_p39_236

private def t_bn_p39_238 : SlimCountTreeJ := .split 2 t_bn_p39_232 t_bn_p39_237

private theorem ok_bn_p39_238 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_238 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_232 ok_bn_p39_237

private def t_bn_p39_239 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 86514071362725532⟩), (false, ⟨false, 82507003399188293⟩), (false, ⟨false, 80503469417419673⟩), (false, ⟨false, 80002585921977518⟩), (false, ⟨false, 79752144174256440⟩), (false, ⟨false, 79689533737326170⟩), (false, ⟨false, 79673881128093602⟩), (true, ⟨false, 32056543708297910⟩), (true, ⟨false, 30053009726529290⟩), (true, ⟨false, 30021704508064155⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p39_239 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_239 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_240 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p39_240 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_240 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_241 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p39_241 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨319022, 2000000⟩, lamU := ⟨333523, 2000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_241 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_242 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13248990], [0, 0, 0, 13215406], [0, 0, 0, 13181822], [0, 0, 0, 13148239], [0, 0, 0, 13114655]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 55543930032274621⟩), (false, ⟨false, 55467633425087430⟩), (false, ⟨false, 55448559273290632⟩), (true, ⟨false, 38804680007014885⟩), (true, ⟨false, 33246600413170925⟩), (true, ⟨false, 31857080514709935⟩), (true, ⟨false, 31509700540094687⟩), (true, ⟨false, 31422855546440875⟩), (true, ⟨false, 31379433049613969⟩), (true, ⟨false, 31368577425407242⟩)], [], .fast⟩, [], [4, 6], 5, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17639879], [0, 0, 0, 17594707], [0, 0, 0, 17549535], [0, 0, 0, 17504364], [0, 0, 0, 17459192]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 55543930032274621⟩), (false, ⟨false, 55467633425087430⟩), (false, ⟨false, 55448559273290632⟩), (true, ⟨false, 38804680007014885⟩), (true, ⟨false, 33246600413170925⟩), (true, ⟨false, 31857080514709935⟩), (true, ⟨false, 31509700540094687⟩), (true, ⟨false, 31422855546440875⟩), (true, ⟨false, 31379433049613969⟩), (true, ⟨false, 31368577425407242⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13427466], [0, 0, 0, 13393882], [0, 0, 0, 13360299], [0, 0, 0, 13326715], [0, 0, 0, 13293131]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17459192], [0, 0, 0, 17414020], [0, 0, 0, 17368849], [0, 0, 0, 17323677], [0, 0, 0, 17278505]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 55543930032274621⟩), (false, ⟨false, 55467633425087430⟩), (false, ⟨false, 55448559273290632⟩), (true, ⟨false, 38804680007014885⟩), (true, ⟨false, 33246600413170925⟩), (true, ⟨false, 31857080514709935⟩), (true, ⟨false, 31509700540094687⟩), (true, ⟨false, 31422855546440875⟩), (true, ⟨false, 31379433049613969⟩), (true, ⟨false, 31368577425407242⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13293131], [0, 0, 0, 13259548], [0, 0, 0, 13225964], [0, 0, 0, 13192380], [0, 0, 0, 13158797]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_242 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨333523, 2000000⟩, lamU := ⟨348024, 2000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_242 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_243 : SlimCountTreeJ := .split 1 t_bn_p39_241 t_bn_p39_242

private theorem ok_bn_p39_243 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_243 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨319022, 2000000⟩, lamU := ⟨333523, 2000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨333523, 2000000⟩, lamU := ⟨348024, 2000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_241 ok_bn_p39_242

private def t_bn_p39_244 : SlimCountTreeJ := .split 3 t_bn_p39_240 t_bn_p39_243

private theorem ok_bn_p39_244 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_244 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_240 ok_bn_p39_243

private def t_bn_p39_245 : SlimCountTreeJ := .split 2 t_bn_p39_239 t_bn_p39_244

private theorem ok_bn_p39_245 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_245 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_239 ok_bn_p39_244

private def t_bn_p39_246 : SlimCountTreeJ := .split 0 t_bn_p39_238 t_bn_p39_245

private theorem ok_bn_p39_246 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_246 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_238 ok_bn_p39_245

private def t_bn_p39_247 : SlimCountTreeJ := .split 1 t_bn_p39_231 t_bn_p39_246

private theorem ok_bn_p39_247 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_247 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_231 ok_bn_p39_246

private def t_bn_p39_248 : SlimCountTreeJ := .split 3 t_bn_p39_220 t_bn_p39_247

private theorem ok_bn_p39_248 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_248 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_220 ok_bn_p39_247

private def t_bn_p39_249 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(true, ⟨false, 59762111442802295⟩), (true, ⟨false, 52201688245892046⟩), (true, ⟨false, 48421476647436921⟩), (true, ⟨false, 48185213422533475⟩), (true, ⟨false, 48067081810081752⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 17448008], [0, 0, 0, 16361861], [0, 0, 0, 15275715], [0, 0, 0, 14189568], [0, 0, 0, 13103421]⟩) (.active ⟨[14199547, 0, 0, 0], [13113400, 0, 0, 0], [12027254, 0, 0, 0], [10941107, 0, 0, 0], [9854961, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[6371775, 0, 0], [5968200, 0, 0], [5564625, 0, 0], [5161050, 0, 0], [4757475, 0, 0]⟩)⟩, [], [4], 2, true⟩))))) .leafJointInward) .leafJointInward)

private theorem ok_bn_p39_249 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 800000⟩, a0U := ⟨13553, 800000⟩ } t_bn_p39_249 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_250 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 0 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupled 14 ⟨[4757616, 0, 0], [4456373, 0, 0], [4155130, 0, 0], [3853887, 0, 0], [3552644, 0, 0]⟩)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 34180880019861306⟩), (false, ⟨false, 31739388589871212⟩), (false, ⟨false, 31129015732373688⟩), (false, ⟨false, 30823829303624926⟩), (false, ⟨false, 30804755151828128⟩), (false, ⟨false, 30799986613878928⟩), (true, ⟨false, 53823914310719607⟩), (true, ⟨false, 41672166482940453⟩), (true, ⟨false, 35596292569050876⟩), (true, ⟨false, 32558355612106087⟩), (true, ⟨false, 31039387133633693⟩), (true, ⟨false, 30991919368681430⟩), (true, ⟨false, 30968185486205299⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 23003191], [0, 0, 0, 21548081], [0, 0, 0, 20092971], [0, 0, 0, 18637862], [0, 0, 0, 17182752]⟩) (.active ⟨[19759718, 0, 0, 0], [18304609, 0, 0, 0], [16849499, 0, 0, 0], [15394389, 0, 0, 0], [13939280, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 17095554], [0, 0, 0, 16013729], [0, 0, 0, 14931904], [0, 0, 0, 13850080], [0, 0, 0, 12768255]⟩) (.active ⟨[13852082, 0, 0, 0], [12770257, 0, 0, 0], [11688432, 0, 0, 0], [10606607, 0, 0, 0], [9524782, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34180880019861306⟩), (false, ⟨false, 31739388589871212⟩), (false, ⟨false, 31434202161122450⟩), (false, ⟨false, 31357905553935259⟩), (false, ⟨false, 31338831402138461⟩), (false, ⟨false, 31329294326240062⟩), (false, ⟨false, 31326910057265462⟩), (true, ⟨false, 53728384808572975⟩), (true, ⟨false, 41528872229720504⟩), (true, ⟨false, 35429115940294269⟩), (true, ⟨false, 32379237795581151⟩), (true, ⟨false, 31616768259402871⟩), (true, ⟨false, 31426150875358301⟩), (true, ⟨false, 31330842183336016⟩), (true, ⟨false, 31283187837324873⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) .leafJointInward) .leafJointInward)

private theorem ok_bn_p39_250 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 800000⟩, a0U := ⟨27106, 800000⟩ } t_bn_p39_250 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_251 : SlimCountTreeJ := .split 4 t_bn_p39_249 t_bn_p39_250

private theorem ok_bn_p39_251 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_251 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 800000⟩, a0U := ⟨13553, 800000⟩ }) (rBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 800000⟩, a0U := ⟨27106, 800000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_249 ok_bn_p39_250

private def t_bn_p39_252 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 0 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[6352037, 0, 0], [5950098, 0, 0], [5548159, 0, 0], [5146219, 0, 0], [4744280, 0, 0]⟩)⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[6331961, 0, 0], [5931680, 0, 0], [5531399, 0, 0], [5131119, 0, 0], [4730838, 0, 0]⟩)⟩, [], [4], 3, true⟩))))) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupled 14 ⟨[4701534, 0, 0], [4403938, 0, 0], [4106343, 0, 0], [3808748, 0, 0], [3511153, 0, 0]⟩)⟩, [], [4], 3, true⟩)) .leafJointInward))) .leafJointInward))

private theorem ok_bn_p39_252 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 800000⟩, a0U := ⟨13553, 800000⟩ } t_bn_p39_252 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_253 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 17049184], [0, 0, 0, 15971744], [0, 0, 0, 14894303], [0, 0, 0, 13816862], [0, 0, 0, 12739421]⟩) (.active ⟨[13810627, 0, 0, 0], [12733187, 0, 0, 0], [11655746, 0, 0, 0], [10578305, 0, 0, 0], [9500865, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 17042078], [0, 0, 0, 15964637], [0, 0, 0, 14887196], [0, 0, 0, 13809756], [0, 0, 0, 12732315]⟩) (.active ⟨[13803521, 0, 0, 0], [12726080, 0, 0, 0], [11648640, 0, 0, 0], [10571199, 0, 0, 0], [9493758, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34180880019861306⟩), (false, ⟨false, 32960134304866259⟩), (false, ⟨false, 32349761447368735⟩), (false, ⟨false, 32044575018619973⟩), (false, ⟨false, 31891981804245592⟩), (false, ⟨false, 31853833500651997⟩), (false, ⟨false, 31844296424753598⟩), (false, ⟨false, 31839527886804398⟩), (false, ⟨false, 31837143617829798⟩), (true, ⟨false, 53633976445703554⟩), (true, ⟨false, 41387259685416373⟩), (true, ⟨false, 35263901305272782⟩), (true, ⟨false, 32202222115200987⟩), (true, ⟨false, 31819512216442012⟩), (true, ⟨false, 31628157267062525⟩), (true, ⟨false, 31604237898390089⟩), (true, ⟨false, 31592278214053871⟩)], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 16995363], [0, 0, 0, 15922368], [0, 0, 0, 14849373], [0, 0, 0, 13776378], [0, 0, 0, 12703383]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupled 14 ⟨[4708604, 0, 0], [4411009, 0, 0], [4113414, 0, 0], [3815819, 0, 0], [3518223, 0, 0]⟩)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34180880019861306⟩), (false, ⟨false, 32960134304866259⟩), (false, ⟨false, 32349761447368735⟩), (false, ⟨false, 32311613143775139⟩), (false, ⟨false, 32292538991978341⟩), (false, ⟨false, 32290154723003741⟩), (true, ⟨false, 53523448392608249⟩), (true, ⟨false, 41238690525465042⟩), (true, ⟨false, 35096311591893438⟩), (true, ⟨false, 32025122125107636⟩), (true, ⟨false, 31929147454270579⟩), (true, ⟨false, 31881160118852051⟩), (true, ⟨false, 31857166451142787⟩), (true, ⟨false, 31845169617288155⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_bn_p39_253 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨4, 8⟩, alU := ⟨5, 8⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 800000⟩, a0U := ⟨27106, 800000⟩ } t_bn_p39_253 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_254 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 26856405729891026⟩), (false, ⟨false, 25635660014895979⟩), (false, ⟨false, 25483066800521598⟩), (false, ⟨false, 25406770193334407⟩), (true, ⟨false, 62025672834878664⟩), (true, ⟨false, 49109044328890478⟩), (true, ⟨false, 42650730075896385⟩), (true, ⟨false, 42247085435084254⟩), (true, ⟨false, 42045263114678188⟩), (true, ⟨false, 42020035324627429⟩)], [], (.coupled 14 ⟨[4806195, 0, 0], [4508599, 0, 0], [4211004, 0, 0], [3913409, 0, 0], [3615813, 0, 0]⟩)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p39_254 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨5, 8⟩, alU := ⟨6, 8⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 800000⟩, a0U := ⟨27106, 800000⟩ } t_bn_p39_254 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_255 : SlimCountTreeJ := .split 2 t_bn_p39_253 t_bn_p39_254

private theorem ok_bn_p39_255 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 800000⟩, a0U := ⟨27106, 800000⟩ } t_bn_p39_255 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨4, 8⟩, alU := ⟨5, 8⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 800000⟩, a0U := ⟨27106, 800000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨5, 8⟩, alU := ⟨6, 8⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 800000⟩, a0U := ⟨27106, 800000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_253 ok_bn_p39_254

private def t_bn_p39_256 : SlimCountTreeJ := .split 4 t_bn_p39_252 t_bn_p39_255

private theorem ok_bn_p39_256 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_256 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 800000⟩, a0U := ⟨13553, 800000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 800000⟩, a0U := ⟨27106, 800000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_252 ok_bn_p39_255

private def t_bn_p39_257 : SlimCountTreeJ := .split 0 t_bn_p39_251 t_bn_p39_256

private theorem ok_bn_p39_257 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_257 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_251 ok_bn_p39_256

private def t_bn_p39_258 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_258 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_258 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_259 : SlimCountTreeJ := .split 2 t_bn_p39_257 t_bn_p39_258

private theorem ok_bn_p39_259 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_259 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_257 ok_bn_p39_258

private def t_bn_p39_260 : SlimCountTreeJ :=
  (.split 2 (.split 0 (.split 4 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 4 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 48829828599801865⟩), (false, ⟨false, 43946845739821678⟩), (false, ⟨false, 41505354309831585⟩), (false, ⟨false, 40284608594836538⟩), (false, ⟨false, 39674235737339015⟩), (false, ⟨false, 39521642522964634⟩), (false, ⟨false, 39445345915777443⟩), (false, ⟨false, 39435808839879044⟩), (true, ⟨false, 48657688452319689⟩), (true, ⟨false, 38805810555320762⟩), (true, ⟨false, 33879871606821298⟩), (true, ⟨false, 31416902132571566⟩), (true, ⟨false, 30185417395446700⟩), (true, ⟨false, 29569675026884267⟩), (true, ⟨false, 29415739434743659⟩), (true, ⟨false, 29377255536708507⟩), (true, ⟨false, 29367634562199719⟩)], [(false, ⟨false, 39249835859860268⟩), (false, ⟨false, 39156849369850880⟩), (false, ⟨false, 39133602747348533⟩), (false, ⟨false, 39121979436097359⟩), (false, ⟨false, 39116167780471772⟩), (false, ⟨false, 39113261952658979⟩), (false, ⟨false, 39111809038752582⟩), (false, ⟨false, 39111082581799384⟩), (false, ⟨false, 39110719353322785⟩), (false, ⟨false, 39110537739084485⟩), (false, ⟨false, 39110446931965335⟩), (true, ⟨false, 29160783610260777⟩), (true, ⟨false, 29057358134291306⟩), (true, ⟨false, 29005645396306570⟩), (true, ⟨false, 28979789027314202⟩), (true, ⟨false, 28966860842818018⟩), (true, ⟨false, 28960396750569926⟩), (true, ⟨false, 28957164704445880⟩), (true, ⟨false, 28955548681383857⟩), (true, ⟨false, 28954740669852846⟩), (true, ⟨false, 28954336664087340⟩), (true, ⟨false, 28954134661204587⟩), (true, ⟨false, 28954033659763211⟩), (false, ⟨false, 39087154905903413⟩), (false, ⟨false, 39075508892872452⟩), (false, ⟨false, 39069685886356972⟩), (false, ⟨false, 39066774383099232⟩), (false, ⟨false, 39065318631470362⟩), (false, ⟨false, 39064590755655927⟩), (false, ⟨false, 39064226817748709⟩), (false, ⟨false, 39064044848795100⟩), (false, ⟨false, 39063953864318296⟩), (false, ⟨false, 39063908372079894⟩), (false, ⟨false, 39063885625960693⟩), (false, ⟨false, 39063874252901092⟩), (true, ⟨false, 28953983159042523⟩), (true, ⟨false, 28953957908682179⟩), (true, ⟨false, 28953945283502007⟩), (true, ⟨false, 28953938970911921⟩), (true, ⟨false, 28953935814616878⟩), (true, ⟨false, 28953934236469356⟩), (true, ⟨false, 28953933447395595⟩), (true, ⟨false, 28953933052858715⟩), (true, ⟨false, 28953932855590275⟩), (true, ⟨false, 28953932756956055⟩), (true, ⟨false, 28953932707638945⟩), (true, ⟨false, 28953932682980390⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p39_260 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 400000⟩, a0U := ⟨27106, 400000⟩ } t_bn_p39_260 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_261 : SlimCountTreeJ := .split 4 t_bn_p39_259 t_bn_p39_260

private theorem ok_bn_p39_261 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_261 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 400000⟩, a0U := ⟨27106, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_259 ok_bn_p39_260

private def t_bn_p39_262 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_262 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ } t_bn_p39_262 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_263 : SlimCountTreeJ := .split 4 t_bn_p39_261 t_bn_p39_262

private theorem ok_bn_p39_263 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_263 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_261 ok_bn_p39_262

private def t_bn_p39_264 : SlimCountTreeJ := .split 2 t_bn_p39_248 t_bn_p39_263

private theorem ok_bn_p39_264 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_264 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_248 ok_bn_p39_263

private def t_bn_p39_265 : SlimCountTreeJ := .split 0 t_bn_p39_215 t_bn_p39_264

private theorem ok_bn_p39_265 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_265 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_215 ok_bn_p39_264

private def t_bn_p39_266 : SlimCountTreeJ := .split 1 t_bn_p39_178 t_bn_p39_265

private theorem ok_bn_p39_266 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_266 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_178 ok_bn_p39_265

private def t_bn_p39_267 : SlimCountTreeJ := .split 3 t_bn_p39_129 t_bn_p39_266

private theorem ok_bn_p39_267 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_267 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_129 ok_bn_p39_266

private def t_bn_p39_268 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 48727243051020372⟩), (false, ⟨false, 43306004023641317⟩), (false, ⟨false, 42628349145218935⟩), (false, ⟨false, 42289521706007744⟩), (false, ⟨false, 42204814846204946⟩), (false, ⟨false, 42162461416303547⟩), (true, ⟨false, 39267625440862927⟩), (true, ⟨false, 33846386413483872⟩), (true, ⟨false, 31135766899794344⟩), (true, ⟨false, 30458112021371962⟩), (true, ⟨false, 30119284582160771⟩), (true, ⟨false, 29949870862555175⟩), (true, ⟨false, 29939282505079825⟩)], [], (.ownSingle 12)⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p39_268 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 16⟩, uShiftU := ⟨1, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_268 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_269 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 4 (.split 4 (.split 0 .leafJointInward (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_269 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_269 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_270 : SlimCountTreeJ := .split 3 t_bn_p39_268 t_bn_p39_269

private theorem ok_bn_p39_270 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_270 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 16⟩, uShiftU := ⟨1, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_268 ok_bn_p39_269

private def t_bn_p39_271 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 58783203003773763⟩), (false, ⟨false, 49985116478100718⟩), (false, ⟨false, 49435236070246152⟩), (false, ⟨false, 49160295866318869⟩), (false, ⟨false, 49091560815337048⟩), (false, ⟨false, 49057193289846138⟩), (true, ⟨false, 17596173051346089⟩), (true, ⟨false, 8798086525673044⟩), (true, ⟨false, 6598564894254783⟩), (true, ⟨false, 5498804078545652⟩), (true, ⟨false, 5223863874618369⟩), (true, ⟨false, 5086393772654728⟩), (true, ⟨false, 5017658721672907⟩), (true, ⟨false, 4983291196181997⟩), (true, ⟨false, 4966107433436542⟩)], [(false, ⟨false, 48073422872668830⟩), (false, ⟨false, 47581537664080176⟩), (false, ⟨false, 47335595059785849⟩), (false, ⟨false, 47212623757638685⟩), (false, ⟨false, 47181880932101894⟩), (false, ⟨false, 47166509519333498⟩), (false, ⟨false, 47158823812949300⟩), (false, ⟨false, 47154980959757201⟩), (false, ⟨false, 47153059533161152⟩), (false, ⟨false, 47141407131636281⟩), (false, ⟨false, 47135580930873846⟩), (false, ⟨false, 47132667830492628⟩), (false, ⟨false, 47131211280302019⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 43350372896847661⟩), (false, ⟨false, 35404196432566389⟩), (false, ⟨false, 31431108200425753⟩), (false, ⟨false, 30437836142390594⟩), (false, ⟨false, 29941200113373014⟩), (false, ⟨false, 29692882098864224⟩), (false, ⟨false, 29568723091609829⟩), (false, ⟨false, 29506643587982632⟩), (false, ⟨false, 29491123712075832⟩), (true, ⟨false, 33029003158272192⟩), (true, ⟨false, 25082826693990920⟩), (true, ⟨false, 21109738461850284⟩), (true, ⟨false, 19123194345779966⟩), (true, ⟨false, 18874876331271176⟩), (true, ⟨false, 18750717324016781⟩), (true, ⟨false, 18688637820389583⟩), (true, ⟨false, 18680877882436183⟩)], [(false, ⟨false, 28474571840180475⟩), (false, ⟨false, 27966295904232796⟩), (false, ⟨false, 27839226920245876⟩), (false, ⟨false, 27775692428252416⟩), (false, ⟨false, 27743925182255686⟩), (false, ⟨false, 27728041559257321⟩), (false, ⟨false, 27720099747758139⟩), (false, ⟨false, 27716128842008548⟩), (false, ⟨false, 27714143389133752⟩), (false, ⟨false, 27713150662696354⟩), (false, ⟨false, 27712654299477655⟩), (true, ⟨false, 17908764056072916⟩), (true, ⟨false, 17522707142891282⟩), (true, ⟨false, 17329678686300465⟩), (true, ⟨false, 17233164458005057⟩), (true, ⟨false, 17184907343857353⟩), (true, ⟨false, 17160778786783501⟩), (true, ⟨false, 17148714508246575⟩), (true, ⟨false, 17142682368978112⟩), (true, ⟨false, 17139666299343880⟩), (true, ⟨false, 17138158264526764⟩), (true, ⟨false, 17137404247118206⟩), (true, ⟨false, 17137027238413927⟩), (false, ⟨false, 27585337133881386⟩), (false, ⟨false, 27521678551083252⟩), (false, ⟨false, 27489849259684185⟩), (false, ⟨false, 27473934613984651⟩), (false, ⟨false, 27465977291134884⟩), (false, ⟨false, 27461998629710001⟩), (false, ⟨false, 27460009298997559⟩), (false, ⟨false, 27459014633641338⟩), (false, ⟨false, 27458517300963228⟩), (false, ⟨false, 27458268634624173⟩), (false, ⟨false, 27458144301454645⟩), (false, ⟨false, 27458082134869881⟩), (true, ⟨false, 17136838734061788⟩), (true, ⟨false, 17136744481885718⟩), (true, ⟨false, 17136697355797683⟩), (true, ⟨false, 17136673792753666⟩), (true, ⟨false, 17136662011231657⟩), (true, ⟨false, 17136656120470653⟩), (true, ⟨false, 17136653175090151⟩), (true, ⟨false, 17136651702399900⟩), (true, ⟨false, 17136650966054774⟩), (true, ⟨false, 17136650597882211⟩), (true, ⟨false, 17136650413795930⟩), (true, ⟨false, 17136650321752789⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64472856776291114⟩), (false, ⟨false, 63017492599799649⟩), (false, ⟨false, 62926532338768932⟩), (false, ⟨false, 62881052208253573⟩), (false, ⟨false, 62858312142995894⟩), (false, ⟨false, 62846942110367054⟩), (true, ⟨false, 23285826823863440⟩), (true, ⟨false, 17464370117897580⟩), (true, ⟨false, 16009005941406115⟩), (true, ⟨false, 15281323853160382⟩), (true, ⟨false, 15190363592129665⟩), (true, ⟨false, 15144883461614307⟩), (true, ⟨false, 15122143396356628⟩), (true, ⟨false, 15110773363727788⟩)], [(false, ⟨false, 62762333078500103⟩), (false, ⟨false, 62720028562566627⟩), (false, ⟨false, 62698876304599889⟩), (false, ⟨false, 62688300175616520⟩), (false, ⟨false, 62683012111124836⟩), (false, ⟨false, 62662019941047983⟩), (false, ⟨false, 62656771898528769⟩)], (.ownSingle 12)⟩, [], [4, 6], 5, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_271 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_271 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_272 : SlimCountTreeJ := .split 0 t_bn_p39_270 t_bn_p39_271

private theorem ok_bn_p39_272 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_272 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_270 ok_bn_p39_271

private def t_bn_p39_273 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 66995021788884237⟩), (false, ⟨false, 61983174450197136⟩), (false, ⟨false, 59477250780853586⟩), (false, ⟨false, 58850769863517698⟩), (false, ⟨false, 58772459748850712⟩), (false, ⟨false, 58733304691517219⟩), (false, ⟨false, 58713727162850472⟩), (false, ⟨false, 58703938398517099⟩), (true, ⟨false, 20047389354748401⟩), (true, ⟨false, 10023694677374200⟩), (true, ⟨false, 7517771008030650⟩), (true, ⟨false, 7361150778696678⟩), (true, ⟨false, 7341573250029931⟩)], [(false, ⟨false, 57969169275743270⟩), (false, ⟨false, 57601784714356355⟩), (false, ⟨false, 57418092433662898⟩), (false, ⟨false, 57326246293316169⟩), (false, ⟨false, 57280323223142805⟩), (false, ⟨false, 57257361688056123⟩), (false, ⟨false, 57245880920512782⟩), (false, ⟨false, 57240140536741111⟩), (false, ⟨false, 57237270344855276⟩), (false, ⟨false, 56915719160145293⟩), (false, ⟨false, 56835331363967797⟩), (false, ⟨false, 56795137465879049⟩), (false, ⟨false, 56775040516834675⟩), (false, ⟨false, 56764992042312488⟩), (false, ⟨false, 56759967805051395⟩), (false, ⟨false, 56757455686420848⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))

private theorem ok_bn_p39_273 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨101507, 500000⟩, lamU := ⟨116008, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_273 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_274 : SlimCountTreeJ := .split 1 t_bn_p39_272 t_bn_p39_273

private theorem ok_bn_p39_274 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_274 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨101507, 500000⟩, lamU := ⟨116008, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_272 ok_bn_p39_273

private def t_bn_p39_275 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 17082916], [0, 0, 0, 17014440], [0, 0, 0, 16945964], [0, 0, 0, 16877488], [0, 0, 0, 16809012]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_275 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 32⟩, uShiftU := ⟨5, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_275 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_276 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 14)⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 13)⟩, [], [4], 6, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_276 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨5, 32⟩, uShiftU := ⟨6, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_276 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_277 : SlimCountTreeJ := .split 3 t_bn_p39_275 t_bn_p39_276

private theorem ok_bn_p39_277 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_277 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 32⟩, uShiftU := ⟨5, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨5, 32⟩, uShiftU := ⟨6, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_275 ok_bn_p39_276

private def t_bn_p39_278 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 0 .leafJointInward (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_278 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_278 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_279 : SlimCountTreeJ := .split 2 t_bn_p39_277 t_bn_p39_278

private theorem ok_bn_p39_279 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_279 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_277 ok_bn_p39_278

private def t_bn_p39_280 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 73462487140917991⟩), (false, ⟨false, 72296177486226742⟩), (false, ⟨false, 72150388779390335⟩), (false, ⟨false, 72113941602681233⟩), (false, ⟨false, 72104829808503957⟩), (true, ⟨false, 28426781249013456⟩), (true, ⟨false, 24873433592886774⟩), (true, ⟨false, 23096759764823433⟩), (true, ⟨false, 22208422850791762⟩), (true, ⟨false, 21764254393775927⟩), (true, ⟨false, 21708733336648947⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 21083124], [0, 0, 0, 20990611], [0, 0, 0, 20898098], [0, 0, 0, 20805585], [0, 0, 0, 20713073]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73501191117723728⟩), (false, ⟨false, 72344557457233913⟩), (false, ⟨false, 72326485056288759⟩), (false, ⟨false, 72317448855816182⟩), (true, ⟨false, 28271965341790507⟩), (true, ⟨false, 24737969674066693⟩), (true, ⟨false, 22970971840204786⟩), (true, ⟨false, 22087472923273833⟩), (true, ⟨false, 21866598194041094⟩), (true, ⟨false, 21756160829424725⟩), (true, ⟨false, 21728551488270632⟩), (true, ⟨false, 21714746817693586⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 15588117], [0, 0, 0, 15519859], [0, 0, 0, 15451600], [0, 0, 0, 15383342], [0, 0, 0, 15315084]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 1 (.split 4 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 73462487140917991⟩), (false, ⟨false, 72296177486226742⟩), (false, ⟨false, 72150388779390335⟩), (false, ⟨false, 72113941602681233⟩), (false, ⟨false, 72104829808503957⟩), (true, ⟨false, 28426781249013456⟩), (true, ⟨false, 24873433592886774⟩), (true, ⟨false, 23096759764823433⟩), (true, ⟨false, 22208422850791762⟩), (true, ⟨false, 21764254393775927⟩), (true, ⟨false, 21708733336648947⟩)], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73501191117723728⟩), (false, ⟨false, 72344557457233913⟩), (false, ⟨false, 72326485056288759⟩), (false, ⟨false, 72317448855816182⟩), (true, ⟨false, 28271965341790507⟩), (true, ⟨false, 24737969674066693⟩), (true, ⟨false, 22970971840204786⟩), (true, ⟨false, 22087472923273833⟩), (true, ⟨false, 21866598194041094⟩), (true, ⟨false, 21756160829424725⟩), (true, ⟨false, 21728551488270632⟩), (true, ⟨false, 21714746817693586⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_280 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_280 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_281 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 73462487140917991⟩), (false, ⟨false, 72296177486226742⟩), (false, ⟨false, 72150388779390335⟩), (false, ⟨false, 72113941602681233⟩), (false, ⟨false, 72104829808503957⟩), (true, ⟨false, 28426781249013456⟩), (true, ⟨false, 24873433592886774⟩), (true, ⟨false, 23096759764823433⟩), (true, ⟨false, 22208422850791762⟩), (true, ⟨false, 21764254393775927⟩), (true, ⟨false, 21708733336648947⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73501191117723728⟩), (false, ⟨false, 72344557457233913⟩), (false, ⟨false, 72326485056288759⟩), (false, ⟨false, 72317448855816182⟩), (true, ⟨false, 28271965341790507⟩), (true, ⟨false, 24737969674066693⟩), (true, ⟨false, 22970971840204786⟩), (true, ⟨false, 22087472923273833⟩), (true, ⟨false, 21866598194041094⟩), (true, ⟨false, 21756160829424725⟩), (true, ⟨false, 21728551488270632⟩), (true, ⟨false, 21714746817693586⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.split 4 (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 19611999], [0, 0, 0, 19519486], [0, 0, 0, 19426973], [0, 0, 0, 19334460], [0, 0, 0, 19241948]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p39_281 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_281 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_282 : SlimCountTreeJ := .split 3 t_bn_p39_280 t_bn_p39_281

private theorem ok_bn_p39_282 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_282 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_280 ok_bn_p39_281

private def t_bn_p39_283 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83426338934711623⟩), (false, ⟨false, 76309818748272463⟩), (false, ⟨false, 74530688701662673⟩), (false, ⟨false, 73641123678357778⟩), (false, ⟨false, 73529928050444666⟩), (false, ⟨false, 73516028596955527⟩), (true, ⟨false, 28466080745756637⟩), (true, ⟨false, 24907820652537057⟩), (true, ⟨false, 23128690605927267⟩), (true, ⟨false, 22906299350101043⟩), (true, ⟨false, 22850701536144487⟩), (true, ⟨false, 22836802082655348⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83426338934711623⟩), (false, ⟨false, 76309818748272463⟩), (false, ⟨false, 74530688701662673⟩), (false, ⟨false, 73641123678357778⟩), (false, ⟨false, 73529928050444666⟩), (false, ⟨false, 73516028596955527⟩), (true, ⟨false, 28466080745756637⟩), (true, ⟨false, 24907820652537057⟩), (true, ⟨false, 23128690605927267⟩), (true, ⟨false, 22906299350101043⟩), (true, ⟨false, 22850701536144487⟩), (true, ⟨false, 22836802082655348⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83426338934711623⟩), (false, ⟨false, 76309818748272463⟩), (false, ⟨false, 74530688701662673⟩), (false, ⟨false, 73641123678357778⟩), (false, ⟨false, 73529928050444666⟩), (false, ⟨false, 73516028596955527⟩), (true, ⟨false, 28466080745756637⟩), (true, ⟨false, 24907820652537057⟩), (true, ⟨false, 23128690605927267⟩), (true, ⟨false, 22906299350101043⟩), (true, ⟨false, 22850701536144487⟩), (true, ⟨false, 22836802082655348⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83426338934711623⟩), (false, ⟨false, 76309818748272463⟩), (false, ⟨false, 74530688701662673⟩), (false, ⟨false, 73641123678357778⟩), (false, ⟨false, 73529928050444666⟩), (false, ⟨false, 73516028596955527⟩), (true, ⟨false, 28466080745756637⟩), (true, ⟨false, 24907820652537057⟩), (true, ⟨false, 23128690605927267⟩), (true, ⟨false, 22906299350101043⟩), (true, ⟨false, 22850701536144487⟩), (true, ⟨false, 22836802082655348⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_283 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_283 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_284 : SlimCountTreeJ := .split 3 t_bn_p39_282 t_bn_p39_283

private theorem ok_bn_p39_284 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_284 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_282 ok_bn_p39_283

private def t_bn_p39_285 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 0 .leafJointInward (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_285 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_285 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_286 : SlimCountTreeJ := .split 2 t_bn_p39_284 t_bn_p39_285

private theorem ok_bn_p39_286 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_286 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_284 ok_bn_p39_285

private def t_bn_p39_287 : SlimCountTreeJ := .split 3 t_bn_p39_279 t_bn_p39_286

private theorem ok_bn_p39_287 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_287 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_279 ok_bn_p39_286

private def t_bn_p39_288 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66078979545785568⟩), (false, ⟨false, 60714055271455004⟩), (false, ⟨false, 60043439737163683⟩), (false, ⟨false, 59708131970018023⟩), (false, ⟨false, 59540478086445193⟩), (false, ⟨false, 59519521350998589⟩), (false, ⟨false, 59509042983275287⟩), (true, ⟨false, 21459697097322253⟩), (true, ⟨false, 10729848548661126⟩), (true, ⟨false, 10059233014369805⟩), (true, ⟨false, 9891579130796975⟩), (true, ⟨false, 9807752189010560⟩)], [(false, ⟨false, 59276390474918849⟩), (false, ⟨false, 59160064220740630⟩), (false, ⟨false, 59101901093651521⟩), (false, ⟨false, 59072819530106966⟩), (false, ⟨false, 59058278748334689⟩), (false, ⟨false, 59051008357448550⟩), (false, ⟨false, 59047373162005481⟩), (false, ⟨false, 58934653703305932⟩), (false, ⟨false, 58906473838631045⟩), (false, ⟨false, 58892383906293601⟩), (false, ⟨false, 58885338940124879⟩), (false, ⟨false, 58881816457040518⟩)], (.ownSingle 12)⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_288 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 32⟩, uShiftU := ⟨5, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_288 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_289 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66608375372092402⟩), (false, ⟨false, 61111102141185130⟩), (false, ⟨false, 60939312352719277⟩), (false, ⟨false, 60853417458486351⟩), (false, ⟨false, 60810470011369888⟩), (false, ⟨false, 60799733149590772⟩), (true, ⟨false, 21989092923629087⟩), (true, ⟨false, 10994546461814543⟩), (true, ⟨false, 10822756673348690⟩), (true, ⟨false, 10779809226232227⟩), (true, ⟨false, 10758335502673995⟩)], [(false, ⟨false, 60546913607385655⟩), (false, ⟨false, 60420503836283096⟩), (false, ⟨false, 60357298950731817⟩), (false, ⟨false, 60341497729343997⟩), (false, ⟨false, 60333597118650087⟩), (false, ⟨false, 60329646813303132⟩), (false, ⟨false, 60325811275128122⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67116381681310080⟩), (false, ⟨false, 64304244277204234⟩), (false, ⟨false, 62898175575151311⟩), (false, ⟨false, 62195141224124849⟩), (false, ⟨false, 62107261930246541⟩), (false, ⟨false, 62063322283307387⟩), (false, ⟨false, 62041352459837810⟩), (false, ⟨false, 62030367548103021⟩), (true, ⟨false, 22497099232846765⟩), (true, ⟨false, 16872824424635073⟩), (true, ⟨false, 14060687020529227⟩), (true, ⟨false, 12654618318476304⟩), (true, ⟨false, 11951583967449843⟩), (true, ⟨false, 11775825379693227⟩), (true, ⟨false, 11687946085814919⟩), (true, ⟨false, 11665976262345342⟩)], [(false, ⟨false, 61894343445762085⟩), (false, ⟨false, 61826331394591617⟩), (false, ⟨false, 61792325369006383⟩), (false, ⟨false, 61775322356213766⟩), (false, ⟨false, 61766820849817458⟩), (false, ⟨false, 61762570096619304⟩), (false, ⟨false, 61729087112931499⟩), (false, ⟨false, 61720716367009547⟩), (false, ⟨false, 61716530994048571⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67602998473438600⟩), (false, ⟨false, 64730033970316689⟩), (false, ⟨false, 63293551718755733⟩), (false, ⟨false, 63203771578033173⟩), (true, ⟨false, 22983716024975285⟩), (true, ⟨false, 17237787018731463⟩), (true, ⟨false, 14364822515609552⟩), (true, ⟨false, 12928340264048597⟩), (true, ⟨false, 12569219701158358⟩), (true, ⟨false, 12546774665977718⟩)], [(false, ⟨false, 63131175917370790⟩), (false, ⟨false, 63094878087039599⟩), (false, ⟨false, 63076729171874003⟩), (false, ⟨false, 63067654714291205⟩), (false, ⟨false, 63063117485499806⟩), (false, ⟨false, 63045105927846450⟩), (false, ⟨false, 63036100149019772⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68068225748477963⟩), (false, ⟨false, 65137107835976132⟩), (false, ⟨false, 64404328357850674⟩), (false, ⟨false, 64358529640467832⟩), (false, ⟨false, 64335630281776411⟩), (false, ⟨false, 64324180602430701⟩), (true, ⟨false, 23448943300014648⟩), (true, ⟨false, 17586707475010986⟩), (true, ⟨false, 14655589562509155⟩), (true, ⟨false, 13922810084383697⟩), (true, ⟨false, 13556420345320968⟩), (true, ⟨false, 13373225475789603⟩)], [(false, ⟨false, 64304937537827217⟩), (false, ⟨false, 64295316005525475⟩), (false, ⟨false, 64290505239374604⟩), (false, ⟨false, 64285702694747916⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_289 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨5, 32⟩, uShiftU := ⟨6, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_289 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_290 : SlimCountTreeJ := .split 3 t_bn_p39_288 t_bn_p39_289

private theorem ok_bn_p39_290 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_290 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 32⟩, uShiftU := ⟨5, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨5, 32⟩, uShiftU := ⟨6, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_288 ok_bn_p39_289

private def t_bn_p39_291 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49889476089589123⟩), (false, ⟨false, 39817832194282332⟩), (false, ⟨false, 39660462758418163⟩), (false, ⟨false, 39640791578935141⟩), (true, ⟨false, 38707992206132366⟩), (true, ⟨false, 28636348310825575⟩), (true, ⟨false, 27377392823912226⟩), (true, ⟨false, 26747915080455551⟩), (true, ⟨false, 26590545644591382⟩), (true, ⟨false, 26511860926659298⟩), (true, ⟨false, 26492189747176277⟩), (true, ⟨false, 26482354157434766⟩)], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50397482398806801⟩), (false, ⟨false, 45234658873848986⟩), (false, ⟨false, 42653247111370078⟩), (false, ⟨false, 41362541230130624⟩), (false, ⟨false, 41039864759820760⟩), (false, ⟨false, 40878526524665828⟩), (false, ⟨false, 40858359245271461⟩), (true, ⟨false, 39215998515350044⟩), (true, ⟨false, 28890351465434414⟩), (true, ⟨false, 27599645584194960⟩), (true, ⟨false, 27518976466617494⟩), (true, ⟨false, 27498809187223127⟩)], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50884099190935321⟩), (false, ⟨false, 45599621467945376⟩), (false, ⟨false, 42957382606450403⟩), (false, ⟨false, 42296822891076660⟩), (false, ⟨false, 42131682962233224⟩), (false, ⟨false, 42049112997811506⟩), (false, ⟨false, 42007828015600647⟩), (false, ⟨false, 41997506770047932⟩), (true, ⟨false, 39702615307478564⟩), (true, ⟨false, 29133659861498674⟩), (true, ⟨false, 28473100146124930⟩)], [], (.ownSingle 10)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51349326465974684⟩), (false, ⟨false, 45948541924224898⟩), (false, ⟨false, 43248149653350005⟩), (false, ⟨false, 43079375136420324⟩), (true, ⟨false, 40167842582517927⟩), (true, ⟨false, 34767058040768141⟩), (true, ⟨false, 32066665769893248⟩), (true, ⟨false, 30716469634455802⟩), (true, ⟨false, 30041371566737079⟩), (true, ⟨false, 29703822532877717⟩), (true, ⟨false, 29535048015948036⟩), (true, ⟨false, 29450660757483196⟩), (true, ⟨false, 29408467128250776⟩)], [], (.ownSingle 10)⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p39_291 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_291 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_292 : SlimCountTreeJ := .split 2 t_bn_p39_290 t_bn_p39_291

private theorem ok_bn_p39_292 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_292 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_290 ok_bn_p39_291

private def t_bn_p39_293 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 73540585387781706⟩), (false, ⟨false, 72393800294806386⟩), (false, ⟨false, 72107104021562556⟩), (false, ⟨false, 71963755884940641⟩), (false, ⟨false, 71892081816629683⟩), (false, ⟨false, 71856244782474204⟩), (false, ⟨false, 71838326265396465⟩), (false, ⟨false, 71829367006857595⟩), (true, ⟨false, 27850560195800367⟩), (true, ⟨false, 24369240171325321⟩), (true, ⟨false, 22628580159087798⟩), (true, ⟨false, 21758250152969036⟩), (true, ⟨false, 21323085149909655⟩), (true, ⟨false, 21214293899144810⟩), (true, ⟨false, 21200694992799204⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69033642914482566⟩), (false, ⟨false, 67896882558832513⟩), (false, ⟨false, 67328502381007487⟩), (false, ⟨false, 67044312292094974⟩), (true, ⟨false, 25711984899183409⟩), (true, ⟨false, 19283988674387556⟩), (true, ⟨false, 17676989618188593⟩), (true, ⟨false, 17576552177176157⟩), (true, ⟨false, 17551442816923048⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 68512063506428170⟩), (false, ⟨false, 65525465874182563⟩), (false, ⟨false, 65478800286178725⟩), (false, ⟨false, 65467133889177765⟩), (true, ⟨false, 23892781057964855⟩), (true, ⟨false, 17919585793473641⟩), (true, ⟨false, 14932988161228034⟩), (true, ⟨false, 14186338753166632⟩), (true, ⟨false, 14174672356165672⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.split 4 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 73540585387781706⟩), (false, ⟨false, 72967192841294046⟩), (false, ⟨false, 72680496568050216⟩), (false, ⟨false, 72537148431428301⟩), (false, ⟨false, 72501311397272822⟩), (false, ⟨false, 72483392880195082⟩), (false, ⟨false, 72474433621656212⟩), (true, ⟨false, 28114388261558598⟩), (true, ⟨false, 24600089728863773⟩), (true, ⟨false, 22842940462516360⟩), (true, ⟨false, 21964365829342654⟩), (true, ⟨false, 21744722171049227⟩), (true, ⟨false, 21689811256475870⟩), (true, ⟨false, 21676083527832531⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupled 12 ⟨[0, 0, 3611352], [0, 0, 3595341], [0, 0, 3579329], [0, 0, 3563318], [0, 0, 3547307]⟩)⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_293 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_293 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_294 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 73540585387781706⟩), (false, ⟨false, 72967192841294046⟩), (false, ⟨false, 72680496568050216⟩), (false, ⟨false, 72537148431428301⟩), (false, ⟨false, 72501311397272822⟩), (false, ⟨false, 72483392880195082⟩), (false, ⟨false, 72474433621656212⟩), (true, ⟨false, 28114388261558598⟩), (true, ⟨false, 24600089728863773⟩), (true, ⟨false, 22842940462516360⟩), (true, ⟨false, 21964365829342654⟩), (true, ⟨false, 21744722171049227⟩), (true, ⟨false, 21689811256475870⟩), (true, ⟨false, 21676083527832531⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupled 11 ⟨[0, 0, 5024039], [0, 0, 5001362], [0, 0, 4978685], [0, 0, 4956009], [0, 0, 4933332]⟩)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83583078089375362⟩), (false, ⟨false, 76544927480268072⟩), (false, ⟨false, 74785389827991249⟩), (false, ⟨false, 73905621001852838⟩), (false, ⟨false, 73795649898585536⟩), (false, ⟨false, 73781903510677123⟩), (true, ⟨false, 28152602436429159⟩), (true, ⟨false, 24633527131875514⟩), (true, ⟨false, 22873989479598691⟩), (true, ⟨false, 22764018376331389⟩), (true, ⟨false, 22736525600514563⟩), (true, ⟨false, 22722779212606150⟩)], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p39_294 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_294 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_295 : SlimCountTreeJ := .split 3 t_bn_p39_293 t_bn_p39_294

private theorem ok_bn_p39_295 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_295 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_293 ok_bn_p39_294

private def t_bn_p39_296 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83583078089375362⟩), (false, ⟨false, 76544927480268072⟩), (false, ⟨false, 74785389827991249⟩), (false, ⟨false, 73905621001852838⟩), (false, ⟨false, 73795649898585536⟩), (false, ⟨false, 73781903510677123⟩), (true, ⟨false, 28152602436429159⟩), (true, ⟨false, 24633527131875514⟩), (true, ⟨false, 22873989479598691⟩), (true, ⟨false, 22764018376331389⟩), (true, ⟨false, 22736525600514563⟩), (true, ⟨false, 22722779212606150⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83583078089375362⟩), (false, ⟨false, 76544927480268072⟩), (false, ⟨false, 74785389827991249⟩), (false, ⟨false, 73905621001852838⟩), (false, ⟨false, 73795649898585536⟩), (false, ⟨false, 73781903510677123⟩), (true, ⟨false, 28152602436429159⟩), (true, ⟨false, 24633527131875514⟩), (true, ⟨false, 22873989479598691⟩), (true, ⟨false, 22764018376331389⟩), (true, ⟨false, 22736525600514563⟩), (true, ⟨false, 22722779212606150⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83583078089375362⟩), (false, ⟨false, 76544927480268072⟩), (false, ⟨false, 74785389827991249⟩), (false, ⟨false, 73905621001852838⟩), (false, ⟨false, 73795649898585536⟩), (false, ⟨false, 73781903510677123⟩), (true, ⟨false, 28152602436429159⟩), (true, ⟨false, 24633527131875514⟩), (true, ⟨false, 22873989479598691⟩), (true, ⟨false, 22764018376331389⟩), (true, ⟨false, 22736525600514563⟩), (true, ⟨false, 22722779212606150⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83583078089375362⟩), (false, ⟨false, 76544927480268072⟩), (false, ⟨false, 74785389827991249⟩), (false, ⟨false, 73905621001852838⟩), (false, ⟨false, 73795649898585536⟩), (false, ⟨false, 73781903510677123⟩), (true, ⟨false, 28152602436429159⟩), (true, ⟨false, 24633527131875514⟩), (true, ⟨false, 22873989479598691⟩), (true, ⟨false, 22764018376331389⟩), (true, ⟨false, 22736525600514563⟩), (true, ⟨false, 22722779212606150⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_296 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_296 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_297 : SlimCountTreeJ := .split 3 t_bn_p39_295 t_bn_p39_296

private theorem ok_bn_p39_297 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_297 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_295 ok_bn_p39_296

private def t_bn_p39_298 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51793164223924891⟩), (false, ⟨false, 46281420242687553⟩), (false, ⟨false, 44903484247378218⟩), (false, ⟨false, 44214516249723551⟩), (false, ⟨false, 44128395250016717⟩), (false, ⟨false, 44106865000090008⟩), (false, ⟨false, 44096099875126654⟩), (true, ⟨false, 40611680340468134⟩), (true, ⟨false, 35099936359230796⟩), (true, ⟨false, 32344064368612127⟩), (true, ⟨false, 30966128373302793⟩), (true, ⟨false, 30621644374475459⟩), (true, ⟨false, 30449402375061792⟩), (true, ⟨false, 30363281375354959⟩), (true, ⟨false, 30320220875501542⟩), (true, ⟨false, 30298690625574834⟩), (true, ⟨false, 30287925500611480⟩)], [], (.ownSingle 10)⟩, [], [4], 4, true⟩)) (.split 1 (.split 4 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 52874063807999076⟩), (false, ⟨false, 52084886872008953⟩), (false, ⟨false, 51690298404013892⟩), (false, ⟨false, 51493004170016361⟩), (false, ⟨false, 51394357053017596⟩), (false, ⟨false, 51345033494518213⟩), (true, ⟨false, 43737653504025831⟩), (true, ⟨false, 40449988010619713⟩), (true, ⟨false, 38806155263916654⟩), (true, ⟨false, 37984238890565124⟩), (true, ⟨false, 37573280703889359⟩), (true, ⟨false, 37367801610551477⟩), (true, ⟨false, 37265062063882536⟩), (true, ⟨false, 37252219620548918⟩)], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.ownSingle 10)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_298 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_298 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_299 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], .fast⟩, [], [4], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51907392379909780⟩), (false, ⟨false, 46179050253488117⟩), (false, ⟨false, 44746964721882701⟩), (false, ⟨false, 44388943338981347⟩), (false, ⟨false, 44209932647530670⟩), (false, ⟨false, 44187556311099335⟩), (false, ⟨false, 44176368142883667⟩), (true, ⟨false, 40844966958016544⟩), (true, ⟨false, 35116624831594881⟩), (true, ⟨false, 32252453768384050⟩), (true, ⟨false, 30820368236778634⟩), (true, ⟨false, 30641357545327957⟩), (true, ⟨false, 30551852199602618⟩), (true, ⟨false, 30507099526739949⟩), (true, ⟨false, 30484723190308614⟩), (true, ⟨false, 30473535022092947⟩)], [], .fast⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.ownSingle 10)⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p39_299 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨26, 128⟩, uShiftU := ⟨27, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_299 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_300 : SlimCountTreeJ :=
  (.split 1 (.split 4 (.split 0 (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], .fast⟩, [], [4], 4, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52146274978094287⟩), (false, ⟨false, 46358212202126497⟩), (false, ⟨false, 44911196508134549⟩), (false, ⟨false, 44730319546385555⟩), (false, ⟨false, 44707709926166930⟩), (true, ⟨false, 41083849556201051⟩), (true, ⟨false, 35295786780233261⟩), (true, ⟨false, 32401755392249366⟩), (true, ⟨false, 30954739698257419⟩), (true, ⟨false, 30943434888148106⟩)], [], .fast⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 41317361337893337⟩), (true, ⟨false, 35470920616502476⟩), (true, ⟨false, 32547700255807045⟩), (true, ⟨false, 31086090075459330⟩), (true, ⟨false, 31040414757323463⟩), (true, ⟨false, 31028995927789496⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 57414706262595754⟩), (false, ⟨false, 48239284571218623⟩), (false, ⟨false, 45945429148374340⟩), (false, ⟨false, 45371965292663269⟩), (false, ⟨false, 45228599328735501⟩), (true, ⟨false, 36282441835084156⟩), (true, ⟨false, 27107020143707025⟩), (true, ⟨false, 24813164720862742⟩), (true, ⟨false, 24239700865151671⟩), (true, ⟨false, 23952968937296135⟩), (true, ⟨false, 23809602973368367⟩), (true, ⟨false, 23737919991404483⟩), (true, ⟨false, 23702078500422541⟩), (true, ⟨false, 23693118127677055⟩)], [], (.ownSingle 10)⟩, [], [4], 1, true⟩)))))) (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_bn_p39_300 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨27, 128⟩, uShiftU := ⟨28, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_300 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_301 : SlimCountTreeJ := .split 3 t_bn_p39_299 t_bn_p39_300

private theorem ok_bn_p39_301 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_301 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨26, 128⟩, uShiftU := ⟨27, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨27, 128⟩, uShiftU := ⟨28, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_299 ok_bn_p39_300

private def t_bn_p39_302 : SlimCountTreeJ := .split 3 t_bn_p39_298 t_bn_p39_301

private theorem ok_bn_p39_302 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_302 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_298 ok_bn_p39_301

private def t_bn_p39_303 : SlimCountTreeJ :=
  (.split 1 (.split 4 (.split 0 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward)) (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 41545502303093403⟩), (true, ⟨false, 35642026340402525⟩), (true, ⟨false, 32690288359057086⟩), (true, ⟨false, 31952353863720726⟩), (true, ⟨false, 31583386616052546⟩), (true, ⟨false, 31491144804135501⟩), (true, ⟨false, 31479614577645870⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 57642847227795820⟩), (false, ⟨false, 48353355053818656⟩), (false, ⟨false, 46030982010324365⟩), (false, ⟨false, 45885833695105971⟩), (false, ⟨false, 45813259537496774⟩), (false, ⟨false, 45776972458692176⟩), (false, ⟨false, 45758828919289877⟩), (false, ⟨false, 45749757149588727⟩), (true, ⟨false, 36510582800284222⟩), (true, ⟨false, 27221090626307058⟩), (true, ⟨false, 24898717582812767⟩), (true, ⟨false, 24318124321939194⟩), (true, ⟨false, 24172976006720800⟩), (true, ⟨false, 24154832467318500⟩)], [], (.ownSingle 10)⟩, [], [4], 1, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 50654657369525086⟩), (false, ⟨false, 50605598318828375⟩), (false, ⟨false, 50581068793480020⟩), (false, ⟨false, 50568804030805842⟩), (true, ⟨false, 43174042575990873⟩), (true, ⟨false, 36693908381798619⟩), (true, ⟨false, 36288899994661603⟩), (true, ⟨false, 36187647897877349⟩), (true, ⟨false, 36174991385779317⟩)], [], .fast⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 41768272451801247⟩), (true, ⟨false, 35809103951933408⟩), (true, ⟨false, 32829519701999489⟩), (true, ⟨false, 32084623639516009⟩), (true, ⟨false, 31991511631705574⟩), (true, ⟨false, 31944955627800356⟩), (true, ⟨false, 31921677625847747⟩), (true, ⟨false, 31910038624871443⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 57865617376503664⟩), (false, ⟨false, 48464740128172578⟩), (false, ⟨false, 47289630472131192⟩), (false, ⟨false, 46702075644110499⟩), (false, ⟨false, 46408298230100152⟩), (false, ⟨false, 46334853876597565⟩), (false, ⟨false, 46298131699846272⟩), (false, ⟨false, 46279770611470625⟩), (true, ⟨false, 36733352948992066⟩), (true, ⟨false, 27332475700660980⟩), (true, ⟨false, 24982256388578208⟩), (true, ⟨false, 24688478974567861⟩), (true, ⟨false, 24615034621065274⟩), (true, ⟨false, 24605854076877450⟩)], [], (.ownSingle 10)⟩, [], [4], 1, true⟩)))))) (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_bn_p39_303 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨28, 128⟩, uShiftU := ⟨29, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_303 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_304 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 4 (.leaf ⟨⟨[(true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36550846476493869⟩), (true, ⟨false, 36448295188955295⟩), (true, ⟨false, 36397019545186008⟩), (true, ⟨false, 36371381723301364⟩), (true, ⟨false, 36358562812359042⟩)], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 51271320029791958⟩), (false, ⟨false, 50966133601043196⟩), (false, ⟨false, 50813540386668815⟩), (false, ⟨false, 50737243779481624⟩), (false, ⟨false, 50699095475888029⟩), (false, ⟨false, 50689558399989630⟩), (true, ⟨false, 38035911711033750⟩), (true, ⟨false, 32896010531855075⟩), (true, ⟨false, 30326059942265737⟩), (true, ⟨false, 29041084647471068⟩), (true, ⟨false, 28398597000073734⟩), (true, ⟨false, 28077353176375067⟩), (true, ⟨false, 27997042220450400⟩), (true, ⟨false, 27976964481469233⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward) (.split 1 (.slim (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13633450], [0, 0, 0, 13599589], [0, 0, 0, 13565729], [0, 0, 0, 13531869], [0, 0, 0, 13498008]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 51271320029791958⟩), (false, ⟨false, 50966133601043196⟩), (false, ⟨false, 50813540386668815⟩), (false, ⟨false, 50737243779481624⟩), (false, ⟨false, 50699095475888029⟩), (false, ⟨false, 50689558399989630⟩), (true, ⟨false, 38035911711033750⟩), (true, ⟨false, 32896010531855075⟩), (true, ⟨false, 30326059942265737⟩), (true, ⟨false, 29041084647471068⟩), (true, ⟨false, 28398597000073734⟩), (true, ⟨false, 28077353176375067⟩), (true, ⟨false, 27997042220450400⟩), (true, ⟨false, 27976964481469233⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward))

private theorem ok_bn_p39_304 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_304 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_305 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 43392343683045283⟩), (true, ⟨false, 36857634212089427⟩), (true, ⟨false, 36449214870154686⟩), (true, ⟨false, 36347110034671000⟩), (true, ⟨false, 36334346930235539⟩)], [], .fast⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 51271320029791958⟩), (false, ⟨false, 51118726815417577⟩), (false, ⟨false, 51080578511823981⟩), (false, ⟨false, 51061504360027183⟩), (true, ⟨false, 37806041166250237⟩), (true, ⟨false, 32667907324493142⟩), (true, ⟨false, 30098840403614595⟩), (true, ⟨false, 28814306943175321⟩), (true, ⟨false, 28172040212955684⟩), (true, ⟨false, 28131898542316956⟩), (true, ⟨false, 28121863124657274⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13999964], [0, 0, 0, 13966380], [0, 0, 0, 13932797], [0, 0, 0, 13899213], [0, 0, 0, 13865630]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 41985671784016871⟩), (true, ⟨false, 35972153451095126⟩), (true, ⟨false, 32965394284634254⟩), (true, ⟨false, 32589549388826645⟩), (true, ⟨false, 32401626940922840⟩), (true, ⟨false, 32354646328946889⟩), (true, ⟨false, 32331156022958913⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58083016708719288⟩), (false, ⟨false, 48573439794280390⟩), (false, ⟨false, 47384742679975527⟩), (false, ⟨false, 46790394122823096⟩), (true, ⟨false, 36950752281207690⟩), (true, ⟨false, 27441175366768792⟩), (true, ⟨false, 25063781138159067⟩), (true, ⟨false, 25045207745748053⟩)], [], (.ownSingle 10)⟩, [], [4], 1, true⟩))) (.split 1 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36741351455085470⟩), (true, ⟨false, 36638783846370398⟩), (true, ⟨false, 36587500042012862⟩), (true, ⟨false, 36561858139834094⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13802692], [0, 0, 0, 13769108], [0, 0, 0, 13735525], [0, 0, 0, 13701941], [0, 0, 0, 13668357]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 52492065744787005⟩), (false, ⟨false, 51881692887289481⟩), (false, ⟨false, 51576506458540719⟩), (false, ⟨false, 51423913244166338⟩), (false, ⟨false, 51347616636979148⟩), (false, ⟨false, 51328542485182350⟩), (true, ⟨false, 37924511113485154⟩), (true, ⟨false, 32756759784919330⟩), (true, ⟨false, 30172884120636418⟩), (true, ⟨false, 28880946288494962⟩), (true, ⟨false, 28557961830459598⟩), (true, ⟨false, 28396469601441916⟩), (true, ⟨false, 28356096544187495⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13863883], [0, 0, 0, 13830299], [0, 0, 0, 13796716], [0, 0, 0, 13763132], [0, 0, 0, 13729548]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32645650999434511⟩), (true, ⟨false, 32551330149773584⟩), (true, ⟨false, 32527749937358352⟩), (true, ⟨false, 32515959831150736⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58175080890229633⟩), (false, ⟨false, 48619471885035562⟩), (false, ⟨false, 47425020759386303⟩), (false, ⟨false, 47126407977973988⟩), (false, ⟨false, 47051754782620909⟩), (false, ⟨false, 47014428184944369⟩), (false, ⟨false, 47005096535525234⟩), (true, ⟨false, 37042816462718035⟩), (true, ⟨false, 27487207457523964⟩), (true, ⟨false, 26292756331874705⟩), (true, ⟨false, 25695530769050075⟩), (true, ⟨false, 25396917987637760⟩), (true, ⟨false, 25247611596931603⟩), (true, ⟨false, 25238279947512468⟩)], [], (.ownSingle 10)⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_305 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_305 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_306 : SlimCountTreeJ := .split 0 t_bn_p39_304 t_bn_p39_305

private theorem ok_bn_p39_306 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_306 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_304 ok_bn_p39_305

private def t_bn_p39_307 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_307 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ } t_bn_p39_307 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_308 : SlimCountTreeJ := .split 4 t_bn_p39_306 t_bn_p39_307

private theorem ok_bn_p39_308 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_308 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_306 ok_bn_p39_307

private def t_bn_p39_309 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_309 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨188513, 1000000⟩, lamU := ⟨203014, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_309 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_310 : SlimCountTreeJ := .split 1 t_bn_p39_308 t_bn_p39_309

private theorem ok_bn_p39_310 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_310 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨188513, 1000000⟩, lamU := ⟨203014, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_308 ok_bn_p39_309

private def t_bn_p39_311 : SlimCountTreeJ := .split 3 t_bn_p39_303 t_bn_p39_310

private theorem ok_bn_p39_311 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_311 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨28, 128⟩, uShiftU := ⟨29, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_303 ok_bn_p39_310

private def t_bn_p39_312 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13498008], [0, 0, 0, 13464148], [0, 0, 0, 13430288], [0, 0, 0, 13396427], [0, 0, 0, 13362567]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 51271320029791958⟩), (false, ⟨false, 50966133601043196⟩), (false, ⟨false, 50813540386668815⟩), (false, ⟨false, 50737243779481624⟩), (false, ⟨false, 50699095475888029⟩), (false, ⟨false, 50689558399989630⟩), (true, ⟨false, 38035911711033750⟩), (true, ⟨false, 32896010531855075⟩), (true, ⟨false, 30326059942265737⟩), (true, ⟨false, 29041084647471068⟩), (true, ⟨false, 28398597000073734⟩), (true, ⟨false, 28077353176375067⟩), (true, ⟨false, 27997042220450400⟩), (true, ⟨false, 27976964481469233⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13789640], [0, 0, 0, 13755780], [0, 0, 0, 13721919], [0, 0, 0, 13688059], [0, 0, 0, 13654199]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13362567], [0, 0, 0, 13328707], [0, 0, 0, 13294846], [0, 0, 0, 13260986], [0, 0, 0, 13227126]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 51271320029791958⟩), (false, ⟨false, 50966133601043196⟩), (false, ⟨false, 50813540386668815⟩), (false, ⟨false, 50737243779481624⟩), (false, ⟨false, 50699095475888029⟩), (false, ⟨false, 50689558399989630⟩), (true, ⟨false, 38035911711033750⟩), (true, ⟨false, 32896010531855075⟩), (true, ⟨false, 30326059942265737⟩), (true, ⟨false, 29041084647471068⟩), (true, ⟨false, 28398597000073734⟩), (true, ⟨false, 28077353176375067⟩), (true, ⟨false, 27997042220450400⟩), (true, ⟨false, 27976964481469233⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13654199], [0, 0, 0, 13620338], [0, 0, 0, 13586478], [0, 0, 0, 13552618], [0, 0, 0, 13518757]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p39_312 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_312 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_313 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13420736], [0, 0, 0, 13387152], [0, 0, 0, 13353569], [0, 0, 0, 13319985], [0, 0, 0, 13286401]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 52492065744787005⟩), (false, ⟨false, 51881692887289481⟩), (false, ⟨false, 51576506458540719⟩), (false, ⟨false, 51423913244166338⟩), (false, ⟨false, 51347616636979148⟩), (false, ⟨false, 51328542485182350⟩), (true, ⟨false, 37924511113485154⟩), (true, ⟨false, 32756759784919330⟩), (true, ⟨false, 30172884120636418⟩), (true, ⟨false, 28880946288494962⟩), (true, ⟨false, 28557961830459598⟩), (true, ⟨false, 28396469601441916⟩), (true, ⟨false, 28356096544187495⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18466942], [0, 0, 0, 18421770], [0, 0, 0, 18376598], [0, 0, 0, 18331426], [0, 0, 0, 18286255]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32645650999434511⟩), (true, ⟨false, 32551330149773584⟩), (true, ⟨false, 32527749937358352⟩), (true, ⟨false, 32515959831150736⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58175080890229633⟩), (false, ⟨false, 48619471885035562⟩), (false, ⟨false, 47425020759386303⟩), (false, ⟨false, 47126407977973988⟩), (false, ⟨false, 47051754782620909⟩), (false, ⟨false, 47014428184944369⟩), (false, ⟨false, 47005096535525234⟩), (true, ⟨false, 37042816462718035⟩), (true, ⟨false, 27487207457523964⟩), (true, ⟨false, 26292756331874705⟩), (true, ⟨false, 25695530769050075⟩), (true, ⟨false, 25396917987637760⟩), (true, ⟨false, 25247611596931603⟩), (true, ⟨false, 25238279947512468⟩)], [], (.ownSingle 10)⟩, [], [4], 1, true⟩))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13286401], [0, 0, 0, 13252818], [0, 0, 0, 13219234], [0, 0, 0, 13185650], [0, 0, 0, 13152067]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 52492065744787005⟩), (false, ⟨false, 51881692887289481⟩), (false, ⟨false, 51576506458540719⟩), (false, ⟨false, 51423913244166338⟩), (false, ⟨false, 51347616636979148⟩), (false, ⟨false, 51328542485182350⟩), (true, ⟨false, 37924511113485154⟩), (true, ⟨false, 32756759784919330⟩), (true, ⟨false, 30172884120636418⟩), (true, ⟨false, 28880946288494962⟩), (true, ⟨false, 28557961830459598⟩), (true, ⟨false, 28396469601441916⟩), (true, ⟨false, 28356096544187495⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18286255], [0, 0, 0, 18241083], [0, 0, 0, 18195911], [0, 0, 0, 18150740], [0, 0, 0, 18105568]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32645650999434511⟩), (true, ⟨false, 32551330149773584⟩), (true, ⟨false, 32527749937358352⟩), (true, ⟨false, 32515959831150736⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58175080890229633⟩), (false, ⟨false, 48619471885035562⟩), (false, ⟨false, 47425020759386303⟩), (false, ⟨false, 47126407977973988⟩), (false, ⟨false, 47051754782620909⟩), (false, ⟨false, 47014428184944369⟩), (false, ⟨false, 47005096535525234⟩), (true, ⟨false, 37042816462718035⟩), (true, ⟨false, 27487207457523964⟩), (true, ⟨false, 26292756331874705⟩), (true, ⟨false, 25695530769050075⟩), (true, ⟨false, 25396917987637760⟩), (true, ⟨false, 25247611596931603⟩), (true, ⟨false, 25238279947512468⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_313 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_313 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_314 : SlimCountTreeJ := .split 0 t_bn_p39_312 t_bn_p39_313

private theorem ok_bn_p39_314 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_314 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_312 ok_bn_p39_313

private def t_bn_p39_315 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_315 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ } t_bn_p39_315 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_316 : SlimCountTreeJ := .split 4 t_bn_p39_314 t_bn_p39_315

private theorem ok_bn_p39_316 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_316 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_314 ok_bn_p39_315

private def t_bn_p39_317 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_317 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨188513, 1000000⟩, lamU := ⟨203014, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_317 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_318 : SlimCountTreeJ := .split 1 t_bn_p39_316 t_bn_p39_317

private theorem ok_bn_p39_318 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_318 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨188513, 1000000⟩, lamU := ⟨203014, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_316 ok_bn_p39_317

private def t_bn_p39_319 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13227126], [0, 0, 0, 13193265], [0, 0, 0, 13159405], [0, 0, 0, 13125544], [0, 0, 0, 13091684]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 51271320029791958⟩), (false, ⟨false, 50966133601043196⟩), (false, ⟨false, 50813540386668815⟩), (false, ⟨false, 50737243779481624⟩), (false, ⟨false, 50699095475888029⟩), (false, ⟨false, 50689558399989630⟩), (true, ⟨false, 38035911711033750⟩), (true, ⟨false, 32896010531855075⟩), (true, ⟨false, 30326059942265737⟩), (true, ⟨false, 29041084647471068⟩), (true, ⟨false, 28398597000073734⟩), (true, ⟨false, 28077353176375067⟩), (true, ⟨false, 27997042220450400⟩), (true, ⟨false, 27976964481469233⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13518757], [0, 0, 0, 13484897], [0, 0, 0, 13451037], [0, 0, 0, 13417176], [0, 0, 0, 13383316]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13091684], [0, 0, 0, 13057824], [0, 0, 0, 13023963], [0, 0, 0, 12990103], [0, 0, 0, 12956243]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 51271320029791958⟩), (false, ⟨false, 50966133601043196⟩), (false, ⟨false, 50813540386668815⟩), (false, ⟨false, 50737243779481624⟩), (false, ⟨false, 50699095475888029⟩), (false, ⟨false, 50689558399989630⟩), (true, ⟨false, 38035911711033750⟩), (true, ⟨false, 32896010531855075⟩), (true, ⟨false, 30326059942265737⟩), (true, ⟨false, 29041084647471068⟩), (true, ⟨false, 28398597000073734⟩), (true, ⟨false, 28077353176375067⟩), (true, ⟨false, 27997042220450400⟩), (true, ⟨false, 27976964481469233⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13383316], [0, 0, 0, 13349456], [0, 0, 0, 13315595], [0, 0, 0, 13281735], [0, 0, 0, 13247874]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_319 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_319 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_320 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13152067], [0, 0, 0, 13118483], [0, 0, 0, 13084899], [0, 0, 0, 13051316], [0, 0, 0, 13017732]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 52492065744787005⟩), (false, ⟨false, 51881692887289481⟩), (false, ⟨false, 51576506458540719⟩), (false, ⟨false, 51423913244166338⟩), (false, ⟨false, 51347616636979148⟩), (false, ⟨false, 51328542485182350⟩), (true, ⟨false, 37924511113485154⟩), (true, ⟨false, 32756759784919330⟩), (true, ⟨false, 30172884120636418⟩), (true, ⟨false, 28880946288494962⟩), (true, ⟨false, 28557961830459598⟩), (true, ⟨false, 28396469601441916⟩), (true, ⟨false, 28356096544187495⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18105568], [0, 0, 0, 18060396], [0, 0, 0, 18015224], [0, 0, 0, 17970053], [0, 0, 0, 17924881]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32645650999434511⟩), (true, ⟨false, 32551330149773584⟩), (true, ⟨false, 32527749937358352⟩), (true, ⟨false, 32515959831150736⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58175080890229633⟩), (false, ⟨false, 48619471885035562⟩), (false, ⟨false, 47425020759386303⟩), (false, ⟨false, 47126407977973988⟩), (false, ⟨false, 47051754782620909⟩), (false, ⟨false, 47014428184944369⟩), (false, ⟨false, 47005096535525234⟩), (true, ⟨false, 37042816462718035⟩), (true, ⟨false, 27487207457523964⟩), (true, ⟨false, 26292756331874705⟩), (true, ⟨false, 25695530769050075⟩), (true, ⟨false, 25396917987637760⟩), (true, ⟨false, 25247611596931603⟩), (true, ⟨false, 25238279947512468⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13017732], [0, 0, 0, 12984148], [0, 0, 0, 12950565], [0, 0, 0, 12916981], [0, 0, 0, 12883397]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 52492065744787005⟩), (false, ⟨false, 51881692887289481⟩), (false, ⟨false, 51576506458540719⟩), (false, ⟨false, 51423913244166338⟩), (false, ⟨false, 51347616636979148⟩), (false, ⟨false, 51328542485182350⟩), (true, ⟨false, 37924511113485154⟩), (true, ⟨false, 32756759784919330⟩), (true, ⟨false, 30172884120636418⟩), (true, ⟨false, 28880946288494962⟩), (true, ⟨false, 28557961830459598⟩), (true, ⟨false, 28396469601441916⟩), (true, ⟨false, 28356096544187495⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17924881], [0, 0, 0, 17879709], [0, 0, 0, 17834538], [0, 0, 0, 17789366], [0, 0, 0, 17744194]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13303823], [0, 0, 0, 13270239], [0, 0, 0, 13236656], [0, 0, 0, 13203072], [0, 0, 0, 13169488]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩))))

private theorem ok_bn_p39_320 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_320 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_321 : SlimCountTreeJ := .split 0 t_bn_p39_319 t_bn_p39_320

private theorem ok_bn_p39_321 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_321 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_319 ok_bn_p39_320

private def t_bn_p39_322 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_322 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ } t_bn_p39_322 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_323 : SlimCountTreeJ := .split 4 t_bn_p39_321 t_bn_p39_322

private theorem ok_bn_p39_323 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_323 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_321 ok_bn_p39_322

private def t_bn_p39_324 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_324 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨188513, 1000000⟩, lamU := ⟨203014, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_324 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_325 : SlimCountTreeJ := .split 1 t_bn_p39_323 t_bn_p39_324

private theorem ok_bn_p39_325 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_325 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨188513, 1000000⟩, lamU := ⟨203014, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_323 ok_bn_p39_324

private def t_bn_p39_326 : SlimCountTreeJ := .split 3 t_bn_p39_318 t_bn_p39_325

private theorem ok_bn_p39_326 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_326 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_318 ok_bn_p39_325

private def t_bn_p39_327 : SlimCountTreeJ := .split 3 t_bn_p39_311 t_bn_p39_326

private theorem ok_bn_p39_327 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_327 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_311 ok_bn_p39_326

private def t_bn_p39_328 : SlimCountTreeJ := .split 3 t_bn_p39_302 t_bn_p39_327

private theorem ok_bn_p39_328 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_328 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_302 ok_bn_p39_327

private def t_bn_p39_329 : SlimCountTreeJ := .split 2 t_bn_p39_297 t_bn_p39_328

private theorem ok_bn_p39_329 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_329 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_297 ok_bn_p39_328

private def t_bn_p39_330 : SlimCountTreeJ := .split 3 t_bn_p39_292 t_bn_p39_329

private theorem ok_bn_p39_330 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_330 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_292 ok_bn_p39_329

private def t_bn_p39_331 : SlimCountTreeJ := .split 0 t_bn_p39_287 t_bn_p39_330

private theorem ok_bn_p39_331 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_331 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_287 ok_bn_p39_330

private def t_bn_p39_332 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 67420541961578342⟩), (false, ⟨false, 62302314579717715⟩), (false, ⟨false, 61022757734252558⟩), (false, ⟨false, 60382979311519980⟩), (false, ⟨false, 60063090100153691⟩), (false, ⟨false, 59903145494470546⟩), (false, ⟨false, 59823173191628974⟩), (true, ⟨false, 20472909527442506⟩), (true, ⟨false, 10236454763721253⟩), (true, ⟨false, 8956897918256096⟩), (true, ⟨false, 8317119495523517⟩), (true, ⟨false, 8157174889840372⟩), (true, ⟨false, 8117188738419586⟩), (true, ⟨false, 8107192200564389⟩)], [(false, ⟨false, 59018451894285652⟩), (false, ⟨false, 58616091245613991⟩), (false, ⟨false, 58414910921278161⟩), (false, ⟨false, 58314320759110246⟩), (false, ⟨false, 58264025678026288⟩), (false, ⟨false, 58238878137484309⟩), (false, ⟨false, 58226304367213320⟩), (false, ⟨false, 58220017482077825⟩), (false, ⟨false, 58216874039510078⟩), (false, ⟨false, 58128833089468091⟩), (false, ⟨false, 58084812614447098⟩), (false, ⟨false, 58062802376936601⟩), (false, ⟨false, 58051797258181353⟩), (false, ⟨false, 58046294698803729⟩), (false, ⟨false, 58043543419114917⟩)], (.coupledZero 13)⟩, [], [3], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 67780460286876192⟩), (false, ⟨false, 62752212486340028⟩), (false, ⟨false, 60238088586071946⟩), (false, ⟨false, 60080955842305190⟩), (false, ⟨false, 60071135045819767⟩), (true, ⟨false, 20112991202144655⟩), (true, ⟨false, 10056495601072327⟩), (true, ⟨false, 8799433650938286⟩), (true, ⟨false, 8170902675871265⟩), (true, ⟨false, 8013769932104510⟩), (true, ⟨false, 7935203560221132⟩), (true, ⟨false, 7895920374279443⟩), (true, ⟨false, 7876278781308599⟩), (true, ⟨false, 7866457984823177⟩)], [(false, ⟨false, 59295905923251752⟩), (false, ⟨false, 58908291361967745⟩), (false, ⟨false, 58714484081325741⟩), (false, ⟨false, 58617580441004739⟩), (false, ⟨false, 58569128620844238⟩), (false, ⟨false, 58544902710763988⟩), (false, ⟨false, 58532789755723863⟩), (false, ⟨false, 58526733278203800⟩), (false, ⟨false, 58523705039443769⟩), (false, ⟨false, 58354076352651390⟩), (false, ⟨false, 58269262009255200⟩), (false, ⟨false, 58226854837557105⟩), (false, ⟨false, 58205651251708058⟩), (false, ⟨false, 58195049458783534⟩), (false, ⟨false, 58189748562321272⟩), (false, ⟨false, 58187098114090141⟩)], (.coupledZero 12)⟩, [], [3], 4, true⟩)) .leafJointInward))

private theorem ok_bn_p39_332 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨101507, 500000⟩, lamU := ⟨116008, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_332 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_333 : SlimCountTreeJ := .split 1 t_bn_p39_331 t_bn_p39_332

private theorem ok_bn_p39_333 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_333 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨101507, 500000⟩, lamU := ⟨116008, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_331 ok_bn_p39_332

private def t_bn_p39_334 : SlimCountTreeJ := .split 3 t_bn_p39_274 t_bn_p39_333

private theorem ok_bn_p39_334 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_334 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_274 ok_bn_p39_333

private def t_bn_p39_335 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_335 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_335 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_336 : SlimCountTreeJ := .split 2 t_bn_p39_334 t_bn_p39_335

private theorem ok_bn_p39_336 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_336 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_334 ok_bn_p39_335

private def t_bn_p39_337 : SlimCountTreeJ := .split 1 t_bn_p39_267 t_bn_p39_336

private theorem ok_bn_p39_337 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_337 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_267 ok_bn_p39_336

private def t_bn_p39_338 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p39_338 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_338 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_339 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17364639], [0, 0, 0, 16993813], [0, 0, 0, 16622986], [0, 0, 0, 16252160], [0, 0, 0, 15881333]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17323667], [0, 0, 0, 16954206], [0, 0, 0, 16584745], [0, 0, 0, 16215284], [0, 0, 0, 15845823]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17281393], [0, 0, 0, 16913320], [0, 0, 0, 16545248], [0, 0, 0, 16177175], [0, 0, 0, 15809102]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17237831], [0, 0, 0, 16871169], [0, 0, 0, 16504506], [0, 0, 0, 16137844], [0, 0, 0, 15771181]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p39_339 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_339 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_340 : SlimCountTreeJ := .split 1 t_bn_p39_338 t_bn_p39_339

private theorem ok_bn_p39_340 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_340 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_338 ok_bn_p39_339

private def t_bn_p39_341 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p39_341 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_341 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_342 : SlimCountTreeJ := .split 3 t_bn_p39_340 t_bn_p39_341

private theorem ok_bn_p39_342 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_342 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_340 ok_bn_p39_341

private def t_bn_p39_343 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15666137], [0, 0, 0, 15296086], [0, 0, 0, 14926035], [0, 0, 0, 14555983], [0, 0, 0, 14185932]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_343 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_343 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_344 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 4 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17068007], [0, 0, 0, 16327905], [0, 0, 0, 15587803], [0, 0, 0, 14847701], [0, 0, 0, 14107599]⟩) (.active ⟨[13760084, 0, 0, 0], [13019982, 0, 0, 0], [12279880, 0, 0, 0], [11539778, 0, 0, 0], [10799676, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupled 12 ⟨[6502095, 0, 0], [6219367, 0, 0], [5936640, 0, 0], [5653912, 0, 0], [5371184, 0, 0]⟩)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17221280], [0, 0, 0, 16481178], [0, 0, 0, 15741076], [0, 0, 0, 15000974], [0, 0, 0, 14260872]⟩) (.active ⟨[13913356, 0, 0, 0], [13173254, 0, 0, 0], [12433152, 0, 0, 0], [11693050, 0, 0, 0], [10952948, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupled 12 ⟨[6578731, 0, 0], [6296004, 0, 0], [6013276, 0, 0], [5730548, 0, 0], [5447821, 0, 0]⟩)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 51271320029791958⟩), (false, ⟨false, 50050574314796911⟩), (false, ⟨false, 49745387886048149⟩), (false, ⟨false, 49592794671673768⟩), (false, ⟨false, 49554646368080173⟩), (false, ⟨false, 49535572216283375⟩), (true, ⟨false, 57300242782491724⟩), (true, ⟨false, 52093460461892996⟩), (true, ⟨false, 49490069301593632⟩), (true, ⟨false, 48839221511518791⟩), (true, ⟨false, 48757865537759435⟩), (true, ⟨false, 48717187550879757⟩), (true, ⟨false, 48696848557439918⟩)], [(true, ⟨false, 48505852697168931⟩), (true, ⟨false, 48410354767033438⟩), (true, ⟨false, 48386480284499564⟩), (true, ⟨false, 48380511663866095⟩), (true, ⟨false, 48377527353549361⟩), (true, ⟨false, 48374621002510920⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 13179785], [0, 0, 0, 12629544], [0, 0, 0, 12079303], [0, 0, 0, 11529062], [0, 0, 0, 10978821]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_344 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_344 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_345 : SlimCountTreeJ := .split 2 t_bn_p39_343 t_bn_p39_344

private theorem ok_bn_p39_345 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_345 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_343 ok_bn_p39_344

private def t_bn_p39_346 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15605227], [0, 0, 0, 15237154], [0, 0, 0, 14869082], [0, 0, 0, 14501009], [0, 0, 0, 14132936]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15567633], [0, 0, 0, 15200970], [0, 0, 0, 14834308], [0, 0, 0, 14467645], [0, 0, 0, 14100983]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_346 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_346 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_347 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p39_347 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_347 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_348 : SlimCountTreeJ := .split 2 t_bn_p39_346 t_bn_p39_347

private theorem ok_bn_p39_348 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_348 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_346 ok_bn_p39_347

private def t_bn_p39_349 : SlimCountTreeJ := .split 0 t_bn_p39_345 t_bn_p39_348

private theorem ok_bn_p39_349 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_349 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_131_eq pc_bn_p39_132_eq ok_bn_p39_345 ok_bn_p39_348

private def t_bn_p39_350 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 63572275281356550⟩), (false, ⟨false, 54793768349880535⟩), (false, ⟨false, 52599141617011531⟩), (false, ⟨false, 51501828250577029⟩), (false, ⟨false, 51364664079772716⟩), (true, ⟨false, 81408541525348817⟩), (true, ⟨false, 72630034593872802⟩), (true, ⟨false, 70435407861003798⟩), (true, ⟨false, 69886751177786547⟩), (true, ⟨false, 69818169092384390⟩)], [], .fast⟩, [], [4, 6], 4, true⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15722949], [0, 0, 0, 15352123], [0, 0, 0, 14981296], [0, 0, 0, 14610469], [0, 0, 0, 14239643]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15687587], [0, 0, 0, 15318126], [0, 0, 0, 14948665], [0, 0, 0, 14579205], [0, 0, 0, 14209744]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11715614], [0, 0, 0, 11440494], [0, 0, 0, 11165374], [0, 0, 0, 10890253], [0, 0, 0, 10615133]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) .leafJointInward)

private theorem ok_bn_p39_350 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_350 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_351 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.split 4 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12752048], [0, 0, 0, 12479014], [0, 0, 0, 12205980], [0, 0, 0, 11932946], [0, 0, 0, 11659912]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(true, ⟨false, 74841317287176990⟩), (true, ⟨false, 67094547110325204⟩), (true, ⟨false, 63221162021899311⟩), (true, ⟨false, 62979075453872692⟩)], [], .fast⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 52492065744787005⟩), (false, ⟨false, 52415769137599814⟩), (false, ⟨false, 52377620834006219⟩), (false, ⟨false, 52358546682209421⟩), (true, ⟨false, 49581811213513046⟩), (true, ⟨false, 44276532466651353⟩), (true, ⟨false, 42950212779935930⟩), (true, ⟨false, 42867317799516216⟩), (true, ⟨false, 42825870309306359⟩), (true, ⟨false, 42805146564201430⟩)], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_351 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_351 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_352 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 63875638921454473⟩), (false, ⟨false, 55060411954814194⟩), (false, ⟨false, 52856605213154124⟩), (false, ⟨false, 52581129370446615⟩), (false, ⟨false, 52443391449092860⟩), (false, ⟨false, 52374522488415983⟩), (false, ⟨false, 52357305248246763⟩), (true, ⟨false, 81252058025907950⟩), (true, ⟨false, 72436831059267671⟩), (true, ⟨false, 71334927688437636⟩), (true, ⟨false, 70783976003022618⟩), (true, ⟨false, 70508500160315109⟩), (true, ⟨false, 70474065679976670⟩), (true, ⟨false, 70456848439807451⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11875328], [0, 0, 0, 11602294], [0, 0, 0, 11329260], [0, 0, 0, 11056226], [0, 0, 0, 10783192]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p39_352 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_352 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_353 : SlimCountTreeJ := .split 3 t_bn_p39_351 t_bn_p39_352

private theorem ok_bn_p39_353 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_353 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_351 ok_bn_p39_352

private def t_bn_p39_354 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_354 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_354 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_355 : SlimCountTreeJ := .split 2 t_bn_p39_353 t_bn_p39_354

private theorem ok_bn_p39_355 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_355 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_353 ok_bn_p39_354

private def t_bn_p39_356 : SlimCountTreeJ := .split 0 t_bn_p39_350 t_bn_p39_355

private theorem ok_bn_p39_356 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_356 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_131_eq pc_bn_p39_132_eq ok_bn_p39_350 ok_bn_p39_355

private def t_bn_p39_357 : SlimCountTreeJ := .split 1 t_bn_p39_349 t_bn_p39_356

private theorem ok_bn_p39_357 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_357 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_349 ok_bn_p39_356

private def t_bn_p39_358 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19475763], [0, 0, 0, 18966068], [0, 0, 0, 18456374], [0, 0, 0, 17946679], [0, 0, 0, 17436985]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19539179], [0, 0, 0, 19029484], [0, 0, 0, 18519790], [0, 0, 0, 18010095], [0, 0, 0, 17500401]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17457711], [0, 0, 0, 16948016], [0, 0, 0, 16438321], [0, 0, 0, 15928627], [0, 0, 0, 15418932]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14060260], [0, 0, 0, 13320158], [0, 0, 0, 12580056], [0, 0, 0, 11839953], [0, 0, 0, 11099851]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19389362], [0, 0, 0, 18883533], [0, 0, 0, 18377704], [0, 0, 0, 17871875], [0, 0, 0, 17366046]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14122881], [0, 0, 0, 13755636], [0, 0, 0, 13388392], [0, 0, 0, 13021147], [0, 0, 0, 12653903]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17386590], [0, 0, 0, 16880761], [0, 0, 0, 16374932], [0, 0, 0, 15869103], [0, 0, 0, 15363274]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13997399], [0, 0, 0, 13262910], [0, 0, 0, 12528421], [0, 0, 0, 11793932], [0, 0, 0, 11059444]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p39_358 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_358 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_359 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14231933], [0, 0, 0, 13861882], [0, 0, 0, 13491831], [0, 0, 0, 13121780], [0, 0, 0, 12751729]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14277894], [0, 0, 0, 13907843], [0, 0, 0, 13537792], [0, 0, 0, 13167741], [0, 0, 0, 12797690]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12766721], [0, 0, 0, 12396670], [0, 0, 0, 12026619], [0, 0, 0, 11656568], [0, 0, 0, 11286517]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14168559], [0, 0, 0, 13801315], [0, 0, 0, 13434070], [0, 0, 0, 13066826], [0, 0, 0, 12699581]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14214198], [0, 0, 0, 13846953], [0, 0, 0, 13479709], [0, 0, 0, 13112464], [0, 0, 0, 12745220]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12714440], [0, 0, 0, 12347196], [0, 0, 0, 11979952], [0, 0, 0, 11612707], [0, 0, 0, 11245463]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward))

private theorem ok_bn_p39_359 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_359 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_360 : SlimCountTreeJ := .split 1 t_bn_p39_358 t_bn_p39_359

private theorem ok_bn_p39_360 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_360 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_358 ok_bn_p39_359

private def t_bn_p39_361 : SlimCountTreeJ := .split 3 t_bn_p39_357 t_bn_p39_360

private theorem ok_bn_p39_361 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_361 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_357 ok_bn_p39_360

private def t_bn_p39_362 : SlimCountTreeJ := .split 2 t_bn_p39_342 t_bn_p39_361

private theorem ok_bn_p39_362 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_362 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_342 ok_bn_p39_361

private def t_bn_p39_363 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p39_363 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_363 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_364 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_364 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_364 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_365 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_365 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_365 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_366 : SlimCountTreeJ := .split 0 t_bn_p39_364 t_bn_p39_365

private theorem ok_bn_p39_366 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_366 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_364 ok_bn_p39_365

private def t_bn_p39_367 : SlimCountTreeJ := .split 1 t_bn_p39_363 t_bn_p39_366

private theorem ok_bn_p39_367 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_367 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_363 ok_bn_p39_366

private def t_bn_p39_368 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p39_368 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_368 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_369 : SlimCountTreeJ := .split 3 t_bn_p39_367 t_bn_p39_368

private theorem ok_bn_p39_369 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_369 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_367 ok_bn_p39_368

private def t_bn_p39_370 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_370 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_370 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_371 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15528861], [0, 0, 0, 15163630], [0, 0, 0, 14798400], [0, 0, 0, 14433169], [0, 0, 0, 14067938]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_371 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_371 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_372 : SlimCountTreeJ := .split 3 t_bn_p39_370 t_bn_p39_371

private theorem ok_bn_p39_372 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_372 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_370 ok_bn_p39_371

private def t_bn_p39_373 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p39_373 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_373 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_374 : SlimCountTreeJ := .split 2 t_bn_p39_372 t_bn_p39_373

private theorem ok_bn_p39_374 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_374 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_372 ok_bn_p39_373

private def t_bn_p39_375 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_375 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_375 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_376 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_376 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_376 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_377 : SlimCountTreeJ := .split 3 t_bn_p39_375 t_bn_p39_376

private theorem ok_bn_p39_377 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_377 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_375 ok_bn_p39_376

private def t_bn_p39_378 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p39_378 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_378 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_379 : SlimCountTreeJ := .split 2 t_bn_p39_377 t_bn_p39_378

private theorem ok_bn_p39_379 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_379 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_377 ok_bn_p39_378

private def t_bn_p39_380 : SlimCountTreeJ := .split 0 t_bn_p39_374 t_bn_p39_379

private theorem ok_bn_p39_380 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_380 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_374 ok_bn_p39_379

private def t_bn_p39_381 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_381 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_381 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_382 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 6, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15579487], [0, 0, 0, 15215709], [0, 0, 0, 14851932], [0, 0, 0, 14488154], [0, 0, 0, 14124377]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_382 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_382 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_383 : SlimCountTreeJ := .split 3 t_bn_p39_381 t_bn_p39_382

private theorem ok_bn_p39_383 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_383 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_381 ok_bn_p39_382

private def t_bn_p39_384 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16977321], [0, 0, 0, 16248618], [0, 0, 0, 15519916], [0, 0, 0, 14791213], [0, 0, 0, 14062511]⟩) (.active ⟨[13712173, 0, 0, 0], [12983470, 0, 0, 0], [12254768, 0, 0, 0], [11526065, 0, 0, 0], [10797363, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17121820], [0, 0, 0, 16393118], [0, 0, 0, 15664415], [0, 0, 0, 14935713], [0, 0, 0, 14207011]⟩) (.active ⟨[13856672, 0, 0, 0], [13127970, 0, 0, 0], [12399267, 0, 0, 0], [11670565, 0, 0, 0], [10941863, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[(false, ⟨false, 55796453948981194⟩), (false, ⟨false, 47430158414411343⟩), (false, ⟨false, 43247010647126417⟩), (false, ⟨false, 42724117176215801⟩), (false, ⟨false, 42593393808488147⟩), (false, ⟨false, 42528032124624320⟩), (false, ⟨false, 42495351282692406⟩), (false, ⟨false, 42479010861726449⟩), (true, ⟨false, 56511817086462388⟩), (true, ⟨false, 48145521551892537⟩), (true, ⟨false, 43962373784607611⟩)], [(true, ⟨false, 43439480313696995⟩), (true, ⟨false, 43178033578241687⟩), (true, ⟨false, 43112671894377860⟩), (true, ⟨false, 43079991052445946⟩), (true, ⟨false, 43063650631479989⟩), (true, ⟨false, 43055480420997011⟩), (true, ⟨false, 43051395315755522⟩), (true, ⟨false, 43049352763134777⟩), (true, ⟨false, 43048331486824405⟩), (false, ⟨false, 42372287487292544⟩), (false, ⟨false, 42318925800075591⟩), (false, ⟨false, 42312255589173472⟩), (false, ⟨false, 42308920483722412⟩), (false, ⟨false, 42308086707359647⟩), (true, ⟨false, 43035561543584163⟩), (true, ⟨false, 43029176571964042⟩), (true, ⟨false, 43025984086153982⟩), (true, ⟨false, 43024387843248952⟩), (true, ⟨false, 43023589721796437⟩)], (.coupledZero 13)⟩, [], [6], 3, true⟩))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_384 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_384 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_385 : SlimCountTreeJ := .split 2 t_bn_p39_383 t_bn_p39_384

private theorem ok_bn_p39_385 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_385 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_383 ok_bn_p39_384

private def t_bn_p39_386 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_386 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_386 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_387 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15492964], [0, 0, 0, 15130661], [0, 0, 0, 14768358], [0, 0, 0, 14406055], [0, 0, 0, 14043752]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15450559], [0, 0, 0, 15089751], [0, 0, 0, 14728943], [0, 0, 0, 14368134], [0, 0, 0, 14007326]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15538056], [0, 0, 0, 15175753], [0, 0, 0, 14813450], [0, 0, 0, 14451147], [0, 0, 0, 14088844]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15495479], [0, 0, 0, 15134671], [0, 0, 0, 14773863], [0, 0, 0, 14413055], [0, 0, 0, 14052246]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_387 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_387 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_388 : SlimCountTreeJ := .split 3 t_bn_p39_386 t_bn_p39_387

private theorem ok_bn_p39_388 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_388 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_386 ok_bn_p39_387

private def t_bn_p39_389 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 4 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12550711], [0, 0, 0, 12013372], [0, 0, 0, 11476034], [0, 0, 0, 10938695], [0, 0, 0, 10401357]⟩) (.active ⟨[9295430, 0, 0, 0], [8758091, 0, 0, 0], [8220753, 0, 0, 0], [7683415, 0, 0, 0], [7146076, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[4667343, 0, 0], [4466889, 0, 0], [4266435, 0, 0], [4065981, 0, 0], [3865527, 0, 0]⟩)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12656959], [0, 0, 0, 12119621], [0, 0, 0, 11582283], [0, 0, 0, 11044944], [0, 0, 0, 10507606]⟩) (.active ⟨[9401679, 0, 0, 0], [8864340, 0, 0, 0], [8327002, 0, 0, 0], [7789663, 0, 0, 0], [7252325, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[4721679, 0, 0], [4521224, 0, 0], [4320770, 0, 0], [4120316, 0, 0], [3919862, 0, 0]⟩)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 56051743434434387⟩), (false, ⟨false, 47557803157137939⟩), (false, ⟨false, 45434318087813827⟩), (false, ⟨false, 44372575553151771⟩), (false, ⟨false, 43841704285820743⟩), (false, ⟨false, 43708986468987986⟩), (false, ⟨false, 43642627560571607⟩), (false, ⟨false, 43626037833467512⟩), (true, ⟨false, 56256527601009194⟩), (true, ⟨false, 47762587323712746⟩), (true, ⟨false, 45639102254388634⟩), (true, ⟨false, 45108230987057606⟩), (true, ⟨false, 44842795353392092⟩), (true, ⟨false, 44826205626287997⟩)], [(true, ⟨false, 44478858215046015⟩), (true, ⟨false, 44305184509425024⟩), (true, ⟨false, 44218347656614529⟩), (true, ⟨false, 44174929230209281⟩), (true, ⟨false, 44153220017006657⟩), (true, ⟨false, 44142365410405345⟩), (true, ⟨false, 44136938107104689⟩), (true, ⟨false, 44134224455454361⟩), (true, ⟨false, 44132867629629197⟩), (true, ⟨false, 44056864183016495⟩), (true, ⟨false, 44018862459710144⟩), (true, ⟨false, 44009362028883556⟩), (true, ⟨false, 44004611813470262⟩), (true, ⟨false, 44002236705763615⟩), (true, ⟨false, 44001049151910291⟩)], (.coupledZero 14)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_389 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_389 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_390 : SlimCountTreeJ := .split 2 t_bn_p39_388 t_bn_p39_389

private theorem ok_bn_p39_390 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_390 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_388 ok_bn_p39_389

private def t_bn_p39_391 : SlimCountTreeJ := .split 0 t_bn_p39_385 t_bn_p39_390

private theorem ok_bn_p39_391 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_391 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_385 ok_bn_p39_390

private def t_bn_p39_392 : SlimCountTreeJ := .split 1 t_bn_p39_380 t_bn_p39_391

private theorem ok_bn_p39_392 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_392 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_380 ok_bn_p39_391

private def t_bn_p39_393 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19296961], [0, 0, 0, 18795117], [0, 0, 0, 18293273], [0, 0, 0, 17791430], [0, 0, 0, 17289586]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14055463], [0, 0, 0, 13691112], [0, 0, 0, 13326760], [0, 0, 0, 12962409], [0, 0, 0, 12598058]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12567452], [0, 0, 0, 12203101], [0, 0, 0, 11838749], [0, 0, 0, 11474398], [0, 0, 0, 11110047]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13915223], [0, 0, 0, 13550871], [0, 0, 0, 13186520], [0, 0, 0, 12822169], [0, 0, 0, 12457818]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13954891], [0, 0, 0, 13590540], [0, 0, 0, 13226189], [0, 0, 0, 12861838], [0, 0, 0, 12497487]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12472796], [0, 0, 0, 12108445], [0, 0, 0, 11744094], [0, 0, 0, 11379743], [0, 0, 0, 11015392]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13938718], [0, 0, 0, 13577344], [0, 0, 0, 13215970], [0, 0, 0, 12854596], [0, 0, 0, 12493222]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13983762], [0, 0, 0, 13622388], [0, 0, 0, 13261014], [0, 0, 0, 12899640], [0, 0, 0, 12538267]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12507865], [0, 0, 0, 12146491], [0, 0, 0, 11785117], [0, 0, 0, 11423743], [0, 0, 0, 11062370]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13843906], [0, 0, 0, 13482532], [0, 0, 0, 13121158], [0, 0, 0, 12759785], [0, 0, 0, 12398411]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13883236], [0, 0, 0, 13521862], [0, 0, 0, 13160488], [0, 0, 0, 12799114], [0, 0, 0, 12437740]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12413252], [0, 0, 0, 12051878], [0, 0, 0, 11690504], [0, 0, 0, 11329131], [0, 0, 0, 10967757]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_393 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_393 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_394 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14100809], [0, 0, 0, 13736458], [0, 0, 0, 13372107], [0, 0, 0, 13007755], [0, 0, 0, 12643404]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14146115], [0, 0, 0, 13781764], [0, 0, 0, 13417413], [0, 0, 0, 13053062], [0, 0, 0, 12688710]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12658129], [0, 0, 0, 12293777], [0, 0, 0, 11929426], [0, 0, 0, 11565075], [0, 0, 0, 11200724]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 7903704], [0, 0, 0, 7492594], [0, 0, 0, 7081483], [0, 0, 0, 6670373], [0, 0, 0, 6259262]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14028766], [0, 0, 0, 13667392], [0, 0, 0, 13306018], [0, 0, 0, 12944644], [0, 0, 0, 12583271]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14073730], [0, 0, 0, 13712356], [0, 0, 0, 13350982], [0, 0, 0, 12989609], [0, 0, 0, 12628235]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12628235], [0, 0, 0, 12266861], [0, 0, 0, 11905487], [0, 0, 0, 11544113], [0, 0, 0, 11182740]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 54779717991770462⟩), (false, ⟨false, 45649764993142051⟩), (false, ⟨false, 44508520868313499⟩), (false, ⟨false, 43937898805899223⟩), (false, ⟨false, 43652587774692085⟩), (false, ⟨false, 43634755835241638⟩), (true, ⟨false, 94048365038186761⟩), (true, ⟨false, 91765876788529658⟩), (true, ⟨false, 91195254726115382⟩), (true, ⟨false, 91123926968313597⟩), (true, ⟨false, 91088263089412705⟩)], [(true, ⟨false, 91075611815964707⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 10520288], [0, 0, 0, 9982950], [0, 0, 0, 9445611], [0, 0, 0, 8908273], [0, 0, 0, 8370934]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p39_394 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_394 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_395 : SlimCountTreeJ := .split 1 t_bn_p39_393 t_bn_p39_394

private theorem ok_bn_p39_395 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_395 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨116008, 1000000⟩, lamU := ⟨130509, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨130509, 1000000⟩, lamU := ⟨145010, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_393 ok_bn_p39_394

private def t_bn_p39_396 : SlimCountTreeJ := .split 3 t_bn_p39_392 t_bn_p39_395

private theorem ok_bn_p39_396 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_396 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_392 ok_bn_p39_395

private def t_bn_p39_397 : SlimCountTreeJ := .split 2 t_bn_p39_369 t_bn_p39_396

private theorem ok_bn_p39_397 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_397 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_369 ok_bn_p39_396

private def t_bn_p39_398 : SlimCountTreeJ := .split 0 t_bn_p39_362 t_bn_p39_397

private theorem ok_bn_p39_398 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_398 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_362 ok_bn_p39_397

private def t_bn_p39_399 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74977711677300279⟩), (false, ⟨false, 66298539286326056⟩), (false, ⟨false, 65213642737454278⟩), (false, ⟨false, 65145836703149791⟩), (false, ⟨false, 65111933685997548⟩), (true, ⟨false, 67164285012755646⟩), (true, ⟨false, 58485112621781423⟩), (true, ⟨false, 54145526426294312⟩), (true, ⟨false, 51975733328550756⟩), (true, ⟨false, 51907927294246269⟩), (true, ⟨false, 51874024277094026⟩), (true, ⟨false, 51857072768517904⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17737346], [0, 0, 0, 17367295], [0, 0, 0, 16997244], [0, 0, 0, 16627193], [0, 0, 0, 16257142]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 72882677044321140⟩), (false, ⟨false, 64735300473917337⟩), (false, ⟨false, 62698456331316386⟩), (false, ⟨false, 61680034260015910⟩), (false, ⟨false, 61425428742190791⟩), (false, ⟨false, 61361777362734511⟩), (false, ⟨false, 61329951673006371⟩), (false, ⟨false, 61314038828142301⟩), (true, ⟨false, 48395901268003228⟩), (true, ⟨false, 48141295750178109⟩), (true, ⟨false, 48013992991265549⟩), (true, ⟨false, 47950341611809269⟩), (true, ⟨false, 47918515922081129⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17792976], [0, 0, 0, 17422925], [0, 0, 0, 17052874], [0, 0, 0, 16682823], [0, 0, 0, 16312772]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15921635], [0, 0, 0, 15551584], [0, 0, 0, 15181533], [0, 0, 0, 14811482], [0, 0, 0, 14441431]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15973143], [0, 0, 0, 15603092], [0, 0, 0, 15233040], [0, 0, 0, 14862989], [0, 0, 0, 14492938]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 75101478776430861⟩), (false, ⟨false, 66434501161056707⟩), (false, ⟨false, 65351128959134937⟩), (false, ⟨false, 65080285908654494⟩), (false, ⟨false, 65046430527344438⟩), (true, ⟨false, 66991738811224787⟩), (true, ⟨false, 58324761195850633⟩), (true, ⟨false, 53991272388163556⟩), (true, ⟨false, 51824527984320018⟩), (true, ⟨false, 51689106459079796⟩), (true, ⟨false, 51621395696459685⟩), (true, ⟨false, 51587540315149630⟩), (true, ⟨false, 51570612624494602⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17667403], [0, 0, 0, 17299330], [0, 0, 0, 16931258], [0, 0, 0, 16563185], [0, 0, 0, 16195112]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75197172328615079⟩), (false, ⟨false, 66528944444096006⟩), (false, ⟨false, 65445415958531122⟩), (false, ⟨false, 65411555693357219⟩), (false, ⟨false, 65394625560770267⟩), (true, ⟨false, 66901046335620245⟩), (true, ⟨false, 58232818451101172⟩), (true, ⟨false, 53898704508841636⟩), (true, ⟨false, 51731647537711868⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17619861], [0, 0, 0, 17253198], [0, 0, 0, 16886536], [0, 0, 0, 16519873], [0, 0, 0, 16153211]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 73083325209366831⟩), (false, ⟨false, 64932936313596066⟩), (false, ⟨false, 62895339089653374⟩), (false, ⟨false, 62385939783667701⟩), (false, ⟨false, 62131240130674864⟩), (false, ⟨false, 62067565217426655⟩), (false, ⟨false, 62035727760802550⟩), (false, ⟨false, 62019809032490498⟩), (true, ⟨false, 64502055545232991⟩), (true, ⟨false, 56351666649462226⟩), (true, ⟨false, 52276472201576843⟩), (true, ⟨false, 50238874977634152⟩), (true, ⟨false, 49220076365662806⟩), (true, ⟨false, 48710677059677133⟩), (true, ⟨false, 48455977406684297⟩), (true, ⟨false, 48328627580187879⟩), (true, ⟨false, 48264952666939670⟩), (true, ⟨false, 48249033938627617⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17698373], [0, 0, 0, 17331129], [0, 0, 0, 16963884], [0, 0, 0, 16596640], [0, 0, 0, 16229395]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15846387], [0, 0, 0, 15479142], [0, 0, 0, 15111898], [0, 0, 0, 14744653], [0, 0, 0, 14377409]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11819308], [0, 0, 0, 11546274], [0, 0, 0, 11273240], [0, 0, 0, 11000207], [0, 0, 0, 10727173]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p39_399 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_399 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_400 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p39_400 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_400 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_401 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64868225086221877⟩), (false, ⟨false, 58238474749491322⟩), (false, ⟨false, 57824115353445662⟩), (false, ⟨false, 57616935655422832⟩), (false, ⟨false, 57513345806411417⟩), (false, ⟨false, 57461550881905709⟩), (false, ⟨false, 57435653419652855⟩), (true, ⟨false, 46986416116690292⟩), (true, ⟨false, 45082278364543689⟩), (true, ⟨false, 44130209488470387⟩), (true, ⟨false, 44011200878961224⟩), (true, ⟨false, 43981448726583933⟩), (true, ⟨false, 43966572650395287⟩)], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65139951343619637⟩), (false, ⟨false, 58646064135587963⟩), (false, ⟨false, 55399120531572126⟩), (false, ⟨false, 53775648729564207⟩), (false, ⟨false, 53572714754313217⟩), (false, ⟨false, 53471247766687722⟩), (false, ⟨false, 53420514272874974⟩), (true, ⟨false, 45577481963920286⟩), (true, ⟨false, 42034138063559994⟩), (true, ⟨false, 40262466113379848⟩), (true, ⟨false, 40041007119607329⟩), (true, ⟨false, 40013324745385764⟩), (true, ⟨false, 39999483558274981⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13311478], [0, 0, 0, 13277088], [0, 0, 0, 13242698], [0, 0, 0, 13208308], [0, 0, 0, 13173918]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64868225086221877⟩), (false, ⟨false, 58238474749491322⟩), (false, ⟨false, 57824115353445662⟩), (false, ⟨false, 57616935655422832⟩), (false, ⟨false, 57513345806411417⟩), (false, ⟨false, 57461550881905709⟩), (false, ⟨false, 57435653419652855⟩), (true, ⟨false, 46986416116690292⟩), (true, ⟨false, 45082278364543689⟩), (true, ⟨false, 44130209488470387⟩), (true, ⟨false, 44011200878961224⟩), (true, ⟨false, 43981448726583933⟩), (true, ⟨false, 43966572650395287⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13132366], [0, 0, 0, 13097976], [0, 0, 0, 13063586], [0, 0, 0, 13029196], [0, 0, 0, 12994806]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65139951343619637⟩), (false, ⟨false, 58646064135587963⟩), (false, ⟨false, 55399120531572126⟩), (false, ⟨false, 53775648729564207⟩), (false, ⟨false, 53572714754313217⟩), (false, ⟨false, 53471247766687722⟩), (false, ⟨false, 53420514272874974⟩), (true, ⟨false, 45577481963920286⟩), (true, ⟨false, 42034138063559994⟩), (true, ⟨false, 40262466113379848⟩), (true, ⟨false, 40041007119607329⟩), (true, ⟨false, 40013324745385764⟩), (true, ⟨false, 39999483558274981⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13173918], [0, 0, 0, 13139528], [0, 0, 0, 13105138], [0, 0, 0, 13070748], [0, 0, 0, 13036358]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64868225086221877⟩), (false, ⟨false, 58238474749491322⟩), (false, ⟨false, 57824115353445662⟩), (false, ⟨false, 57616935655422832⟩), (false, ⟨false, 57513345806411417⟩), (false, ⟨false, 57461550881905709⟩), (false, ⟨false, 57435653419652855⟩), (true, ⟨false, 46986416116690292⟩), (true, ⟨false, 45082278364543689⟩), (true, ⟨false, 44130209488470387⟩), (true, ⟨false, 44011200878961224⟩), (true, ⟨false, 43981448726583933⟩), (true, ⟨false, 43966572650395287⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17478676], [0, 0, 0, 17432419], [0, 0, 0, 17386163], [0, 0, 0, 17339907], [0, 0, 0, 17293650]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65139951343619637⟩), (false, ⟨false, 58646064135587963⟩), (false, ⟨false, 55399120531572126⟩), (false, ⟨false, 53775648729564207⟩), (false, ⟨false, 53572714754313217⟩), (false, ⟨false, 53471247766687722⟩), (false, ⟨false, 53420514272874974⟩), (true, ⟨false, 45577481963920286⟩), (true, ⟨false, 42034138063559994⟩), (true, ⟨false, 40262466113379848⟩), (true, ⟨false, 40041007119607329⟩), (true, ⟨false, 40013324745385764⟩), (true, ⟨false, 39999483558274981⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13036358], [0, 0, 0, 13001968], [0, 0, 0, 12967577], [0, 0, 0, 12933187], [0, 0, 0, 12898797]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64868225086221877⟩), (false, ⟨false, 58238474749491322⟩), (false, ⟨false, 57824115353445662⟩), (false, ⟨false, 57616935655422832⟩), (false, ⟨false, 57513345806411417⟩), (false, ⟨false, 57461550881905709⟩), (false, ⟨false, 57435653419652855⟩), (true, ⟨false, 46986416116690292⟩), (true, ⟨false, 45082278364543689⟩), (true, ⟨false, 44130209488470387⟩), (true, ⟨false, 44011200878961224⟩), (true, ⟨false, 43981448726583933⟩), (true, ⟨false, 43966572650395287⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17293650], [0, 0, 0, 17247394], [0, 0, 0, 17201137], [0, 0, 0, 17154881], [0, 0, 0, 17108625]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65139951343619637⟩), (false, ⟨false, 58646064135587963⟩), (false, ⟨false, 55399120531572126⟩), (false, ⟨false, 53775648729564207⟩), (false, ⟨false, 53572714754313217⟩), (false, ⟨false, 53471247766687722⟩), (false, ⟨false, 53420514272874974⟩), (true, ⟨false, 45577481963920286⟩), (true, ⟨false, 42034138063559994⟩), (true, ⟨false, 40262466113379848⟩), (true, ⟨false, 40041007119607329⟩), (true, ⟨false, 40013324745385764⟩), (true, ⟨false, 39999483558274981⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12898797], [0, 0, 0, 12864407], [0, 0, 0, 12830017], [0, 0, 0, 12795627], [0, 0, 0, 12761237]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_401 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨16, 64⟩, uShiftU := ⟨17, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_401 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_402 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64868225086221877⟩), (false, ⟨false, 58238474749491322⟩), (false, ⟨false, 57824115353445662⟩), (false, ⟨false, 57616935655422832⟩), (false, ⟨false, 57513345806411417⟩), (false, ⟨false, 57461550881905709⟩), (false, ⟨false, 57435653419652855⟩), (true, ⟨false, 46986416116690292⟩), (true, ⟨false, 45082278364543689⟩), (true, ⟨false, 44130209488470387⟩), (true, ⟨false, 44011200878961224⟩), (true, ⟨false, 43981448726583933⟩), (true, ⟨false, 43966572650395287⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17108625], [0, 0, 0, 17062368], [0, 0, 0, 17016112], [0, 0, 0, 16969856], [0, 0, 0, 16923599]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65139951343619637⟩), (false, ⟨false, 58646064135587963⟩), (false, ⟨false, 55399120531572126⟩), (false, ⟨false, 53775648729564207⟩), (false, ⟨false, 53572714754313217⟩), (false, ⟨false, 53471247766687722⟩), (false, ⟨false, 53420514272874974⟩), (true, ⟨false, 45577481963920286⟩), (true, ⟨false, 42034138063559994⟩), (true, ⟨false, 40262466113379848⟩), (true, ⟨false, 40041007119607329⟩), (true, ⟨false, 40013324745385764⟩), (true, ⟨false, 39999483558274981⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12761237], [0, 0, 0, 12726847], [0, 0, 0, 12692457], [0, 0, 0, 12658067], [0, 0, 0, 12623677]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64868225086221877⟩), (false, ⟨false, 58238474749491322⟩), (false, ⟨false, 57824115353445662⟩), (false, ⟨false, 57616935655422832⟩), (false, ⟨false, 57513345806411417⟩), (false, ⟨false, 57461550881905709⟩), (false, ⟨false, 57435653419652855⟩), (true, ⟨false, 46986416116690292⟩), (true, ⟨false, 45082278364543689⟩), (true, ⟨false, 44130209488470387⟩), (true, ⟨false, 44011200878961224⟩), (true, ⟨false, 43981448726583933⟩), (true, ⟨false, 43966572650395287⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16923599], [0, 0, 0, 16877343], [0, 0, 0, 16831086], [0, 0, 0, 16784830], [0, 0, 0, 16738574]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65139951343619637⟩), (false, ⟨false, 58646064135587963⟩), (false, ⟨false, 55399120531572126⟩), (false, ⟨false, 53775648729564207⟩), (false, ⟨false, 53572714754313217⟩), (false, ⟨false, 53471247766687722⟩), (false, ⟨false, 53420514272874974⟩), (true, ⟨false, 45577481963920286⟩), (true, ⟨false, 42034138063559994⟩), (true, ⟨false, 40262466113379848⟩), (true, ⟨false, 40041007119607329⟩), (true, ⟨false, 40013324745385764⟩), (true, ⟨false, 39999483558274981⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16979488], [0, 0, 0, 16933232], [0, 0, 0, 16886976], [0, 0, 0, 16840719], [0, 0, 0, 16794463]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12188861], [0, 0, 0, 12154471], [0, 0, 0, 12120081], [0, 0, 0, 12085691], [0, 0, 0, 12051301]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65139951343619637⟩), (false, ⟨false, 58646064135587963⟩), (false, ⟨false, 55399120531572126⟩), (false, ⟨false, 53775648729564207⟩), (false, ⟨false, 53572714754313217⟩), (false, ⟨false, 53471247766687722⟩), (false, ⟨false, 53420514272874974⟩), (true, ⟨false, 45577481963920286⟩), (true, ⟨false, 42034138063559994⟩), (true, ⟨false, 40262466113379848⟩), (true, ⟨false, 40041007119607329⟩), (true, ⟨false, 40013324745385764⟩), (true, ⟨false, 39999483558274981⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16794463], [0, 0, 0, 16748206], [0, 0, 0, 16701950], [0, 0, 0, 16655694], [0, 0, 0, 16609437]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12051301], [0, 0, 0, 12016911], [0, 0, 0, 11982521], [0, 0, 0, 11948131], [0, 0, 0, 11913741]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65139951343619637⟩), (false, ⟨false, 58646064135587963⟩), (false, ⟨false, 55399120531572126⟩), (false, ⟨false, 53775648729564207⟩), (false, ⟨false, 53572714754313217⟩), (false, ⟨false, 53471247766687722⟩), (false, ⟨false, 53420514272874974⟩), (true, ⟨false, 45577481963920286⟩), (true, ⟨false, 42034138063559994⟩), (true, ⟨false, 40262466113379848⟩), (true, ⟨false, 40041007119607329⟩), (true, ⟨false, 40013324745385764⟩), (true, ⟨false, 39999483558274981⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16609437], [0, 0, 0, 16563181], [0, 0, 0, 16516925], [0, 0, 0, 16470668], [0, 0, 0, 16424412]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_402 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨17, 64⟩, uShiftU := ⟨18, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_402 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_403 : SlimCountTreeJ := .split 3 t_bn_p39_401 t_bn_p39_402

private theorem ok_bn_p39_403 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_403 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨16, 64⟩, uShiftU := ⟨17, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨17, 64⟩, uShiftU := ⟨18, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_401 ok_bn_p39_402

private def t_bn_p39_404 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11913741], [0, 0, 0, 11879351], [0, 0, 0, 11844961], [0, 0, 0, 11810570], [0, 0, 0, 11776180]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65139951343619637⟩), (false, ⟨false, 58646064135587963⟩), (false, ⟨false, 55399120531572126⟩), (false, ⟨false, 53775648729564207⟩), (false, ⟨false, 53572714754313217⟩), (false, ⟨false, 53471247766687722⟩), (false, ⟨false, 53420514272874974⟩), (true, ⟨false, 45577481963920286⟩), (true, ⟨false, 42034138063559994⟩), (true, ⟨false, 40262466113379848⟩), (true, ⟨false, 40041007119607329⟩), (true, ⟨false, 40013324745385764⟩), (true, ⟨false, 39999483558274981⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16424412], [0, 0, 0, 16378155], [0, 0, 0, 16331899], [0, 0, 0, 16285643], [0, 0, 0, 16239386]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11776180], [0, 0, 0, 11741790], [0, 0, 0, 11707400], [0, 0, 0, 11673010], [0, 0, 0, 11638620]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65139951343619637⟩), (false, ⟨false, 58646064135587963⟩), (false, ⟨false, 55399120531572126⟩), (false, ⟨false, 53775648729564207⟩), (false, ⟨false, 53572714754313217⟩), (false, ⟨false, 53471247766687722⟩), (false, ⟨false, 53420514272874974⟩), (true, ⟨false, 45577481963920286⟩), (true, ⟨false, 42034138063559994⟩), (true, ⟨false, 40262466113379848⟩), (true, ⟨false, 40041007119607329⟩), (true, ⟨false, 40013324745385764⟩), (true, ⟨false, 39999483558274981⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16239386], [0, 0, 0, 16193130], [0, 0, 0, 16146874], [0, 0, 0, 16100617], [0, 0, 0, 16054361]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15654537], [0, 0, 0, 15608281], [0, 0, 0, 15562024], [0, 0, 0, 15515768], [0, 0, 0, 15469511]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11676822], [0, 0, 0, 11642432], [0, 0, 0, 11608042], [0, 0, 0, 11573652], [0, 0, 0, 11539262]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15469511], [0, 0, 0, 15423255], [0, 0, 0, 15376999], [0, 0, 0, 15330742], [0, 0, 0, 15284486]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11539262], [0, 0, 0, 11504872], [0, 0, 0, 11470482], [0, 0, 0, 11436092], [0, 0, 0, 11401702]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 70805209454731367⟩), (false, ⟨false, 63177426850677958⟩), (false, ⟨false, 59363535548651253⟩), (false, ⟨false, 58410062723144577⟩), (false, ⟨false, 58171694516767908⟩), (false, ⟨false, 58112102465173740⟩), (false, ⟨false, 58082306439376656⟩), (false, ⟨false, 58067408426478114⟩), (true, ⟨false, 46992698970249939⟩), (true, ⟨false, 45085753319236586⟩), (true, ⟨false, 44609016906483248⟩), (true, ⟨false, 44579220880686164⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11625784], [0, 0, 0, 11488224], [0, 0, 0, 11350663], [0, 0, 0, 11213103], [0, 0, 0, 11075543]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)))

private theorem ok_bn_p39_404 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_404 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_405 : SlimCountTreeJ := .split 3 t_bn_p39_403 t_bn_p39_404

private theorem ok_bn_p39_405 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_405 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_403 ok_bn_p39_404

private def t_bn_p39_406 : SlimCountTreeJ := .split 2 t_bn_p39_400 t_bn_p39_405

private theorem ok_bn_p39_406 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_131 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_406 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_400 ok_bn_p39_405

private def t_bn_p39_407 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p39_407 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_407 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_408 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17468733], [0, 0, 0, 17422828], [0, 0, 0, 17376922], [0, 0, 0, 17331017], [0, 0, 0, 17285111]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 54933557174777098⟩), (false, ⟨false, 54323184317279575⟩), (false, ⟨false, 54170591102905194⟩), (false, ⟨false, 54151516951108396⟩), (false, ⟨false, 54141979875209997⟩), (true, ⟨false, 39021528324618728⟩), (true, ⟨false, 33517660810175729⟩), (true, ⟨false, 30765727052954230⟩), (true, ⟨false, 30593731193127886⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17908377], [0, 0, 0, 17862472], [0, 0, 0, 17816566], [0, 0, 0, 17770661], [0, 0, 0, 17724755]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64915912948186464⟩), (false, ⟨false, 58310006542438203⟩), (false, ⟨false, 58206789254848386⟩), (false, ⟨false, 58155180611053477⟩), (false, ⟨false, 58142278450104750⟩), (true, ⟨false, 46783187305001052⟩), (true, ⟨false, 44878269717615018⟩), (true, ⟨false, 44402040320768509⟩), (true, ⟨false, 44342511646162695⟩), (true, ⟨false, 44312747308859788⟩), (true, ⟨false, 44297865140208335⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13062743], [0, 0, 0, 13028614], [0, 0, 0, 12994485], [0, 0, 0, 12960356], [0, 0, 0, 12926226]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65189672572226211⟩), (false, ⟨false, 58720645978497823⟩), (false, ⟨false, 55486132681633629⟩), (false, ⟨false, 54677504357417580⟩), (false, ⟨false, 54273190195309556⟩), (false, ⟨false, 54172111654782550⟩), (false, ⟨false, 54146842019650798⟩), (true, ⟨false, 45365703259611531⟩), (true, ⟨false, 41820747635515931⟩), (true, ⟨false, 40934508729492031⟩), (true, ⟨false, 40491389276480081⟩), (true, ⟨false, 40380609413227093⟩), (true, ⟨false, 40325219481600599⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13104010], [0, 0, 0, 13069881], [0, 0, 0, 13035752], [0, 0, 0, 13001623], [0, 0, 0, 12967493]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64915912948186464⟩), (false, ⟨false, 58310006542438203⟩), (false, ⟨false, 58206789254848386⟩), (false, ⟨false, 58155180611053477⟩), (false, ⟨false, 58142278450104750⟩), (true, ⟨false, 46783187305001052⟩), (true, ⟨false, 44878269717615018⟩), (true, ⟨false, 44402040320768509⟩), (true, ⟨false, 44342511646162695⟩), (true, ⟨false, 44312747308859788⟩), (true, ⟨false, 44297865140208335⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12926226], [0, 0, 0, 12892097], [0, 0, 0, 12857968], [0, 0, 0, 12823839], [0, 0, 0, 12789709]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65189672572226211⟩), (false, ⟨false, 58720645978497823⟩), (false, ⟨false, 55486132681633629⟩), (false, ⟨false, 54677504357417580⟩), (false, ⟨false, 54273190195309556⟩), (false, ⟨false, 54172111654782550⟩), (false, ⟨false, 54146842019650798⟩), (true, ⟨false, 45365703259611531⟩), (true, ⟨false, 41820747635515931⟩), (true, ⟨false, 40934508729492031⟩), (true, ⟨false, 40491389276480081⟩), (true, ⟨false, 40380609413227093⟩), (true, ⟨false, 40325219481600599⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12967493], [0, 0, 0, 12933364], [0, 0, 0, 12899235], [0, 0, 0, 12865106], [0, 0, 0, 12830976]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64915912948186464⟩), (false, ⟨false, 58310006542438203⟩), (false, ⟨false, 58206789254848386⟩), (false, ⟨false, 58155180611053477⟩), (false, ⟨false, 58142278450104750⟩), (true, ⟨false, 46783187305001052⟩), (true, ⟨false, 44878269717615018⟩), (true, ⟨false, 44402040320768509⟩), (true, ⟨false, 44342511646162695⟩), (true, ⟨false, 44312747308859788⟩), (true, ⟨false, 44297865140208335⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17202811], [0, 0, 0, 17156905], [0, 0, 0, 17110999], [0, 0, 0, 17065094], [0, 0, 0, 17019188]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65189672572226211⟩), (false, ⟨false, 58720645978497823⟩), (false, ⟨false, 55486132681633629⟩), (false, ⟨false, 54677504357417580⟩), (false, ⟨false, 54273190195309556⟩), (false, ⟨false, 54172111654782550⟩), (false, ⟨false, 54146842019650798⟩), (true, ⟨false, 45365703259611531⟩), (true, ⟨false, 41820747635515931⟩), (true, ⟨false, 40934508729492031⟩), (true, ⟨false, 40491389276480081⟩), (true, ⟨false, 40380609413227093⟩), (true, ⟨false, 40325219481600599⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12830976], [0, 0, 0, 12796847], [0, 0, 0, 12762718], [0, 0, 0, 12728589], [0, 0, 0, 12694459]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_408 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨16, 64⟩, uShiftU := ⟨17, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_408 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_409 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64915912948186464⟩), (false, ⟨false, 58310006542438203⟩), (false, ⟨false, 58206789254848386⟩), (false, ⟨false, 58155180611053477⟩), (false, ⟨false, 58142278450104750⟩), (true, ⟨false, 46783187305001052⟩), (true, ⟨false, 44878269717615018⟩), (true, ⟨false, 44402040320768509⟩), (true, ⟨false, 44342511646162695⟩), (true, ⟨false, 44312747308859788⟩), (true, ⟨false, 44297865140208335⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17019188], [0, 0, 0, 16973283], [0, 0, 0, 16927377], [0, 0, 0, 16881472], [0, 0, 0, 16835566]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65189672572226211⟩), (false, ⟨false, 58720645978497823⟩), (false, ⟨false, 55486132681633629⟩), (false, ⟨false, 54677504357417580⟩), (false, ⟨false, 54273190195309556⟩), (false, ⟨false, 54172111654782550⟩), (false, ⟨false, 54146842019650798⟩), (true, ⟨false, 45365703259611531⟩), (true, ⟨false, 41820747635515931⟩), (true, ⟨false, 40934508729492031⟩), (true, ⟨false, 40491389276480081⟩), (true, ⟨false, 40380609413227093⟩), (true, ⟨false, 40325219481600599⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12694459], [0, 0, 0, 12660330], [0, 0, 0, 12626201], [0, 0, 0, 12592072], [0, 0, 0, 12557943]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64915912948186464⟩), (false, ⟨false, 58310006542438203⟩), (false, ⟨false, 58206789254848386⟩), (false, ⟨false, 58155180611053477⟩), (false, ⟨false, 58142278450104750⟩), (true, ⟨false, 46783187305001052⟩), (true, ⟨false, 44878269717615018⟩), (true, ⟨false, 44402040320768509⟩), (true, ⟨false, 44342511646162695⟩), (true, ⟨false, 44312747308859788⟩), (true, ⟨false, 44297865140208335⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16835566], [0, 0, 0, 16789661], [0, 0, 0, 16743755], [0, 0, 0, 16697849], [0, 0, 0, 16651944]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65189672572226211⟩), (false, ⟨false, 58720645978497823⟩), (false, ⟨false, 55486132681633629⟩), (false, ⟨false, 54677504357417580⟩), (false, ⟨false, 54273190195309556⟩), (false, ⟨false, 54172111654782550⟩), (false, ⟨false, 54146842019650798⟩), (true, ⟨false, 45365703259611531⟩), (true, ⟨false, 41820747635515931⟩), (true, ⟨false, 40934508729492031⟩), (true, ⟨false, 40491389276480081⟩), (true, ⟨false, 40380609413227093⟩), (true, ⟨false, 40325219481600599⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12557943], [0, 0, 0, 12523813], [0, 0, 0, 12489684], [0, 0, 0, 12455555], [0, 0, 0, 12421426]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64915912948186464⟩), (false, ⟨false, 58310006542438203⟩), (false, ⟨false, 58206789254848386⟩), (false, ⟨false, 58155180611053477⟩), (false, ⟨false, 58142278450104750⟩), (true, ⟨false, 46783187305001052⟩), (true, ⟨false, 44878269717615018⟩), (true, ⟨false, 44402040320768509⟩), (true, ⟨false, 44342511646162695⟩), (true, ⟨false, 44312747308859788⟩), (true, ⟨false, 44297865140208335⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16651944], [0, 0, 0, 16606038], [0, 0, 0, 16560133], [0, 0, 0, 16514227], [0, 0, 0, 16468322]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65189672572226211⟩), (false, ⟨false, 58720645978497823⟩), (false, ⟨false, 55486132681633629⟩), (false, ⟨false, 54677504357417580⟩), (false, ⟨false, 54273190195309556⟩), (false, ⟨false, 54172111654782550⟩), (false, ⟨false, 54146842019650798⟩), (true, ⟨false, 45365703259611531⟩), (true, ⟨false, 41820747635515931⟩), (true, ⟨false, 40934508729492031⟩), (true, ⟨false, 40491389276480081⟩), (true, ⟨false, 40380609413227093⟩), (true, ⟨false, 40325219481600599⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12421426], [0, 0, 0, 12387296], [0, 0, 0, 12353167], [0, 0, 0, 12319038], [0, 0, 0, 12284909]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11993833], [0, 0, 0, 11959704], [0, 0, 0, 11925575], [0, 0, 0, 11891445], [0, 0, 0, 11857316]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65189672572226211⟩), (false, ⟨false, 58720645978497823⟩), (false, ⟨false, 55486132681633629⟩), (false, ⟨false, 54677504357417580⟩), (false, ⟨false, 54273190195309556⟩), (false, ⟨false, 54172111654782550⟩), (false, ⟨false, 54146842019650798⟩), (true, ⟨false, 45365703259611531⟩), (true, ⟨false, 41820747635515931⟩), (true, ⟨false, 40934508729492031⟩), (true, ⟨false, 40491389276480081⟩), (true, ⟨false, 40380609413227093⟩), (true, ⟨false, 40325219481600599⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16523828], [0, 0, 0, 16477922], [0, 0, 0, 16432017], [0, 0, 0, 16386111], [0, 0, 0, 16340206]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_409 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨17, 64⟩, uShiftU := ⟨18, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_409 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_410 : SlimCountTreeJ := .split 3 t_bn_p39_408 t_bn_p39_409

private theorem ok_bn_p39_410 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_410 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨16, 64⟩, uShiftU := ⟨17, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨17, 64⟩, uShiftU := ⟨18, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_408 ok_bn_p39_409

private def t_bn_p39_411 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11857316], [0, 0, 0, 11823187], [0, 0, 0, 11789058], [0, 0, 0, 11754929], [0, 0, 0, 11720799]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65189672572226211⟩), (false, ⟨false, 58720645978497823⟩), (false, ⟨false, 55486132681633629⟩), (false, ⟨false, 54677504357417580⟩), (false, ⟨false, 54273190195309556⟩), (false, ⟨false, 54172111654782550⟩), (false, ⟨false, 54146842019650798⟩), (true, ⟨false, 45365703259611531⟩), (true, ⟨false, 41820747635515931⟩), (true, ⟨false, 40934508729492031⟩), (true, ⟨false, 40491389276480081⟩), (true, ⟨false, 40380609413227093⟩), (true, ⟨false, 40325219481600599⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16340206], [0, 0, 0, 16294300], [0, 0, 0, 16248394], [0, 0, 0, 16202489], [0, 0, 0, 16156583]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11720799], [0, 0, 0, 11686670], [0, 0, 0, 11652541], [0, 0, 0, 11618412], [0, 0, 0, 11584282]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65189672572226211⟩), (false, ⟨false, 58720645978497823⟩), (false, ⟨false, 55486132681633629⟩), (false, ⟨false, 54677504357417580⟩), (false, ⟨false, 54273190195309556⟩), (false, ⟨false, 54172111654782550⟩), (false, ⟨false, 54146842019650798⟩), (true, ⟨false, 45365703259611531⟩), (true, ⟨false, 41820747635515931⟩), (true, ⟨false, 40934508729492031⟩), (true, ⟨false, 40491389276480081⟩), (true, ⟨false, 40380609413227093⟩), (true, ⟨false, 40325219481600599⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16156583], [0, 0, 0, 16110678], [0, 0, 0, 16064772], [0, 0, 0, 16018867], [0, 0, 0, 15972961]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11584282], [0, 0, 0, 11550153], [0, 0, 0, 11516024], [0, 0, 0, 11481895], [0, 0, 0, 11447765]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65189672572226211⟩), (false, ⟨false, 58720645978497823⟩), (false, ⟨false, 55486132681633629⟩), (false, ⟨false, 54677504357417580⟩), (false, ⟨false, 54273190195309556⟩), (false, ⟨false, 54172111654782550⟩), (false, ⟨false, 54146842019650798⟩), (true, ⟨false, 45365703259611531⟩), (true, ⟨false, 41820747635515931⟩), (true, ⟨false, 40934508729492031⟩), (true, ⟨false, 40491389276480081⟩), (true, ⟨false, 40380609413227093⟩), (true, ⟨false, 40325219481600599⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15972961], [0, 0, 0, 15927056], [0, 0, 0, 15881150], [0, 0, 0, 15835244], [0, 0, 0, 15789339]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15397828], [0, 0, 0, 15351922], [0, 0, 0, 15306016], [0, 0, 0, 15260111], [0, 0, 0, 15214205]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65189672572226211⟩), (false, ⟨false, 58720645978497823⟩), (false, ⟨false, 55486132681633629⟩), (false, ⟨false, 54677504357417580⟩), (false, ⟨false, 54273190195309556⟩), (false, ⟨false, 54172111654782550⟩), (false, ⟨false, 54146842019650798⟩), (true, ⟨false, 45365703259611531⟩), (true, ⟨false, 41820747635515931⟩), (true, ⟨false, 40934508729492031⟩), (true, ⟨false, 40491389276480081⟩), (true, ⟨false, 40380609413227093⟩), (true, ⟨false, 40325219481600599⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15789339], [0, 0, 0, 15743433], [0, 0, 0, 15697528], [0, 0, 0, 15651622], [0, 0, 0, 15605717]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_411 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨18, 64⟩, uShiftU := ⟨19, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_411 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_412 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15214205], [0, 0, 0, 15168300], [0, 0, 0, 15122394], [0, 0, 0, 15076489], [0, 0, 0, 15030583]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11349210], [0, 0, 0, 11315081], [0, 0, 0, 11280952], [0, 0, 0, 11246823], [0, 0, 0, 11212694]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15030583], [0, 0, 0, 14984678], [0, 0, 0, 14938772], [0, 0, 0, 14892866], [0, 0, 0, 14846961]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11212694], [0, 0, 0, 11178564], [0, 0, 0, 11144435], [0, 0, 0, 11110306], [0, 0, 0, 11076177]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14846961], [0, 0, 0, 14801055], [0, 0, 0, 14755150], [0, 0, 0, 14709244], [0, 0, 0, 14663339]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11076177], [0, 0, 0, 11042047], [0, 0, 0, 11007918], [0, 0, 0, 10973789], [0, 0, 0, 10939660]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 64902982213423429⟩), (false, ⟨false, 61596796326858539⟩), (false, ⟨false, 59943703383576094⟩), (false, ⟨false, 59117156911934872⟩), (false, ⟨false, 58910520294024566⟩), (false, ⟨false, 58807201985069413⟩), (false, ⟨false, 58781372407830625⟩), (false, ⟨false, 58768457619211231⟩), (true, ⟨false, 46790128035693737⟩), (true, ⟨false, 45836269797989487⟩), (true, ⟨false, 45359340679137362⟩), (true, ⟨false, 45120876119711299⟩), (true, ⟨false, 45001643839998268⟩), (true, ⟨false, 44942027700141752⟩), (true, ⟨false, 44912219630213494⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11158012], [0, 0, 0, 11123882], [0, 0, 0, 11089753], [0, 0, 0, 11055624], [0, 0, 0, 11021495]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_412 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨19, 64⟩, uShiftU := ⟨20, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_412 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_413 : SlimCountTreeJ := .split 3 t_bn_p39_411 t_bn_p39_412

private theorem ok_bn_p39_413 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_413 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨18, 64⟩, uShiftU := ⟨19, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨19, 64⟩, uShiftU := ⟨20, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_411 ok_bn_p39_412

private def t_bn_p39_414 : SlimCountTreeJ := .split 3 t_bn_p39_410 t_bn_p39_413

private theorem ok_bn_p39_414 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_414 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_410 ok_bn_p39_413

private def t_bn_p39_415 : SlimCountTreeJ := .split 2 t_bn_p39_407 t_bn_p39_414

private theorem ok_bn_p39_415 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_132 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_415 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_407 ok_bn_p39_414

private def t_bn_p39_416 : SlimCountTreeJ := .split 0 t_bn_p39_406 t_bn_p39_415

private theorem ok_bn_p39_416 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_416 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_131_eq pc_bn_p39_132_eq ok_bn_p39_406 ok_bn_p39_415

private def t_bn_p39_417 : SlimCountTreeJ := .split 1 t_bn_p39_399 t_bn_p39_416

private theorem ok_bn_p39_417 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_417 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_399 ok_bn_p39_416

private def t_bn_p39_418 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14492938], [0, 0, 0, 14122887], [0, 0, 0, 13752836], [0, 0, 0, 13382785], [0, 0, 0, 13012734]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14428594], [0, 0, 0, 14061349], [0, 0, 0, 13694105], [0, 0, 0, 13326860], [0, 0, 0, 12959616]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p39_418 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_418 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_419 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70805209454731367⟩), (false, ⟨false, 63177426850677958⟩), (false, ⟨false, 59363535548651253⟩), (false, ⟨false, 58410062723144577⟩), (false, ⟨false, 58171694516767908⟩), (false, ⟨false, 58112102465173740⟩), (false, ⟨false, 58082306439376656⟩), (false, ⟨false, 58067408426478114⟩), (true, ⟨false, 46992698970249939⟩), (true, ⟨false, 45085753319236586⟩), (true, ⟨false, 44609016906483248⟩), (true, ⟨false, 44579220880686164⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14897169], [0, 0, 0, 14157067], [0, 0, 0, 13416965], [0, 0, 0, 12676863], [0, 0, 0, 11936761]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71013946984448746⟩), (false, ⟨false, 63383081082814748⟩), (false, ⟨false, 59567648131997749⟩), (false, ⟨false, 59090719013145624⟩), (false, ⟨false, 58852254453719561⟩), (false, ⟨false, 58792638313863045⟩), (false, ⟨false, 58777734278898916⟩), (true, ⟨false, 46790128035693737⟩), (true, ⟨false, 45836269797989487⟩), (true, ⟨false, 45359340679137362⟩), (true, ⟨false, 45120876119711299⟩), (true, ⟨false, 45001643839998268⟩), (true, ⟨false, 44942027700141752⟩), (true, ⟨false, 44912219630213494⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11021495], [0, 0, 0, 10475427], [0, 0, 0, 9929359], [0, 0, 0, 9383291], [0, 0, 0, 8837224]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p39_419 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_419 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_420 : SlimCountTreeJ := .split 1 t_bn_p39_418 t_bn_p39_419

private theorem ok_bn_p39_420 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_420 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_418 ok_bn_p39_419

private def t_bn_p39_421 : SlimCountTreeJ := .split 3 t_bn_p39_417 t_bn_p39_420

private theorem ok_bn_p39_421 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_421 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_417 ok_bn_p39_420

private def t_bn_p39_422 : SlimCountTreeJ :=
  (.split 2 (.split 0 .leafJointInward (.split 4 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17294275], [0, 0, 0, 15825298], [0, 0, 0, 14356320], [0, 0, 0, 12887342], [0, 0, 0, 11418364]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p39_422 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_422 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_423 : SlimCountTreeJ :=
  (.split 2 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p39_423 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨13553, 400000⟩, a0U := ⟨27106, 400000⟩ } t_bn_p39_423 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_424 : SlimCountTreeJ := .split 4 t_bn_p39_422 t_bn_p39_423

private theorem ok_bn_p39_424 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_424 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨13553, 400000⟩, a0U := ⟨27106, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_422 ok_bn_p39_423

private def t_bn_p39_425 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_425 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ } t_bn_p39_425 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_426 : SlimCountTreeJ := .split 4 t_bn_p39_424 t_bn_p39_425

private theorem ok_bn_p39_426 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_426 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_424 ok_bn_p39_425

private def t_bn_p39_427 : SlimCountTreeJ := .split 2 t_bn_p39_421 t_bn_p39_426

private theorem ok_bn_p39_427 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_427 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_421 ok_bn_p39_426

private def t_bn_p39_428 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 73281143427087542⟩), (false, ⟨false, 65128759463225791⟩), (false, ⟨false, 63090663472260353⟩), (false, ⟨false, 62835901473389673⟩), (false, ⟨false, 62708520473954333⟩), (false, ⟨false, 62676675224095498⟩), (false, ⟨false, 62660752599166080⟩), (true, ⟨false, 64312217599876224⟩), (true, ⟨false, 56159833636014473⟩), (true, ⟨false, 52083641654083597⟩), (true, ⟨false, 50045545663118159⟩), (true, ⟨false, 49026497667635440⟩), (true, ⟨false, 48771735668764760⟩), (true, ⟨false, 48644354669329420⟩), (true, ⟨false, 48580664169611750⟩), (true, ⟨false, 48548818919752915⟩), (true, ⟨false, 48532896294823498⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13084326], [0, 0, 0, 12813443], [0, 0, 0, 12542560], [0, 0, 0, 12271677], [0, 0, 0, 12000794]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15766369], [0, 0, 0, 15402018], [0, 0, 0, 15037667], [0, 0, 0, 14673316], [0, 0, 0, 14308965]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11759570], [0, 0, 0, 11488687], [0, 0, 0, 11217804], [0, 0, 0, 10946921], [0, 0, 0, 10676038]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p39_428 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_428 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_429 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 73476265282705724⟩), (false, ⟨false, 65322892661109686⟩), (false, ⟨false, 63284549505710676⟩), (false, ⟨false, 63252700393907566⟩), (true, ⟨false, 64121050375195188⟩), (true, ⟨false, 55967677753599150⟩), (true, ⟨false, 51890991442801131⟩), (true, ⟨false, 49852648287402122⟩), (true, ⟨false, 48833476709702617⟩), (true, ⟨false, 48801627597899507⟩), (true, ⟨false, 48785703041997952⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13006982], [0, 0, 0, 12738313], [0, 0, 0, 12469644], [0, 0, 0, 12200975], [0, 0, 0, 11932305]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15701050], [0, 0, 0, 15338747], [0, 0, 0, 14976443], [0, 0, 0, 14614140], [0, 0, 0, 14251837]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15658272], [0, 0, 0, 15297464], [0, 0, 0, 14936656], [0, 0, 0, 14575847], [0, 0, 0, 14215039]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 73476265282705724⟩), (false, ⟨false, 65322892661109686⟩), (false, ⟨false, 63284549505710676⟩), (false, ⟨false, 63252700393907566⟩), (true, ⟨false, 64121050375195188⟩), (true, ⟨false, 55967677753599150⟩), (true, ⟨false, 51890991442801131⟩), (true, ⟨false, 49852648287402122⟩), (true, ⟨false, 48833476709702617⟩), (true, ⟨false, 48801627597899507⟩), (true, ⟨false, 48785703041997952⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16049559], [0, 0, 0, 15688185], [0, 0, 0, 15326811], [0, 0, 0, 14965437], [0, 0, 0, 14604063]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_429 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_429 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_430 : SlimCountTreeJ := .split 0 t_bn_p39_428 t_bn_p39_429

private theorem ok_bn_p39_430 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_430 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_428 ok_bn_p39_429

private def t_bn_p39_431 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 71205016018621536⟩), (false, ⟨false, 63583286950708849⟩), (false, ⟨false, 59772422416752506⟩), (false, ⟨false, 58819706283263420⟩), (false, ⟨false, 58804820093677653⟩), (true, ⟨false, 46580785334078324⟩), (true, ⟨false, 44675353067100152⟩), (true, ⟨false, 44615808308757084⟩), (true, ⟨false, 44586035929585550⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13125075], [0, 0, 0, 12854192], [0, 0, 0, 12583309], [0, 0, 0, 12312426], [0, 0, 0, 12041543]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.split 3 (.split 3 (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17376141], [0, 0, 0, 17330597], [0, 0, 0, 17285053], [0, 0, 0, 17239509], [0, 0, 0, 17193965]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 54933557174777098⟩), (false, ⟨false, 54857260567589907⟩), (false, ⟨false, 54819112263996312⟩), (true, ⟨false, 38911828091605211⟩), (true, ⟨false, 33380535518908833⟩), (true, ⟨false, 31997712375734738⟩), (true, ⟨false, 31306300804147691⟩), (true, ⟨false, 31133447911250929⟩), (true, ⟨false, 31047021464802548⟩), (true, ⟨false, 31003808241578357⟩), (true, ⟨false, 30993004935772309⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17806236], [0, 0, 0, 17760693], [0, 0, 0, 17715149], [0, 0, 0, 17669605], [0, 0, 0, 17624061]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17193965], [0, 0, 0, 17148422], [0, 0, 0, 17102878], [0, 0, 0, 17057334], [0, 0, 0, 17011790]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 54933557174777098⟩), (false, ⟨false, 54857260567589907⟩), (false, ⟨false, 54819112263996312⟩), (true, ⟨false, 38911828091605211⟩), (true, ⟨false, 33380535518908833⟩), (true, ⟨false, 31997712375734738⟩), (true, ⟨false, 31306300804147691⟩), (true, ⟨false, 31133447911250929⟩), (true, ⟨false, 31047021464802548⟩), (true, ⟨false, 31003808241578357⟩), (true, ⟨false, 30993004935772309⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17624061], [0, 0, 0, 17578517], [0, 0, 0, 17532973], [0, 0, 0, 17487429], [0, 0, 0, 17441885]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 54946078969422961⟩), (false, ⟨false, 54835265983126126⟩), (false, ⟨false, 54821414359839021⟩), (true, ⟨false, 45154782292809254⟩), (true, ⟨false, 41608766731310559⟩), (true, ⟨false, 40722262840935885⟩), (true, ⟨false, 40611449854639050⟩), (true, ⟨false, 40597598231351945⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12895241], [0, 0, 0, 12827520], [0, 0, 0, 12759800], [0, 0, 0, 12692079], [0, 0, 0, 12624358]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 54946078969422961⟩), (false, ⟨false, 54835265983126126⟩), (false, ⟨false, 54821414359839021⟩), (true, ⟨false, 45154782292809254⟩), (true, ⟨false, 41608766731310559⟩), (true, ⟨false, 40722262840935885⟩), (true, ⟨false, 40611449854639050⟩), (true, ⟨false, 40597598231351945⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12624358], [0, 0, 0, 12488917], [0, 0, 0, 12353476], [0, 0, 0, 12218034], [0, 0, 0, 12082593]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 71205016018621536⟩), (false, ⟨false, 63583286950708849⟩), (false, ⟨false, 59772422416752506⟩), (false, ⟨false, 58819706283263420⟩), (false, ⟨false, 58804820093677653⟩), (true, ⟨false, 46580785334078324⟩), (true, ⟨false, 44675353067100152⟩), (true, ⟨false, 44615808308757084⟩), (true, ⟨false, 44586035929585550⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16196489], [0, 0, 0, 15832138], [0, 0, 0, 15467787], [0, 0, 0, 15103436], [0, 0, 0, 14739084]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54946078969422961⟩), (false, ⟨false, 54835265983126126⟩), (false, ⟨false, 54821414359839021⟩), (true, ⟨false, 45154782292809254⟩), (true, ⟨false, 41608766731310559⟩), (true, ⟨false, 40722262840935885⟩), (true, ⟨false, 40611449854639050⟩), (true, ⟨false, 40597598231351945⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16251703], [0, 0, 0, 15887351], [0, 0, 0, 15523000], [0, 0, 0, 15158649], [0, 0, 0, 14794298]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)))))

private theorem ok_bn_p39_431 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_431 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_432 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))

private theorem ok_bn_p39_432 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_432 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_433 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65013868259959849⟩), (false, ⟨false, 61735403885029064⟩), (false, ⟨false, 60096171697563672⟩), (false, ⟨false, 59686363650697324⟩), (false, ⟨false, 59481459627264150⟩), (false, ⟨false, 59430233621405856⟩), (false, ⟨false, 59404620618476709⟩), (true, ⟨false, 46379093727762451⟩), (true, ⟨false, 45426251423752401⟩), (true, ⟨false, 44949830271747376⟩), (true, ⟨false, 44830724983746119⟩), (true, ⟨false, 44815836822745962⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12913224], [0, 0, 0, 12879640], [0, 0, 0, 12846057], [0, 0, 0, 12812473], [0, 0, 0, 12778889]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 71408726353272835⟩), (false, ⟨false, 63785987921192435⟩), (false, ⟨false, 59974618705152235⟩), (false, ⟨false, 59498197553147210⟩), (false, ⟨false, 59438644909146581⟩), (false, ⟨false, 59408868587146267⟩), (true, ⟨false, 46379093727762451⟩), (true, ⟨false, 45426251423752401⟩), (true, ⟨false, 44949830271747376⟩), (true, ⟨false, 44830724983746119⟩), (true, ⟨false, 44815836822745962⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12778889], [0, 0, 0, 12711722], [0, 0, 0, 12644555], [0, 0, 0, 12577388], [0, 0, 0, 12510220]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 71408726353272835⟩), (false, ⟨false, 63785987921192435⟩), (false, ⟨false, 59974618705152235⟩), (false, ⟨false, 59498197553147210⟩), (false, ⟨false, 59438644909146581⟩), (false, ⟨false, 59408868587146267⟩), (true, ⟨false, 46379093727762451⟩), (true, ⟨false, 45426251423752401⟩), (true, ⟨false, 44949830271747376⟩), (true, ⟨false, 44830724983746119⟩), (true, ⟨false, 44815836822745962⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12510220], [0, 0, 0, 12375886], [0, 0, 0, 12241551], [0, 0, 0, 12107216], [0, 0, 0, 11972882]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p39_433 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨319022, 2000000⟩, lamU := ⟨333523, 2000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_433 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_434 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17278505], [0, 0, 0, 17233333], [0, 0, 0, 17188162], [0, 0, 0, 17142990], [0, 0, 0, 17097818]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 55543930032274621⟩), (false, ⟨false, 55467633425087430⟩), (false, ⟨false, 55448559273290632⟩), (true, ⟨false, 38804680007014885⟩), (true, ⟨false, 33246600413170925⟩), (true, ⟨false, 31857080514709935⟩), (true, ⟨false, 31509700540094687⟩), (true, ⟨false, 31422855546440875⟩), (true, ⟨false, 31379433049613969⟩), (true, ⟨false, 31368577425407242⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13158797], [0, 0, 0, 13125213], [0, 0, 0, 13091629], [0, 0, 0, 13058046], [0, 0, 0, 13024462]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17097818], [0, 0, 0, 17052647], [0, 0, 0, 17007475], [0, 0, 0, 16962303], [0, 0, 0, 16917131]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 55543930032274621⟩), (false, ⟨false, 55467633425087430⟩), (false, ⟨false, 55448559273290632⟩), (true, ⟨false, 38804680007014885⟩), (true, ⟨false, 33246600413170925⟩), (true, ⟨false, 31857080514709935⟩), (true, ⟨false, 31509700540094687⟩), (true, ⟨false, 31422855546440875⟩), (true, ⟨false, 31379433049613969⟩), (true, ⟨false, 31368577425407242⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13024462], [0, 0, 0, 12990879], [0, 0, 0, 12957295], [0, 0, 0, 12923711], [0, 0, 0, 12890128]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16917131], [0, 0, 0, 16871960], [0, 0, 0, 16826788], [0, 0, 0, 16781616], [0, 0, 0, 16736444]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 55543930032274621⟩), (false, ⟨false, 55467633425087430⟩), (false, ⟨false, 55448559273290632⟩), (true, ⟨false, 38804680007014885⟩), (true, ⟨false, 33246600413170925⟩), (true, ⟨false, 31857080514709935⟩), (true, ⟨false, 31509700540094687⟩), (true, ⟨false, 31422855546440875⟩), (true, ⟨false, 31379433049613969⟩), (true, ⟨false, 31368577425407242⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17337878], [0, 0, 0, 17292706], [0, 0, 0, 17247535], [0, 0, 0, 17202363], [0, 0, 0, 17157191]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16736444], [0, 0, 0, 16691273], [0, 0, 0, 16646101], [0, 0, 0, 16600929], [0, 0, 0, 16555758]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 56154302889772145⟩), (false, ⟨false, 55543930032274621⟩), (false, ⟨false, 55467633425087430⟩), (false, ⟨false, 55448559273290632⟩), (true, ⟨false, 38804680007014885⟩), (true, ⟨false, 33246600413170925⟩), (true, ⟨false, 31857080514709935⟩), (true, ⟨false, 31509700540094687⟩), (true, ⟨false, 31422855546440875⟩), (true, ⟨false, 31379433049613969⟩), (true, ⟨false, 31368577425407242⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17157191], [0, 0, 0, 17112019], [0, 0, 0, 17066848], [0, 0, 0, 17021676], [0, 0, 0, 16976504]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 69342381415417673⟩), (false, ⟨false, 62249322307829926⟩), (false, ⟨false, 58702792754036053⟩), (false, ⟨false, 56929527977139116⟩), (false, ⟨false, 56042895588690648⟩), (false, ⟨false, 55599579394466414⟩), (false, ⟨false, 55488750345910355⟩), (false, ⟨false, 55461043083771340⟩), (false, ⟨false, 55447189452701833⟩), (true, ⟨false, 44944598061990035⟩), (true, ⟨false, 41398068508196161⟩), (true, ⟨false, 40954752313971926⟩), (true, ⟨false, 40843923265415867⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12550800], [0, 0, 0, 12416465], [0, 0, 0, 12282131], [0, 0, 0, 12147796], [0, 0, 0, 12013462]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)))

private theorem ok_bn_p39_434 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨333523, 2000000⟩, lamU := ⟨348024, 2000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_434 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_435 : SlimCountTreeJ := .split 1 t_bn_p39_433 t_bn_p39_434

private theorem ok_bn_p39_435 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_435 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨319022, 2000000⟩, lamU := ⟨333523, 2000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨333523, 2000000⟩, lamU := ⟨348024, 2000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_433 ok_bn_p39_434

private def t_bn_p39_436 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 71408726353272835⟩), (false, ⟨false, 63785987921192435⟩), (false, ⟨false, 59974618705152235⟩), (false, ⟨false, 59498197553147210⟩), (false, ⟨false, 59438644909146581⟩), (false, ⟨false, 59408868587146267⟩), (true, ⟨false, 46379093727762451⟩), (true, ⟨false, 45426251423752401⟩), (true, ⟨false, 44949830271747376⟩), (true, ⟨false, 44830724983746119⟩), (true, ⟨false, 44815836822745962⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16104136], [0, 0, 0, 15742762], [0, 0, 0, 15381388], [0, 0, 0, 15020015], [0, 0, 0, 14658641]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69342381415417673⟩), (false, ⟨false, 62249322307829926⟩), (false, ⟨false, 58702792754036053⟩), (false, ⟨false, 56929527977139116⟩), (false, ⟨false, 56042895588690648⟩), (false, ⟨false, 55599579394466414⟩), (false, ⟨false, 55488750345910355⟩), (false, ⟨false, 55461043083771340⟩), (false, ⟨false, 55447189452701833⟩), (true, ⟨false, 44944598061990035⟩), (true, ⟨false, 41398068508196161⟩), (true, ⟨false, 40954752313971926⟩), (true, ⟨false, 40843923265415867⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12013462], [0, 0, 0, 11744792], [0, 0, 0, 11476123], [0, 0, 0, 11207454], [0, 0, 0, 10938785]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p39_436 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_436 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_437 : SlimCountTreeJ := .split 3 t_bn_p39_435 t_bn_p39_436

private theorem ok_bn_p39_437 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_437 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_435 ok_bn_p39_436

private def t_bn_p39_438 : SlimCountTreeJ := .split 2 t_bn_p39_432 t_bn_p39_437

private theorem ok_bn_p39_438 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_438 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_432 ok_bn_p39_437

private def t_bn_p39_439 : SlimCountTreeJ := .split 0 t_bn_p39_431 t_bn_p39_438

private theorem ok_bn_p39_439 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_439 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_431 ok_bn_p39_438

private def t_bn_p39_440 : SlimCountTreeJ := .split 1 t_bn_p39_430 t_bn_p39_439

private theorem ok_bn_p39_440 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_440 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_430 ok_bn_p39_439

private def t_bn_p39_441 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14359816], [0, 0, 0, 13995464], [0, 0, 0, 13631113], [0, 0, 0, 13266762], [0, 0, 0, 12902411]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p39_441 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_441 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_442 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.split 3 (.split 3 (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14410604], [0, 0, 0, 14365060], [0, 0, 0, 14319517], [0, 0, 0, 14273973], [0, 0, 0, 14228429]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 10751512], [0, 0, 0, 10717652], [0, 0, 0, 10683791], [0, 0, 0, 10649931], [0, 0, 0, 10616071]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 64951392129583270⟩), (false, ⟨false, 61657308722058341⟩), (false, ⟨false, 60010267018295876⟩), (false, ⟨false, 59598506592355260⟩), (false, ⟨false, 59495566485870106⟩), (false, ⟨false, 59444096432627529⟩), (false, ⟨false, 59431228919316884⟩), (true, ⟨false, 46588377545708952⟩), (true, ⟨false, 45634265844712657⟩), (true, ⟨false, 45395737919463583⟩), (true, ⟨false, 45276473956839046⟩), (true, ⟨false, 45216841975526778⟩), (true, ⟨false, 45201933980198711⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10829002], [0, 0, 0, 10795142], [0, 0, 0, 10761281], [0, 0, 0, 10727421], [0, 0, 0, 10693561]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 71219752887106242⟩), (false, ⟨false, 63586859279135889⟩), (false, ⟨false, 59770412475150712⟩), (false, ⟨false, 59531884549901638⟩), (false, ⟨false, 59472252568589369⟩), (false, ⟨false, 59442436577933235⟩), (false, ⟨false, 59427528582605168⟩), (true, ⟨false, 46588377545708952⟩), (true, ⟨false, 45634265844712657⟩), (true, ⟨false, 45395737919463583⟩), (true, ⟨false, 45276473956839046⟩), (true, ⟨false, 45216841975526778⟩), (true, ⟨false, 45201933980198711⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10693561], [0, 0, 0, 10625840], [0, 0, 0, 10558119], [0, 0, 0, 10490398], [0, 0, 0, 10422678]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 71219752887106242⟩), (false, ⟨false, 63586859279135889⟩), (false, ⟨false, 59770412475150712⟩), (false, ⟨false, 59531884549901638⟩), (false, ⟨false, 59472252568589369⟩), (false, ⟨false, 59442436577933235⟩), (false, ⟨false, 59427528582605168⟩), (true, ⟨false, 46588377545708952⟩), (true, ⟨false, 45634265844712657⟩), (true, ⟨false, 45395737919463583⟩), (true, ⟨false, 45276473956839046⟩), (true, ⟨false, 45216841975526778⟩), (true, ⟨false, 45201933980198711⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14019033], [0, 0, 0, 13836857], [0, 0, 0, 13654681], [0, 0, 0, 13472506], [0, 0, 0, 13290330]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 71219752887106242⟩), (false, ⟨false, 63586859279135889⟩), (false, ⟨false, 59770412475150712⟩), (false, ⟨false, 59531884549901638⟩), (false, ⟨false, 59472252568589369⟩), (false, ⟨false, 59442436577933235⟩), (false, ⟨false, 59427528582605168⟩), (true, ⟨false, 46588377545708952⟩), (true, ⟨false, 45634265844712657⟩), (true, ⟨false, 45395737919463583⟩), (true, ⟨false, 45276473956839046⟩), (true, ⟨false, 45216841975526778⟩), (true, ⟨false, 45201933980198711⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13290330], [0, 0, 0, 12925979], [0, 0, 0, 12561628], [0, 0, 0, 12197277], [0, 0, 0, 11832925]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_442 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_442 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_443 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.split 3 (.split 3 (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14337132], [0, 0, 0, 14291961], [0, 0, 0, 14246789], [0, 0, 0, 14201617], [0, 0, 0, 14156446]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 10696632], [0, 0, 0, 10663048], [0, 0, 0, 10629464], [0, 0, 0, 10595881], [0, 0, 0, 10562297]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14156446], [0, 0, 0, 14111274], [0, 0, 0, 14066102], [0, 0, 0, 14020930], [0, 0, 0, 13975759]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 10562297], [0, 0, 0, 10528713], [0, 0, 0, 10495130], [0, 0, 0, 10461546], [0, 0, 0, 10427962]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13975759], [0, 0, 0, 13930587], [0, 0, 0, 13885415], [0, 0, 0, 13840244], [0, 0, 0, 13795072]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 10427962], [0, 0, 0, 10394379], [0, 0, 0, 10360795], [0, 0, 0, 10327211], [0, 0, 0, 10293628]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 65000670286475350⟩), (false, ⟨false, 61718906418173441⟩), (false, ⟨false, 60078024484022486⟩), (false, ⟨false, 60026746923580268⟩), (true, ⟨false, 46387331759707958⟩), (true, ⟨false, 45433097147510642⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10501559], [0, 0, 0, 10467975], [0, 0, 0, 10434391], [0, 0, 0, 10400808], [0, 0, 0, 10367224]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 71422765252323573⟩), (false, ⟨false, 63788888354745051⟩), (false, ⟨false, 61880419130350420⟩), (false, ⟨false, 60926184518153105⟩), (false, ⟨false, 60449067212054447⟩), (false, ⟨false, 60210508559005118⟩), (false, ⟨false, 60091229232480454⟩), (false, ⟨false, 60031589569218122⟩), (true, ⟨false, 46387331759707958⟩), (true, ⟨false, 45433097147510642⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10367224], [0, 0, 0, 10232890], [0, 0, 0, 10098555], [0, 0, 0, 9964220], [0, 0, 0, 9829886]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 71422765252323573⟩), (false, ⟨false, 63788888354745051⟩), (false, ⟨false, 61880419130350420⟩), (false, ⟨false, 60926184518153105⟩), (false, ⟨false, 60449067212054447⟩), (false, ⟨false, 60210508559005118⟩), (false, ⟨false, 60091229232480454⟩), (false, ⟨false, 60031589569218122⟩), (true, ⟨false, 46387331759707958⟩), (true, ⟨false, 45433097147510642⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13221697], [0, 0, 0, 12860323], [0, 0, 0, 12498949], [0, 0, 0, 12137576], [0, 0, 0, 11776202]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p39_443 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_443 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_444 : SlimCountTreeJ := .split 0 t_bn_p39_442 t_bn_p39_443

private theorem ok_bn_p39_444 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_444 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_442 ok_bn_p39_443

private def t_bn_p39_445 : SlimCountTreeJ := .split 1 t_bn_p39_441 t_bn_p39_444

private theorem ok_bn_p39_445 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_445 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_441 ok_bn_p39_444

private def t_bn_p39_446 : SlimCountTreeJ := .split 3 t_bn_p39_440 t_bn_p39_445

private theorem ok_bn_p39_446 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_446 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_440 ok_bn_p39_445

private def t_bn_p39_447 : SlimCountTreeJ :=
  (.split 4 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12788394], [0, 0, 0, 11704863], [0, 0, 0, 10621331], [0, 0, 0, 9537800], [0, 0, 0, 8454269]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward))

private theorem ok_bn_p39_447 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_53 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_447 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_448 : SlimCountTreeJ :=
  (.split 4 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12656901], [0, 0, 0, 11582224], [0, 0, 0, 10507547], [0, 0, 0, 9432871], [0, 0, 0, 8358194]⟩) (.active ⟨[9423187, 0, 0, 0], [8348510, 0, 0, 0], [7273834, 0, 0, 0], [6199157, 0, 0, 0], [5124480, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12715354], [0, 0, 0, 11640677], [0, 0, 0, 10566000], [0, 0, 0, 9491323], [0, 0, 0, 8416647]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 34180880019861306⟩), (false, ⟨false, 32960134304866259⟩), (false, ⟨false, 32349761447368735⟩), (false, ⟨false, 32197168232994354⟩), (false, ⟨false, 32120871625807163⟩), (false, ⟨false, 32082723322213568⟩), (false, ⟨false, 32073186246315169⟩), (false, ⟨false, 32068417708365969⟩), (true, ⟨false, 62042895754570291⟩), (true, ⟨false, 55580275771653291⟩), (true, ⟨false, 52348965780194791⟩), (true, ⟨false, 50733310784465541⟩), (true, ⟨false, 49925483286600916⟩), (true, ⟨false, 49723526412134760⟩), (true, ⟨false, 49673037193518221⟩), (true, ⟨false, 49647792584209951⟩), (true, ⟨false, 49635170279555816⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13000648], [0, 0, 0, 11925971], [0, 0, 0, 10851294], [0, 0, 0, 9776617], [0, 0, 0, 8701941]⟩) (.active ⟨[9766934, 0, 0, 0], [8692257, 0, 0, 0], [7617580, 0, 0, 0], [6542904, 0, 0, 0], [5468227, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) .leafJointInward)))

private theorem ok_bn_p39_448 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_54 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_448 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_449 : SlimCountTreeJ := .split 0 t_bn_p39_447 t_bn_p39_448

private theorem ok_bn_p39_449 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_449 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_53_eq pc_bn_p39_54_eq ok_bn_p39_447 ok_bn_p39_448

private def t_bn_p39_450 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_450 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_450 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_451 : SlimCountTreeJ := .split 2 t_bn_p39_449 t_bn_p39_450

private theorem ok_bn_p39_451 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_451 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_449 ok_bn_p39_450

private def t_bn_p39_452 : SlimCountTreeJ :=
  (.split 2 (.split 0 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 48829828599801865⟩), (false, ⟨false, 43946845739821678⟩), (false, ⟨false, 41505354309831585⟩), (false, ⟨false, 40284608594836538⟩), (false, ⟨false, 39979422166087776⟩), (false, ⟨false, 39903125558900585⟩), (false, ⟨false, 39864977255306990⟩), (false, ⟨false, 39845903103510192⟩), (false, ⟨false, 39836366027611793⟩), (true, ⟨false, 48777815863001990⟩), (true, ⟨false, 38986001671344213⟩), (true, ⟨false, 34090094575515325⟩), (true, ⟨false, 31642141027600881⟩), (true, ⟨false, 30418164253643659⟩), (true, ⟨false, 30112170060154353⟩), (true, ⟨false, 30035671511782026⟩)], [(false, ⟨false, 39643240240669217⟩), (false, ⟨false, 39546677347197929⟩), (false, ⟨false, 39498395900462285⟩), (false, ⟨false, 39474255177094463⟩), (false, ⟨false, 39471237586673485⟩), (false, ⟨false, 39469728791462996⟩), (false, ⟨false, 39469540192061684⟩), (true, ⟨false, 29614929495734231⟩), (true, ⟨false, 29509743991722282⟩), (true, ⟨false, 29483447615719295⟩), (true, ⟨false, 29476873521718548⟩), (true, ⟨false, 29473586474718174⟩), (true, ⟨false, 29471942951217987⟩), (true, ⟨false, 29471121189467894⟩), (true, ⟨false, 29470710308592847⟩), (true, ⟨false, 29470504868155324⟩), (false, ⟨false, 39368120864006636⟩), (false, ⟨false, 39342766031992874⟩), (false, ⟨false, 39330088615985993⟩), (false, ⟨false, 39326919261984272⟩), (false, ⟨false, 39325334584983412⟩), (false, ⟨false, 39324542246482982⟩), (false, ⟨false, 39324146077232767⟩), (false, ⟨false, 39323947992607659⟩), (false, ⟨false, 39323848950295105⟩), (true, ⟨false, 29453235031376018⟩), (true, ⟨false, 29448917572181191⟩), (true, ⟨false, 29446758842583778⟩), (true, ⟨false, 29446219160184424⟩), (true, ⟨false, 29445949318984747⟩), (true, ⟨false, 29445881858684828⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.slim (.split 4 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 48829828599801865⟩), (false, ⟨false, 43946845739821678⟩), (false, ⟨false, 41505354309831585⟩), (false, ⟨false, 40894981452334061⟩), (false, ⟨false, 40818684845146870⟩), (false, ⟨false, 40780536541553275⟩), (false, ⟨false, 40761462389756477⟩), (false, ⟨false, 40756693851807277⟩), (true, ⟨false, 48591471368062293⟩), (true, ⟨false, 38706484928934668⟩), (true, ⟨false, 33763991709370855⟩), (true, ⟨false, 31292745099588949⟩), (true, ⟨false, 30674933447143472⟩)], [(false, ⟨false, 40703792883933346⟩), (false, ⟨false, 40677342399996380⟩), (false, ⟨false, 40664117158027897⟩), (false, ⟨false, 40660810847535776⟩), (false, ⟨false, 40659157692289716⟩), (false, ⟨false, 40658331114666686⟩), (false, ⟨false, 40657917825855171⟩), (true, ⟨false, 30443254077476418⟩), (true, ⟨false, 30385334235059654⟩), (true, ⟨false, 30356374313851272⟩), (true, ⟨false, 30341894353247081⟩), (true, ⟨false, 30334654372944986⟩), (true, ⟨false, 30331034382793938⟩), (true, ⟨false, 30329224387718414⟩), (true, ⟨false, 30328319390180652⟩), (true, ⟨false, 30327866891411771⟩), (false, ⟨false, 40608103608792243⟩), (false, ⟨false, 40583196500260779⟩), (false, ⟨false, 40576969723127913⟩), (false, ⟨false, 40573856334561480⟩), (false, ⟨false, 40573077987419871⟩), (false, ⟨false, 40572688813849067⟩), (true, ⟨false, 30316098388274234⟩), (true, ⟨false, 30313156262489849⟩), (true, ⟨false, 30312420731043753⟩), (true, ⟨false, 30312052965320705⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p39_452 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨13553, 400000⟩, a0U := ⟨27106, 400000⟩ } t_bn_p39_452 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_453 : SlimCountTreeJ := .split 4 t_bn_p39_451 t_bn_p39_452

private theorem ok_bn_p39_453 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_453 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨13553, 400000⟩, a0U := ⟨27106, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_451 ok_bn_p39_452

private def t_bn_p39_454 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_454 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ } t_bn_p39_454 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_455 : SlimCountTreeJ := .split 4 t_bn_p39_453 t_bn_p39_454

private theorem ok_bn_p39_455 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_455 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_453 ok_bn_p39_454

private def t_bn_p39_456 : SlimCountTreeJ := .split 2 t_bn_p39_446 t_bn_p39_455

private theorem ok_bn_p39_456 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_456 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_446 ok_bn_p39_455

private def t_bn_p39_457 : SlimCountTreeJ := .split 0 t_bn_p39_427 t_bn_p39_456

private theorem ok_bn_p39_457 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_457 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_427 ok_bn_p39_456

private def t_bn_p39_458 : SlimCountTreeJ := .split 1 t_bn_p39_398 t_bn_p39_457

private theorem ok_bn_p39_458 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_458 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_398 ok_bn_p39_457

private def t_bn_p39_459 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_459 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_459 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_460 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_460 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_460 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_461 : SlimCountTreeJ := .split 3 t_bn_p39_459 t_bn_p39_460

private theorem ok_bn_p39_461 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_461 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_459 ok_bn_p39_460

private def t_bn_p39_462 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p39_462 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_462 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_463 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p39_463 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_463 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_464 : SlimCountTreeJ := .split 3 t_bn_p39_462 t_bn_p39_463

private theorem ok_bn_p39_464 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_464 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_462 ok_bn_p39_463

private def t_bn_p39_465 : SlimCountTreeJ := .split 2 t_bn_p39_461 t_bn_p39_464

private theorem ok_bn_p39_465 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_465 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_461 ok_bn_p39_464

private def t_bn_p39_466 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_466 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_466 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_467 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_467 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_467 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_468 : SlimCountTreeJ := .split 3 t_bn_p39_466 t_bn_p39_467

private theorem ok_bn_p39_468 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_468 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_466 ok_bn_p39_467

private def t_bn_p39_469 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11094679], [0, 0, 0, 10365977], [0, 0, 0, 9637274], [0, 0, 0, 8908572], [0, 0, 0, 8179870]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11046366], [0, 0, 0, 10323619], [0, 0, 0, 9600871], [0, 0, 0, 8878124], [0, 0, 0, 8155376]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_469 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_469 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_470 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_470 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_470 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_471 : SlimCountTreeJ := .split 3 t_bn_p39_469 t_bn_p39_470

private theorem ok_bn_p39_471 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_471 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_469 ok_bn_p39_470

private def t_bn_p39_472 : SlimCountTreeJ := .split 2 t_bn_p39_468 t_bn_p39_471

private theorem ok_bn_p39_472 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_472 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_468 ok_bn_p39_471

private def t_bn_p39_473 : SlimCountTreeJ := .split 0 t_bn_p39_465 t_bn_p39_472

private theorem ok_bn_p39_473 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_473 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_465 ok_bn_p39_472

private def t_bn_p39_474 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11598593], [0, 0, 0, 10858491], [0, 0, 0, 10118389], [0, 0, 0, 9378287], [0, 0, 0, 8638185]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11556246], [0, 0, 0, 10821757], [0, 0, 0, 10087268], [0, 0, 0, 9352779], [0, 0, 0, 8618290]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_474 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_474 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_475 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 1958552], [0, 0, 0, 3009842], [0, 0, 0, 4061131], [0, 0, 0, 5112421], [0, 0, 0, 6163711]⟩) (.active ⟨[0, 0, 0, 1294970], [0, 0, 0, 243680], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3034102], [0, 0, 0, 3414639], [0, 0, 0, 3795176], [0, 0, 0, 4175713], [0, 0, 0, 4556250]⟩) (.active ⟨[0, 0, 0, 208105], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8638185], [0, 0, 0, 7898083], [0, 0, 0, 7157981], [0, 0, 0, 6417879], [0, 0, 0, 5677777]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3023280], [0, 0, 0, 3404912], [0, 0, 0, 3786543], [0, 0, 0, 4168174], [0, 0, 0, 4549806]⟩) (.active ⟨[0, 0, 0, 208694], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8618290], [0, 0, 0, 7883801], [0, 0, 0, 7149312], [0, 0, 0, 6414823], [0, 0, 0, 5680334]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_475 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_475 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_476 : SlimCountTreeJ := .split 3 t_bn_p39_474 t_bn_p39_475

private theorem ok_bn_p39_476 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_476 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_474 ok_bn_p39_475

private def t_bn_p39_477 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11424650], [0, 0, 0, 9955672], [0, 0, 0, 8486694], [0, 0, 0, 7017716], [0, 0, 0, 5548739]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [670585, 0, 0, 0], [2197111, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11448406], [0, 0, 0, 9979428], [0, 0, 0, 8510450], [0, 0, 0, 7041472], [0, 0, 0, 5572494]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [463695, 0, 0, 0], [1990221, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 58456708249220493⟩), (false, ⟨false, 53608496906875742⟩), (false, ⟨false, 51184391235703367⟩), (false, ⟨false, 50881378026806820⟩), (false, ⟨false, 50843501375694751⟩), (false, ⟨false, 50834032212916734⟩), (true, ⟨false, 48968598876938542⟩), (true, ⟨false, 44120387534593791⟩), (true, ⟨false, 42908334699007603⟩), (true, ⟨false, 42605321490111056⟩), (true, ⟨false, 42453814885662782⟩), (true, ⟨false, 42444345722884764⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 11949606], [0, 0, 0, 10475950], [0, 0, 0, 9002294], [0, 0, 0, 7528638], [0, 0, 0, 6054981]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 87005, 0], [0, 0, 453003, 0]⟩))⟩, [], [4, 6], 4, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_477 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_477 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_478 : SlimCountTreeJ := .split 2 t_bn_p39_476 t_bn_p39_477

private theorem ok_bn_p39_478 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_478 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_476 ok_bn_p39_477

private def t_bn_p39_479 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p39_479 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_479 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_480 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11510145], [0, 0, 0, 10781443], [0, 0, 0, 10052741], [0, 0, 0, 9324038], [0, 0, 0, 8595336]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11460355], [0, 0, 0, 10737608], [0, 0, 0, 10014860], [0, 0, 0, 9292112], [0, 0, 0, 8569365]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩))))

private theorem ok_bn_p39_480 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_480 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_481 : SlimCountTreeJ := .split 1 t_bn_p39_479 t_bn_p39_480

private theorem ok_bn_p39_481 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_481 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_479 ok_bn_p39_480

private def t_bn_p39_482 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11699008], [0, 0, 0, 10695320], [0, 0, 0, 9691633], [0, 0, 0, 8687945], [0, 0, 0, 7684257]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11664186], [0, 0, 0, 10668701], [0, 0, 0, 9673215], [0, 0, 0, 8677729], [0, 0, 0, 7682243]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_482 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_482 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_483 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3011137], [0, 0, 0, 3393744], [0, 0, 0, 3776350], [0, 0, 0, 4158957], [0, 0, 0, 4541563]⟩) (.active ⟨[0, 0, 0, 210897], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6390342], [0, 0, 0, 5848577], [0, 0, 0, 5306811], [0, 0, 0, 4765045], [0, 0, 0, 4223280]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 2997688], [0, 0, 0, 3381150], [0, 0, 0, 3764611], [0, 0, 0, 4148073], [0, 0, 0, 4531535]⟩) (.active ⟨[0, 0, 0, 214696], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8569365], [0, 0, 0, 8207991], [0, 0, 0, 7846617], [0, 0, 0, 7485244], [0, 0, 0, 7123870]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7123870], [0, 0, 0, 6762496], [0, 0, 0, 6401122], [0, 0, 0, 6039748], [0, 0, 0, 5678375]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_483 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_483 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_484 : SlimCountTreeJ := .split 1 t_bn_p39_482 t_bn_p39_483

private theorem ok_bn_p39_484 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_484 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨145010, 1000000⟩, lamU := ⟨159511, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨159511, 1000000⟩, lamU := ⟨174012, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_482 ok_bn_p39_483

private def t_bn_p39_485 : SlimCountTreeJ := .split 3 t_bn_p39_481 t_bn_p39_484

private theorem ok_bn_p39_485 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_485 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_481 ok_bn_p39_484

private def t_bn_p39_486 : SlimCountTreeJ :=
  (.split 4 (.split 2 (.split 0 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11378964], [0, 0, 0, 9921559], [0, 0, 0, 8464154], [0, 0, 0, 7006750], [0, 0, 0, 5549345]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11401197], [0, 0, 0, 9943792], [0, 0, 0, 8486387], [0, 0, 0, 7028983], [0, 0, 0, 5571578]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [463210, 0, 0, 0], [1993636, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11329617], [0, 0, 0, 9884122], [0, 0, 0, 8438626], [0, 0, 0, 6993131], [0, 0, 0, 5547636]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11271215], [0, 0, 0, 9825720], [0, 0, 0, 8380225], [0, 0, 0, 6934730], [0, 0, 0, 5489235]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [668802, 0, 0, 0], [2202649, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11350320], [0, 0, 0, 9904825], [0, 0, 0, 8459330], [0, 0, 0, 7013834], [0, 0, 0, 5568339]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [460919, 0, 0, 0], [1994766, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11350320], [0, 0, 0, 9904825], [0, 0, 0, 8459330], [0, 0, 0, 7013834], [0, 0, 0, 5568339]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [460919, 0, 0, 0], [1994767, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))) .leafJointInward) (.split 2 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 51271320029791958⟩), (false, ⟨false, 51118726815417577⟩), (false, ⟨false, 51099652663620779⟩), (false, ⟨false, 51090115587722380⟩), (true, ⟨false, 48777815863001990⟩), (true, ⟨false, 43881908767173101⟩), (true, ⟨false, 42657931993215879⟩), (true, ⟨false, 42504934896471226⟩), (true, ⟨false, 42428436348098899⟩), (true, ⟨false, 42390187073912736⟩), (true, ⟨false, 42371062436819654⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 11861554], [0, 0, 0, 10404149], [0, 0, 0, 8946744], [0, 0, 0, 7489340], [0, 0, 0, 6031935]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 80604, 0], [0, 0, 448293, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 52492065744787005⟩), (false, ⟨false, 52186879316038243⟩), (false, ⟨false, 52034286101663862⟩), (false, ⟨false, 52015211949867064⟩), (false, ⟨false, 52005674873968665⟩), (true, ⟨false, 48591471368062293⟩), (true, ⟨false, 43648978148498480⟩), (true, ⟨false, 43031166496053003⟩), (true, ⟨false, 42992553267775160⟩), (true, ⟨false, 42982899960705699⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 8773480], [0, 0, 0, 7698804], [0, 0, 0, 6624127], [0, 0, 0, 5549450], [0, 0, 0, 4474773]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 133712, 0]⟩))⟩, [], [4], 5, true⟩))) .leafJointInward))

private theorem ok_bn_p39_486 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_486 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_487 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_487 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ } t_bn_p39_487 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_488 : SlimCountTreeJ := .split 4 t_bn_p39_486 t_bn_p39_487

private theorem ok_bn_p39_488 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_488 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_486 ok_bn_p39_487

private def t_bn_p39_489 : SlimCountTreeJ := .split 2 t_bn_p39_485 t_bn_p39_488

private theorem ok_bn_p39_489 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_489 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_485 ok_bn_p39_488

private def t_bn_p39_490 : SlimCountTreeJ := .split 0 t_bn_p39_478 t_bn_p39_489

private theorem ok_bn_p39_490 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_490 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_478 ok_bn_p39_489

private def t_bn_p39_491 : SlimCountTreeJ := .split 1 t_bn_p39_473 t_bn_p39_490

private theorem ok_bn_p39_491 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_491 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_473 ok_bn_p39_490

private def t_bn_p39_492 : SlimCountTreeJ := .split 3 t_bn_p39_458 t_bn_p39_491

private theorem ok_bn_p39_492 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_492 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_458 ok_bn_p39_491

private def t_bn_p39_493 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83426338934711623⟩), (false, ⟨false, 76309818748272463⟩), (false, ⟨false, 74530688701662673⟩), (false, ⟨false, 73641123678357778⟩), (false, ⟨false, 73529928050444666⟩), (false, ⟨false, 73516028596955527⟩), (true, ⟨false, 28466080745756637⟩), (true, ⟨false, 24907820652537057⟩), (true, ⟨false, 23128690605927267⟩), (true, ⟨false, 22906299350101043⟩), (true, ⟨false, 22850701536144487⟩), (true, ⟨false, 22836802082655348⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83426338934711623⟩), (false, ⟨false, 76309818748272463⟩), (false, ⟨false, 74530688701662673⟩), (false, ⟨false, 73641123678357778⟩), (false, ⟨false, 73529928050444666⟩), (false, ⟨false, 73516028596955527⟩), (true, ⟨false, 28466080745756637⟩), (true, ⟨false, 24907820652537057⟩), (true, ⟨false, 23128690605927267⟩), (true, ⟨false, 22906299350101043⟩), (true, ⟨false, 22850701536144487⟩), (true, ⟨false, 22836802082655348⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83426338934711623⟩), (false, ⟨false, 76309818748272463⟩), (false, ⟨false, 74530688701662673⟩), (false, ⟨false, 73641123678357778⟩), (false, ⟨false, 73529928050444666⟩), (false, ⟨false, 73516028596955527⟩), (true, ⟨false, 28466080745756637⟩), (true, ⟨false, 24907820652537057⟩), (true, ⟨false, 23128690605927267⟩), (true, ⟨false, 22906299350101043⟩), (true, ⟨false, 22850701536144487⟩), (true, ⟨false, 22836802082655348⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83426338934711623⟩), (false, ⟨false, 76309818748272463⟩), (false, ⟨false, 74530688701662673⟩), (false, ⟨false, 73641123678357778⟩), (false, ⟨false, 73529928050444666⟩), (false, ⟨false, 73516028596955527⟩), (true, ⟨false, 28466080745756637⟩), (true, ⟨false, 24907820652537057⟩), (true, ⟨false, 23128690605927267⟩), (true, ⟨false, 22906299350101043⟩), (true, ⟨false, 22850701536144487⟩), (true, ⟨false, 22836802082655348⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_493 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_493 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_494 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83426338934711623⟩), (false, ⟨false, 76309818748272463⟩), (false, ⟨false, 74530688701662673⟩), (false, ⟨false, 73641123678357778⟩), (false, ⟨false, 73529928050444666⟩), (false, ⟨false, 73516028596955527⟩), (true, ⟨false, 28466080745756637⟩), (true, ⟨false, 24907820652537057⟩), (true, ⟨false, 23128690605927267⟩), (true, ⟨false, 22906299350101043⟩), (true, ⟨false, 22850701536144487⟩), (true, ⟨false, 22836802082655348⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83426338934711623⟩), (false, ⟨false, 76309818748272463⟩), (false, ⟨false, 74530688701662673⟩), (false, ⟨false, 73641123678357778⟩), (false, ⟨false, 73529928050444666⟩), (false, ⟨false, 73516028596955527⟩), (true, ⟨false, 28466080745756637⟩), (true, ⟨false, 24907820652537057⟩), (true, ⟨false, 23128690605927267⟩), (true, ⟨false, 22906299350101043⟩), (true, ⟨false, 22850701536144487⟩), (true, ⟨false, 22836802082655348⟩)], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_494 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_494 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_495 : SlimCountTreeJ := .split 3 t_bn_p39_493 t_bn_p39_494

private theorem ok_bn_p39_495 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_495 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_493 ok_bn_p39_494

private def t_bn_p39_496 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 0 .leafJointInward (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_496 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_496 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_497 : SlimCountTreeJ := .split 2 t_bn_p39_495 t_bn_p39_496

private theorem ok_bn_p39_497 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_497 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_495 ok_bn_p39_496

private def t_bn_p39_498 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [3], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [3], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [3], 3, true⟩)))))

private theorem ok_bn_p39_498 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_498 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_499 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [3], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [3], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [3], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [3], 3, true⟩)))))

private theorem ok_bn_p39_499 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_499 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_500 : SlimCountTreeJ := .split 3 t_bn_p39_498 t_bn_p39_499

private theorem ok_bn_p39_500 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_500 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_498 ok_bn_p39_499

private def t_bn_p39_501 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 0 .leafJointInward (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_501 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_501 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_502 : SlimCountTreeJ := .split 2 t_bn_p39_500 t_bn_p39_501

private theorem ok_bn_p39_502 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_502 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_500 ok_bn_p39_501

private def t_bn_p39_503 : SlimCountTreeJ := .split 3 t_bn_p39_497 t_bn_p39_502

private theorem ok_bn_p39_503 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_503 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_497 ok_bn_p39_502

private def t_bn_p39_504 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83583078089375362⟩), (false, ⟨false, 76544927480268072⟩), (false, ⟨false, 74785389827991249⟩), (false, ⟨false, 73905621001852838⟩), (false, ⟨false, 73795649898585536⟩), (false, ⟨false, 73781903510677123⟩), (true, ⟨false, 28152602436429159⟩), (true, ⟨false, 24633527131875514⟩), (true, ⟨false, 22873989479598691⟩), (true, ⟨false, 22764018376331389⟩), (true, ⟨false, 22736525600514563⟩), (true, ⟨false, 22722779212606150⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83583078089375362⟩), (false, ⟨false, 76544927480268072⟩), (false, ⟨false, 74785389827991249⟩), (false, ⟨false, 73905621001852838⟩), (false, ⟨false, 73795649898585536⟩), (false, ⟨false, 73781903510677123⟩), (true, ⟨false, 28152602436429159⟩), (true, ⟨false, 24633527131875514⟩), (true, ⟨false, 22873989479598691⟩), (true, ⟨false, 22764018376331389⟩), (true, ⟨false, 22736525600514563⟩), (true, ⟨false, 22722779212606150⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83583078089375362⟩), (false, ⟨false, 76544927480268072⟩), (false, ⟨false, 74785389827991249⟩), (false, ⟨false, 73905621001852838⟩), (false, ⟨false, 73795649898585536⟩), (false, ⟨false, 73781903510677123⟩), (true, ⟨false, 28152602436429159⟩), (true, ⟨false, 24633527131875514⟩), (true, ⟨false, 22873989479598691⟩), (true, ⟨false, 22764018376331389⟩), (true, ⟨false, 22736525600514563⟩), (true, ⟨false, 22722779212606150⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83583078089375362⟩), (false, ⟨false, 76544927480268072⟩), (false, ⟨false, 74785389827991249⟩), (false, ⟨false, 73905621001852838⟩), (false, ⟨false, 73795649898585536⟩), (false, ⟨false, 73781903510677123⟩), (true, ⟨false, 28152602436429159⟩), (true, ⟨false, 24633527131875514⟩), (true, ⟨false, 22873989479598691⟩), (true, ⟨false, 22764018376331389⟩), (true, ⟨false, 22736525600514563⟩), (true, ⟨false, 22722779212606150⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩)))))

private theorem ok_bn_p39_504 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_504 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_505 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83583078089375362⟩), (false, ⟨false, 76544927480268072⟩), (false, ⟨false, 74785389827991249⟩), (false, ⟨false, 73905621001852838⟩), (false, ⟨false, 73795649898585536⟩), (false, ⟨false, 73781903510677123⟩), (true, ⟨false, 28152602436429159⟩), (true, ⟨false, 24633527131875514⟩), (true, ⟨false, 22873989479598691⟩), (true, ⟨false, 22764018376331389⟩), (true, ⟨false, 22736525600514563⟩), (true, ⟨false, 22722779212606150⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [3], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [3], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [3], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [3], 3, true⟩)))))

private theorem ok_bn_p39_505 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_505 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_506 : SlimCountTreeJ := .split 3 t_bn_p39_504 t_bn_p39_505

private theorem ok_bn_p39_506 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_506 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_504 ok_bn_p39_505

private def t_bn_p39_507 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12956243], [0, 0, 0, 12922382], [0, 0, 0, 12888522], [0, 0, 0, 12854662], [0, 0, 0, 12820801]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 51271320029791958⟩), (false, ⟨false, 50966133601043196⟩), (false, ⟨false, 50813540386668815⟩), (false, ⟨false, 50737243779481624⟩), (false, ⟨false, 50699095475888029⟩), (false, ⟨false, 50689558399989630⟩), (true, ⟨false, 38035911711033750⟩), (true, ⟨false, 32896010531855075⟩), (true, ⟨false, 30326059942265737⟩), (true, ⟨false, 29041084647471068⟩), (true, ⟨false, 28398597000073734⟩), (true, ⟨false, 28077353176375067⟩), (true, ⟨false, 27997042220450400⟩), (true, ⟨false, 27976964481469233⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13247874], [0, 0, 0, 13214014], [0, 0, 0, 13180154], [0, 0, 0, 13146293], [0, 0, 0, 13112433]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12820801], [0, 0, 0, 12786941], [0, 0, 0, 12753081], [0, 0, 0, 12719220], [0, 0, 0, 12685360]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 51271320029791958⟩), (false, ⟨false, 50966133601043196⟩), (false, ⟨false, 50813540386668815⟩), (false, ⟨false, 50737243779481624⟩), (false, ⟨false, 50699095475888029⟩), (false, ⟨false, 50689558399989630⟩), (true, ⟨false, 38035911711033750⟩), (true, ⟨false, 32896010531855075⟩), (true, ⟨false, 30326059942265737⟩), (true, ⟨false, 29041084647471068⟩), (true, ⟨false, 28398597000073734⟩), (true, ⟨false, 28077353176375067⟩), (true, ⟨false, 27997042220450400⟩), (true, ⟨false, 27976964481469233⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13112433], [0, 0, 0, 13078573], [0, 0, 0, 13044712], [0, 0, 0, 13010852], [0, 0, 0, 12976992]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12883397], [0, 0, 0, 12849814], [0, 0, 0, 12816230], [0, 0, 0, 12782647], [0, 0, 0, 12749063]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 52492065744787005⟩), (false, ⟨false, 51881692887289481⟩), (false, ⟨false, 51576506458540719⟩), (false, ⟨false, 51423913244166338⟩), (false, ⟨false, 51347616636979148⟩), (false, ⟨false, 51328542485182350⟩), (true, ⟨false, 37924511113485154⟩), (true, ⟨false, 32756759784919330⟩), (true, ⟨false, 30172884120636418⟩), (true, ⟨false, 28880946288494962⟩), (true, ⟨false, 28557961830459598⟩), (true, ⟨false, 28396469601441916⟩), (true, ⟨false, 28356096544187495⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17744194], [0, 0, 0, 17699022], [0, 0, 0, 17653851], [0, 0, 0, 17608679], [0, 0, 0, 17563507]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13169488], [0, 0, 0, 13135905], [0, 0, 0, 13102321], [0, 0, 0, 13068737], [0, 0, 0, 13035154]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12749063], [0, 0, 0, 12715479], [0, 0, 0, 12681896], [0, 0, 0, 12648312], [0, 0, 0, 12614728]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 52492065744787005⟩), (false, ⟨false, 51881692887289481⟩), (false, ⟨false, 51576506458540719⟩), (false, ⟨false, 51423913244166338⟩), (false, ⟨false, 51347616636979148⟩), (false, ⟨false, 51328542485182350⟩), (true, ⟨false, 37924511113485154⟩), (true, ⟨false, 32756759784919330⟩), (true, ⟨false, 30172884120636418⟩), (true, ⟨false, 28880946288494962⟩), (true, ⟨false, 28557961830459598⟩), (true, ⟨false, 28396469601441916⟩), (true, ⟨false, 28356096544187495⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17563507], [0, 0, 0, 17518335], [0, 0, 0, 17473164], [0, 0, 0, 17427992], [0, 0, 0, 17382820]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13035154], [0, 0, 0, 13001570], [0, 0, 0, 12967987], [0, 0, 0, 12934403], [0, 0, 0, 12900819]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_507 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_507 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_508 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_508 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ } t_bn_p39_508 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_509 : SlimCountTreeJ := .split 4 t_bn_p39_507 t_bn_p39_508

private theorem ok_bn_p39_509 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_509 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_507 ok_bn_p39_508

private def t_bn_p39_510 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_510 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨188513, 1000000⟩, lamU := ⟨203014, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_510 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_511 : SlimCountTreeJ := .split 1 t_bn_p39_509 t_bn_p39_510

private theorem ok_bn_p39_511 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_511 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨188513, 1000000⟩, lamU := ⟨203014, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_509 ok_bn_p39_510

private def t_bn_p39_512 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12685360], [0, 0, 0, 12651500], [0, 0, 0, 12617639], [0, 0, 0, 12583779], [0, 0, 0, 12549919]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 51271320029791958⟩), (false, ⟨false, 50966133601043196⟩), (false, ⟨false, 50813540386668815⟩), (false, ⟨false, 50737243779481624⟩), (false, ⟨false, 50699095475888029⟩), (false, ⟨false, 50689558399989630⟩), (true, ⟨false, 38035911711033750⟩), (true, ⟨false, 32896010531855075⟩), (true, ⟨false, 30326059942265737⟩), (true, ⟨false, 29041084647471068⟩), (true, ⟨false, 28398597000073734⟩), (true, ⟨false, 28077353176375067⟩), (true, ⟨false, 27997042220450400⟩), (true, ⟨false, 27976964481469233⟩)], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12976992], [0, 0, 0, 12943131], [0, 0, 0, 12909271], [0, 0, 0, 12875411], [0, 0, 0, 12841550]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12549919], [0, 0, 0, 12516058], [0, 0, 0, 12482198], [0, 0, 0, 12448337], [0, 0, 0, 12414477]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 51271320029791958⟩), (false, ⟨false, 50966133601043196⟩), (false, ⟨false, 50813540386668815⟩), (false, ⟨false, 50737243779481624⟩), (false, ⟨false, 50699095475888029⟩), (false, ⟨false, 50689558399989630⟩), (true, ⟨false, 38035911711033750⟩), (true, ⟨false, 32896010531855075⟩), (true, ⟨false, 30326059942265737⟩), (true, ⟨false, 29041084647471068⟩), (true, ⟨false, 28398597000073734⟩), (true, ⟨false, 28077353176375067⟩), (true, ⟨false, 27997042220450400⟩), (true, ⟨false, 27976964481469233⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12841550], [0, 0, 0, 12807690], [0, 0, 0, 12773830], [0, 0, 0, 12739969], [0, 0, 0, 12706109]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12614728], [0, 0, 0, 12581145], [0, 0, 0, 12547561], [0, 0, 0, 12513977], [0, 0, 0, 12480394]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 52492065744787005⟩), (false, ⟨false, 51881692887289481⟩), (false, ⟨false, 51576506458540719⟩), (false, ⟨false, 51423913244166338⟩), (false, ⟨false, 51347616636979148⟩), (false, ⟨false, 51328542485182350⟩), (true, ⟨false, 37924511113485154⟩), (true, ⟨false, 32756759784919330⟩), (true, ⟨false, 30172884120636418⟩), (true, ⟨false, 28880946288494962⟩), (true, ⟨false, 28557961830459598⟩), (true, ⟨false, 28396469601441916⟩), (true, ⟨false, 28356096544187495⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17382820], [0, 0, 0, 17337649], [0, 0, 0, 17292477], [0, 0, 0, 17247305], [0, 0, 0, 17202133]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12900819], [0, 0, 0, 12867236], [0, 0, 0, 12833652], [0, 0, 0, 12800068], [0, 0, 0, 12766485]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12480394], [0, 0, 0, 12446810], [0, 0, 0, 12413226], [0, 0, 0, 12379643], [0, 0, 0, 12346059]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 52492065744787005⟩), (false, ⟨false, 51881692887289481⟩), (false, ⟨false, 51576506458540719⟩), (false, ⟨false, 51423913244166338⟩), (false, ⟨false, 51347616636979148⟩), (false, ⟨false, 51328542485182350⟩), (true, ⟨false, 37924511113485154⟩), (true, ⟨false, 32756759784919330⟩), (true, ⟨false, 30172884120636418⟩), (true, ⟨false, 28880946288494962⟩), (true, ⟨false, 28557961830459598⟩), (true, ⟨false, 28396469601441916⟩), (true, ⟨false, 28356096544187495⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12766485], [0, 0, 0, 12732901], [0, 0, 0, 12699317], [0, 0, 0, 12665734], [0, 0, 0, 12632150]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_512 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_512 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_513 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_513 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ } t_bn_p39_513 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_514 : SlimCountTreeJ := .split 4 t_bn_p39_512 t_bn_p39_513

private theorem ok_bn_p39_514 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_514 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_512 ok_bn_p39_513

private def t_bn_p39_515 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_515 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨188513, 1000000⟩, lamU := ⟨203014, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_515 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_516 : SlimCountTreeJ := .split 1 t_bn_p39_514 t_bn_p39_515

private theorem ok_bn_p39_516 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_516 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨188513, 1000000⟩, lamU := ⟨203014, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_514 ok_bn_p39_515

private def t_bn_p39_517 : SlimCountTreeJ := .split 3 t_bn_p39_511 t_bn_p39_516

private theorem ok_bn_p39_517 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨16, 64⟩, uShiftU := ⟨17, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_517 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_511 ok_bn_p39_516

private def t_bn_p39_518 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16698104], [0, 0, 0, 16652560], [0, 0, 0, 16607016], [0, 0, 0, 16561472], [0, 0, 0, 16515928]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 51271320029791958⟩), (false, ⟨false, 50966133601043196⟩), (false, ⟨false, 50813540386668815⟩), (false, ⟨false, 50737243779481624⟩), (false, ⟨false, 50699095475888029⟩), (false, ⟨false, 50689558399989630⟩), (true, ⟨false, 38035911711033750⟩), (true, ⟨false, 32896010531855075⟩), (true, ⟨false, 30326059942265737⟩), (true, ⟨false, 29041084647471068⟩), (true, ⟨false, 28398597000073734⟩), (true, ⟨false, 28077353176375067⟩), (true, ⟨false, 27997042220450400⟩), (true, ⟨false, 27976964481469233⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12706109], [0, 0, 0, 12672249], [0, 0, 0, 12638388], [0, 0, 0, 12604528], [0, 0, 0, 12570667]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12530007], [0, 0, 0, 12496146], [0, 0, 0, 12462286], [0, 0, 0, 12428426], [0, 0, 0, 12394565]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16908188], [0, 0, 0, 16862644], [0, 0, 0, 16817100], [0, 0, 0, 16771556], [0, 0, 0, 16726012]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩))) (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12346059], [0, 0, 0, 12312475], [0, 0, 0, 12278892], [0, 0, 0, 12245308], [0, 0, 0, 12211724]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 52492065744787005⟩), (false, ⟨false, 51881692887289481⟩), (false, ⟨false, 51576506458540719⟩), (false, ⟨false, 51423913244166338⟩), (false, ⟨false, 51347616636979148⟩), (false, ⟨false, 51328542485182350⟩), (true, ⟨false, 37924511113485154⟩), (true, ⟨false, 32756759784919330⟩), (true, ⟨false, 30172884120636418⟩), (true, ⟨false, 28880946288494962⟩), (true, ⟨false, 28557961830459598⟩), (true, ⟨false, 28396469601441916⟩), (true, ⟨false, 28356096544187495⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12632150], [0, 0, 0, 12598566], [0, 0, 0, 12564983], [0, 0, 0, 12531399], [0, 0, 0, 12497815]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16425391], [0, 0, 0, 16380220], [0, 0, 0, 16335048], [0, 0, 0, 16289876], [0, 0, 0, 16244704]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58595794319762239⟩), (false, ⟨false, 53712811459782052⟩), (false, ⟨false, 52492065744787005⟩), (false, ⟨false, 51881692887289481⟩), (false, ⟨false, 51576506458540719⟩), (false, ⟨false, 51423913244166338⟩), (false, ⟨false, 51347616636979148⟩), (false, ⟨false, 51328542485182350⟩), (true, ⟨false, 37924511113485154⟩), (true, ⟨false, 32756759784919330⟩), (true, ⟨false, 30172884120636418⟩), (true, ⟨false, 28880946288494962⟩), (true, ⟨false, 28557961830459598⟩), (true, ⟨false, 28396469601441916⟩), (true, ⟨false, 28356096544187495⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12497815], [0, 0, 0, 12464232], [0, 0, 0, 12430648], [0, 0, 0, 12397064], [0, 0, 0, 12363481]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_518 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_518 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_519 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_519 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨188513, 1000000⟩, lamU := ⟨203014, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_519 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_520 : SlimCountTreeJ := .split 1 t_bn_p39_518 t_bn_p39_519

private theorem ok_bn_p39_520 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_520 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨174012, 1000000⟩, lamU := ⟨188513, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨188513, 1000000⟩, lamU := ⟨203014, 1000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_518 ok_bn_p39_519

private def t_bn_p39_521 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12394565], [0, 0, 0, 12360705], [0, 0, 0, 12326845], [0, 0, 0, 12292984], [0, 0, 0, 12259124]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16726012], [0, 0, 0, 16680468], [0, 0, 0, 16634925], [0, 0, 0, 16589381], [0, 0, 0, 16543837]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12259124], [0, 0, 0, 12225264], [0, 0, 0, 12191403], [0, 0, 0, 12157543], [0, 0, 0, 12123683]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16543837], [0, 0, 0, 16498293], [0, 0, 0, 16452749], [0, 0, 0, 16407205], [0, 0, 0, 16361661]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12323003], [0, 0, 0, 12289420], [0, 0, 0, 12255836], [0, 0, 0, 12222253], [0, 0, 0, 12188669]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12363481], [0, 0, 0, 12329897], [0, 0, 0, 12296313], [0, 0, 0, 12262730], [0, 0, 0, 12229146]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12188669], [0, 0, 0, 12155085], [0, 0, 0, 12121502], [0, 0, 0, 12087918], [0, 0, 0, 12054334]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12229146], [0, 0, 0, 12195563], [0, 0, 0, 12161979], [0, 0, 0, 12128395], [0, 0, 0, 12094812]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_bn_p39_521 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_521 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_522 : SlimCountTreeJ := .split 3 t_bn_p39_520 t_bn_p39_521

private theorem ok_bn_p39_522 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨17, 64⟩, uShiftU := ⟨18, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_522 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_520 ok_bn_p39_521

private def t_bn_p39_523 : SlimCountTreeJ := .split 3 t_bn_p39_517 t_bn_p39_522

private theorem ok_bn_p39_523 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_523 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨16, 64⟩, uShiftU := ⟨17, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨17, 64⟩, uShiftU := ⟨18, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_517 ok_bn_p39_522

private def t_bn_p39_524 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12123683], [0, 0, 0, 12089822], [0, 0, 0, 12055962], [0, 0, 0, 12022102], [0, 0, 0, 11988241]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16361661], [0, 0, 0, 16316117], [0, 0, 0, 16270573], [0, 0, 0, 16225029], [0, 0, 0, 16179486]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11988241], [0, 0, 0, 11954381], [0, 0, 0, 11920521], [0, 0, 0, 11886660], [0, 0, 0, 11852800]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16179486], [0, 0, 0, 16133942], [0, 0, 0, 16088398], [0, 0, 0, 16042854], [0, 0, 0, 15997310]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12054334], [0, 0, 0, 12020751], [0, 0, 0, 11987167], [0, 0, 0, 11953583], [0, 0, 0, 11920000]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16268138], [0, 0, 0, 16222966], [0, 0, 0, 16177794], [0, 0, 0, 16132622], [0, 0, 0, 16087451]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11920000], [0, 0, 0, 11886416], [0, 0, 0, 11852832], [0, 0, 0, 11819249], [0, 0, 0, 11785665]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16087451], [0, 0, 0, 16042279], [0, 0, 0, 15997107], [0, 0, 0, 15951935], [0, 0, 0, 15906764]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩))) .leafJointInward)

private theorem ok_bn_p39_524 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_524 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_525 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11852800], [0, 0, 0, 11818939], [0, 0, 0, 11785079], [0, 0, 0, 11751219], [0, 0, 0, 11717358]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15997310], [0, 0, 0, 15951766], [0, 0, 0, 15906222], [0, 0, 0, 15860678], [0, 0, 0, 15815134]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11717358], [0, 0, 0, 11683498], [0, 0, 0, 11649638], [0, 0, 0, 11615777], [0, 0, 0, 11581917]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15815134], [0, 0, 0, 15769591], [0, 0, 0, 15724047], [0, 0, 0, 15678503], [0, 0, 0, 15632959]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11785665], [0, 0, 0, 11752081], [0, 0, 0, 11718498], [0, 0, 0, 11684914], [0, 0, 0, 11651330]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15906764], [0, 0, 0, 15861592], [0, 0, 0, 15816420], [0, 0, 0, 15771249], [0, 0, 0, 15726077]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11651330], [0, 0, 0, 11617747], [0, 0, 0, 11584163], [0, 0, 0, 11550579], [0, 0, 0, 11516996]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15726077], [0, 0, 0, 15680905], [0, 0, 0, 15635733], [0, 0, 0, 15590562], [0, 0, 0, 15545390]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) .leafJointInward)

private theorem ok_bn_p39_525 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_525 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_526 : SlimCountTreeJ := .split 3 t_bn_p39_524 t_bn_p39_525

private theorem ok_bn_p39_526 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨18, 64⟩, uShiftU := ⟨19, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_526 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_524 ok_bn_p39_525

private def t_bn_p39_527 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11581917], [0, 0, 0, 11548057], [0, 0, 0, 11514196], [0, 0, 0, 11480336], [0, 0, 0, 11446476]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15632959], [0, 0, 0, 15587415], [0, 0, 0, 15541871], [0, 0, 0, 15496327], [0, 0, 0, 15450783]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15396093], [0, 0, 0, 15350549], [0, 0, 0, 15305005], [0, 0, 0, 15259461], [0, 0, 0, 15213917]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 7, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15450783], [0, 0, 0, 15405239], [0, 0, 0, 15359695], [0, 0, 0, 15314152], [0, 0, 0, 15268608]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11516996], [0, 0, 0, 11483412], [0, 0, 0, 11449828], [0, 0, 0, 11416245], [0, 0, 0, 11382661]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15545390], [0, 0, 0, 15500218], [0, 0, 0, 15455047], [0, 0, 0, 15409875], [0, 0, 0, 15364703]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11382661], [0, 0, 0, 11349078], [0, 0, 0, 11315494], [0, 0, 0, 11281910], [0, 0, 0, 11248327]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15364703], [0, 0, 0, 15319531], [0, 0, 0, 15274360], [0, 0, 0, 15229188], [0, 0, 0, 15184016]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) .leafJointInward)

private theorem ok_bn_p39_527 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_527 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_528 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15213917], [0, 0, 0, 15168373], [0, 0, 0, 15122829], [0, 0, 0, 15077285], [0, 0, 0, 15031741]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15268608], [0, 0, 0, 15223064], [0, 0, 0, 15177520], [0, 0, 0, 15131976], [0, 0, 0, 15086432]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15031741], [0, 0, 0, 14986198], [0, 0, 0, 14940654], [0, 0, 0, 14895110], [0, 0, 0, 14849566]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15086432], [0, 0, 0, 15040888], [0, 0, 0, 14995344], [0, 0, 0, 14949800], [0, 0, 0, 14904256]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11248327], [0, 0, 0, 11214743], [0, 0, 0, 11181159], [0, 0, 0, 11147576], [0, 0, 0, 11113992]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15184016], [0, 0, 0, 15138844], [0, 0, 0, 15093673], [0, 0, 0, 15048501], [0, 0, 0, 15003329]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14948885], [0, 0, 0, 14903713], [0, 0, 0, 14858542], [0, 0, 0, 14813370], [0, 0, 0, 14768198]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15003329], [0, 0, 0, 14958158], [0, 0, 0, 14912986], [0, 0, 0, 14867814], [0, 0, 0, 14822642]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) .leafJointInward)

private theorem ok_bn_p39_528 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_528 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_529 : SlimCountTreeJ := .split 3 t_bn_p39_527 t_bn_p39_528

private theorem ok_bn_p39_529 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨19, 64⟩, uShiftU := ⟨20, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_529 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_527 ok_bn_p39_528

private def t_bn_p39_530 : SlimCountTreeJ := .split 3 t_bn_p39_526 t_bn_p39_529

private theorem ok_bn_p39_530 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_530 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨18, 64⟩, uShiftU := ⟨19, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨19, 64⟩, uShiftU := ⟨20, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_526 ok_bn_p39_529

private def t_bn_p39_531 : SlimCountTreeJ := .split 3 t_bn_p39_523 t_bn_p39_530

private theorem ok_bn_p39_531 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_531 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_523 ok_bn_p39_530

private def t_bn_p39_532 : SlimCountTreeJ := .split 2 t_bn_p39_506 t_bn_p39_531

private theorem ok_bn_p39_532 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_532 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_506 ok_bn_p39_531

private def t_bn_p39_533 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [3], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [3], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [3], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [3], 3, true⟩)))))

private theorem ok_bn_p39_533 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_533 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_534 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [3], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [3], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [3], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [3], 3, true⟩)))))

private theorem ok_bn_p39_534 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_534 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_535 : SlimCountTreeJ := .split 3 t_bn_p39_533 t_bn_p39_534

private theorem ok_bn_p39_535 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_535 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_533 ok_bn_p39_534

private def t_bn_p39_536 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14849566], [0, 0, 0, 14804022], [0, 0, 0, 14758478], [0, 0, 0, 14712934], [0, 0, 0, 14667390]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14904256], [0, 0, 0, 14858713], [0, 0, 0, 14813169], [0, 0, 0, 14767625], [0, 0, 0, 14722081]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14667390], [0, 0, 0, 14621846], [0, 0, 0, 14576302], [0, 0, 0, 14530759], [0, 0, 0, 14485215]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14722081], [0, 0, 0, 14676537], [0, 0, 0, 14630993], [0, 0, 0, 14585449], [0, 0, 0, 14539905]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14768198], [0, 0, 0, 14723027], [0, 0, 0, 14677855], [0, 0, 0, 14632683], [0, 0, 0, 14587511]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14822642], [0, 0, 0, 14777471], [0, 0, 0, 14732299], [0, 0, 0, 14687127], [0, 0, 0, 14641955]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14587511], [0, 0, 0, 14542340], [0, 0, 0, 14497168], [0, 0, 0, 14451996], [0, 0, 0, 14406825]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14641955], [0, 0, 0, 14596784], [0, 0, 0, 14551612], [0, 0, 0, 14506440], [0, 0, 0, 14461269]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) .leafJointInward)

private theorem ok_bn_p39_536 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨40, 128⟩, uShiftU := ⟨41, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_536 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_537 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14485215], [0, 0, 0, 14439671], [0, 0, 0, 14394127], [0, 0, 0, 14348583], [0, 0, 0, 14303039]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14303039], [0, 0, 0, 14257495], [0, 0, 0, 14211951], [0, 0, 0, 14166407], [0, 0, 0, 14120863]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14406825], [0, 0, 0, 14361653], [0, 0, 0, 14316481], [0, 0, 0, 14271309], [0, 0, 0, 14226138]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14461269], [0, 0, 0, 14416097], [0, 0, 0, 14370925], [0, 0, 0, 14325753], [0, 0, 0, 14280582]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14226138], [0, 0, 0, 14180966], [0, 0, 0, 14135794], [0, 0, 0, 14090622], [0, 0, 0, 14045451]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14280582], [0, 0, 0, 14235410], [0, 0, 0, 14190238], [0, 0, 0, 14145067], [0, 0, 0, 14099895]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) .leafJointInward)

private theorem ok_bn_p39_537 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨41, 128⟩, uShiftU := ⟨42, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_537 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_538 : SlimCountTreeJ := .split 3 t_bn_p39_536 t_bn_p39_537

private theorem ok_bn_p39_538 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_538 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨40, 128⟩, uShiftU := ⟨41, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨41, 128⟩, uShiftU := ⟨42, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_536 ok_bn_p39_537

private def t_bn_p39_539 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52902269426601917⟩), (false, ⟨false, 51325678405784350⟩), (false, ⟨false, 50931530650579958⟩), (false, ⟨false, 50734456772977762⟩), (false, ⟨false, 50685188303577213⟩), (true, ⟨false, 43729436604194072⟩), (true, ⟨false, 37166154201725316⟩), (true, ⟨false, 36755949051571018⟩), (true, ⟨false, 36653397764032443⟩), (true, ⟨false, 36602122120263156⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14120863], [0, 0, 0, 14075320], [0, 0, 0, 14029776], [0, 0, 0, 13984232], [0, 0, 0, 13938688]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.coupledZero 14)⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 10111973], [0, 0, 0, 10078113], [0, 0, 0, 10044252], [0, 0, 0, 10010392], [0, 0, 0, 9976532]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14045451], [0, 0, 0, 14000279], [0, 0, 0, 13955107], [0, 0, 0, 13909936], [0, 0, 0, 13864764]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14099895], [0, 0, 0, 14054723], [0, 0, 0, 14009551], [0, 0, 0, 13964380], [0, 0, 0, 13919208]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53009491802967193⟩), (false, ⟨false, 51439602180672455⟩), (false, ⟨false, 51341484079279033⟩), (false, ⟨false, 51329219316604855⟩), (true, ⟨false, 43510813630280200⟩), (true, ⟨false, 36946486672515614⟩), (true, ⟨false, 36843919063800542⟩), (true, ⟨false, 36831098112711158⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13864764], [0, 0, 0, 13819592], [0, 0, 0, 13774420], [0, 0, 0, 13729249], [0, 0, 0, 13684077]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13919208], [0, 0, 0, 13874036], [0, 0, 0, 13828864], [0, 0, 0, 13783693], [0, 0, 0, 13738521]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) .leafJointInward)

private theorem ok_bn_p39_539 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨42, 128⟩, uShiftU := ⟨43, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_539 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_540 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9976532], [0, 0, 0, 9942671], [0, 0, 0, 9908811], [0, 0, 0, 9874951], [0, 0, 0, 9841090]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9841090], [0, 0, 0, 9807230], [0, 0, 0, 9773369], [0, 0, 0, 9739509], [0, 0, 0, 9705649]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9928036], [0, 0, 0, 9894452], [0, 0, 0, 9860868], [0, 0, 0, 9827285], [0, 0, 0, 9793701]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13738521], [0, 0, 0, 13693349], [0, 0, 0, 13648178], [0, 0, 0, 13603006], [0, 0, 0, 13557834]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9793701], [0, 0, 0, 9760117], [0, 0, 0, 9726534], [0, 0, 0, 9692950], [0, 0, 0, 9659367]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13557834], [0, 0, 0, 13512662], [0, 0, 0, 13467491], [0, 0, 0, 13422319], [0, 0, 0, 13377147]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) .leafJointInward)

private theorem ok_bn_p39_540 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨43, 128⟩, uShiftU := ⟨44, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_540 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_541 : SlimCountTreeJ := .split 3 t_bn_p39_539 t_bn_p39_540

private theorem ok_bn_p39_541 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_541 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨42, 128⟩, uShiftU := ⟨43, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨43, 128⟩, uShiftU := ⟨44, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_539 ok_bn_p39_540

private def t_bn_p39_542 : SlimCountTreeJ := .split 3 t_bn_p39_538 t_bn_p39_541

private theorem ok_bn_p39_542 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_542 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_538 ok_bn_p39_541

private def t_bn_p39_543 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9705649], [0, 0, 0, 9671788], [0, 0, 0, 9637928], [0, 0, 0, 9604068], [0, 0, 0, 9570207]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9570207], [0, 0, 0, 9536347], [0, 0, 0, 9502487], [0, 0, 0, 9468626], [0, 0, 0, 9434766]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9659367], [0, 0, 0, 9625783], [0, 0, 0, 9592199], [0, 0, 0, 9558616], [0, 0, 0, 9525032]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13377147], [0, 0, 0, 13331976], [0, 0, 0, 13286804], [0, 0, 0, 13241632], [0, 0, 0, 13196460]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9525032], [0, 0, 0, 9491448], [0, 0, 0, 9457865], [0, 0, 0, 9424281], [0, 0, 0, 9390697]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13196460], [0, 0, 0, 13151289], [0, 0, 0, 13106117], [0, 0, 0, 13060945], [0, 0, 0, 13015773]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) .leafJointInward)

private theorem ok_bn_p39_543 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨44, 128⟩, uShiftU := ⟨45, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_543 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_544 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9434766], [0, 0, 0, 9400906], [0, 0, 0, 9367045], [0, 0, 0, 9333185], [0, 0, 0, 9299325]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12508065], [0, 0, 0, 12462521], [0, 0, 0, 12416977], [0, 0, 0, 12371433], [0, 0, 0, 12325890]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52913152999150021⟩), (false, ⟨false, 46877677732777923⟩), (false, ⟨false, 46500460528629666⟩), (false, ⟨false, 46406156227592602⟩), (false, ⟨false, 46359004077074070⟩), (false, ⟨false, 46335428001814804⟩), (true, ⟨false, 42304744353797647⟩), (true, ⟨false, 36269269087425549⟩), (true, ⟨false, 33251531454239500⟩), (true, ⟨false, 32874314250091243⟩), (true, ⟨false, 32685705648017115⟩), (true, ⟨false, 32662129572757849⟩)], [], (.coupledZero 13)⟩, [], [4], 5, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9390697], [0, 0, 0, 9357114], [0, 0, 0, 9323530], [0, 0, 0, 9289946], [0, 0, 0, 9256363]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13015773], [0, 0, 0, 12970602], [0, 0, 0, 12925430], [0, 0, 0, 12880258], [0, 0, 0, 12835087]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9256363], [0, 0, 0, 9222779], [0, 0, 0, 9189195], [0, 0, 0, 9155612], [0, 0, 0, 9122028]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 6, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) .leafJointInward)

private theorem ok_bn_p39_544 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨45, 128⟩, uShiftU := ⟨46, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_544 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_545 : SlimCountTreeJ := .split 3 t_bn_p39_543 t_bn_p39_544

private theorem ok_bn_p39_545 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_545 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨44, 128⟩, uShiftU := ⟨45, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨45, 128⟩, uShiftU := ⟨46, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_543 ok_bn_p39_544

private def t_bn_p39_546 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 52874063807999076⟩), (false, ⟨false, 52084886872008953⟩), (false, ⟨false, 51690298404013892⟩), (false, ⟨false, 51493004170016361⟩), (false, ⟨false, 51394357053017596⟩), (false, ⟨false, 51345033494518213⟩), (true, ⟨false, 43737653504025831⟩), (true, ⟨false, 40449988010619713⟩), (true, ⟨false, 38806155263916654⟩), (true, ⟨false, 37984238890565124⟩), (true, ⟨false, 37573280703889359⟩), (true, ⟨false, 37367801610551477⟩), (true, ⟨false, 37265062063882536⟩), (true, ⟨false, 37252219620548918⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9421004], [0, 0, 0, 9353284], [0, 0, 0, 9285563], [0, 0, 0, 9217842], [0, 0, 0, 9150122]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9122028], [0, 0, 0, 9088444], [0, 0, 0, 9054861], [0, 0, 0, 9021277], [0, 0, 0, 8987693]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12088906], [0, 0, 0, 12043734], [0, 0, 0, 11998562], [0, 0, 0, 11953390], [0, 0, 0, 11908219]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) .leafJointInward)

private theorem ok_bn_p39_546 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_546 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_547 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 4 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 52874063807999076⟩), (false, ⟨false, 52084886872008953⟩), (false, ⟨false, 51690298404013892⟩), (false, ⟨false, 51493004170016361⟩), (false, ⟨false, 51394357053017596⟩), (false, ⟨false, 51345033494518213⟩), (true, ⟨false, 43737653504025831⟩), (true, ⟨false, 40449988010619713⟩), (true, ⟨false, 38806155263916654⟩), (true, ⟨false, 37984238890565124⟩), (true, ⟨false, 37573280703889359⟩), (true, ⟨false, 37367801610551477⟩), (true, ⟨false, 37265062063882536⟩), (true, ⟨false, 37252219620548918⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9150122], [0, 0, 0, 9082401], [0, 0, 0, 9014680], [0, 0, 0, 8946960], [0, 0, 0, 8879239]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11908219], [0, 0, 0, 11863047], [0, 0, 0, 11817875], [0, 0, 0, 11772703], [0, 0, 0, 11727532]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11727532], [0, 0, 0, 11682360], [0, 0, 0, 11637188], [0, 0, 0, 11592017], [0, 0, 0, 11546845]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) .leafJointInward)

private theorem ok_bn_p39_547 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_547 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_548 : SlimCountTreeJ := .split 3 t_bn_p39_546 t_bn_p39_547

private theorem ok_bn_p39_548 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_548 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_546 ok_bn_p39_547

private def t_bn_p39_549 : SlimCountTreeJ := .split 3 t_bn_p39_545 t_bn_p39_548

private theorem ok_bn_p39_549 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_549 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_545 ok_bn_p39_548

private def t_bn_p39_550 : SlimCountTreeJ := .split 3 t_bn_p39_542 t_bn_p39_549

private theorem ok_bn_p39_550 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_550 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_542 ok_bn_p39_549

private def t_bn_p39_551 : SlimCountTreeJ := .split 2 t_bn_p39_535 t_bn_p39_550

private theorem ok_bn_p39_551 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_551 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_535 ok_bn_p39_550

private def t_bn_p39_552 : SlimCountTreeJ := .split 3 t_bn_p39_532 t_bn_p39_551

private theorem ok_bn_p39_552 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_552 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_532 ok_bn_p39_551

private def t_bn_p39_553 : SlimCountTreeJ := .split 0 t_bn_p39_503 t_bn_p39_552

private theorem ok_bn_p39_553 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_553 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_503 ok_bn_p39_552

private def t_bn_p39_554 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 67420541961578342⟩), (false, ⟨false, 62302314579717715⟩), (false, ⟨false, 61022757734252558⟩), (false, ⟨false, 60382979311519980⟩), (false, ⟨false, 60063090100153691⟩), (false, ⟨false, 59903145494470546⟩), (false, ⟨false, 59823173191628974⟩), (true, ⟨false, 20472909527442506⟩), (true, ⟨false, 10236454763721253⟩), (true, ⟨false, 8956897918256096⟩), (true, ⟨false, 8317119495523517⟩), (true, ⟨false, 8157174889840372⟩), (true, ⟨false, 8117188738419586⟩), (true, ⟨false, 8107192200564389⟩)], [(false, ⟨false, 59018451894285652⟩), (false, ⟨false, 58616091245613991⟩), (false, ⟨false, 58414910921278161⟩), (false, ⟨false, 58314320759110246⟩), (false, ⟨false, 58264025678026288⟩), (false, ⟨false, 58238878137484309⟩), (false, ⟨false, 58226304367213320⟩), (false, ⟨false, 58220017482077825⟩), (false, ⟨false, 58216874039510078⟩), (false, ⟨false, 58128833089468091⟩), (false, ⟨false, 58084812614447098⟩), (false, ⟨false, 58062802376936601⟩), (false, ⟨false, 58051797258181353⟩), (false, ⟨false, 58046294698803729⟩), (false, ⟨false, 58043543419114917⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67420541961578342⟩), (false, ⟨false, 62302314579717715⟩), (false, ⟨false, 61022757734252558⟩), (false, ⟨false, 60382979311519980⟩), (false, ⟨false, 60063090100153691⟩), (false, ⟨false, 59903145494470546⟩), (false, ⟨false, 59823173191628974⟩), (true, ⟨false, 20472909527442506⟩), (true, ⟨false, 10236454763721253⟩), (true, ⟨false, 8956897918256096⟩), (true, ⟨false, 8317119495523517⟩), (true, ⟨false, 8157174889840372⟩), (true, ⟨false, 8117188738419586⟩), (true, ⟨false, 8107192200564389⟩)], [(false, ⟨false, 59018451894285652⟩), (false, ⟨false, 58616091245613991⟩), (false, ⟨false, 58414910921278161⟩), (false, ⟨false, 58314320759110246⟩), (false, ⟨false, 58264025678026288⟩), (false, ⟨false, 58238878137484309⟩), (false, ⟨false, 58226304367213320⟩), (false, ⟨false, 58220017482077825⟩), (false, ⟨false, 58216874039510078⟩), (false, ⟨false, 58128833089468091⟩), (false, ⟨false, 58084812614447098⟩), (false, ⟨false, 58062802376936601⟩), (false, ⟨false, 58051797258181353⟩), (false, ⟨false, 58046294698803729⟩), (false, ⟨false, 58043543419114917⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 67780460286876192⟩), (false, ⟨false, 62752212486340028⟩), (false, ⟨false, 60238088586071946⟩), (false, ⟨false, 60080955842305190⟩), (false, ⟨false, 60071135045819767⟩), (true, ⟨false, 20112991202144655⟩), (true, ⟨false, 10056495601072327⟩), (true, ⟨false, 8799433650938286⟩), (true, ⟨false, 8170902675871265⟩), (true, ⟨false, 8013769932104510⟩), (true, ⟨false, 7935203560221132⟩), (true, ⟨false, 7895920374279443⟩), (true, ⟨false, 7876278781308599⟩), (true, ⟨false, 7866457984823177⟩)], [(false, ⟨false, 59295905923251752⟩), (false, ⟨false, 58908291361967745⟩), (false, ⟨false, 58714484081325741⟩), (false, ⟨false, 58617580441004739⟩), (false, ⟨false, 58569128620844238⟩), (false, ⟨false, 58544902710763988⟩), (false, ⟨false, 58532789755723863⟩), (false, ⟨false, 58526733278203800⟩), (false, ⟨false, 58523705039443769⟩), (false, ⟨false, 58354076352651390⟩), (false, ⟨false, 58269262009255200⟩), (false, ⟨false, 58226854837557105⟩), (false, ⟨false, 58205651251708058⟩), (false, ⟨false, 58195049458783534⟩), (false, ⟨false, 58189748562321272⟩), (false, ⟨false, 58187098114090141⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67780460286876192⟩), (false, ⟨false, 62752212486340028⟩), (false, ⟨false, 60238088586071946⟩), (false, ⟨false, 60080955842305190⟩), (false, ⟨false, 60071135045819767⟩), (true, ⟨false, 20112991202144655⟩), (true, ⟨false, 10056495601072327⟩), (true, ⟨false, 8799433650938286⟩), (true, ⟨false, 8170902675871265⟩), (true, ⟨false, 8013769932104510⟩), (true, ⟨false, 7935203560221132⟩), (true, ⟨false, 7895920374279443⟩), (true, ⟨false, 7876278781308599⟩), (true, ⟨false, 7866457984823177⟩)], [(false, ⟨false, 59295905923251752⟩), (false, ⟨false, 58908291361967745⟩), (false, ⟨false, 58714484081325741⟩), (false, ⟨false, 58617580441004739⟩), (false, ⟨false, 58569128620844238⟩), (false, ⟨false, 58544902710763988⟩), (false, ⟨false, 58532789755723863⟩), (false, ⟨false, 58526733278203800⟩), (false, ⟨false, 58523705039443769⟩), (false, ⟨false, 58354076352651390⟩), (false, ⟨false, 58269262009255200⟩), (false, ⟨false, 58226854837557105⟩), (false, ⟨false, 58205651251708058⟩), (false, ⟨false, 58195049458783534⟩), (false, ⟨false, 58189748562321272⟩), (false, ⟨false, 58187098114090141⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩))) .leafJointInward))

private theorem ok_bn_p39_554 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨101507, 500000⟩, lamU := ⟨116008, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_554 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_555 : SlimCountTreeJ := .split 1 t_bn_p39_553 t_bn_p39_554

private theorem ok_bn_p39_555 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_555 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨101507, 500000⟩, lamU := ⟨116008, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_553 ok_bn_p39_554

private def t_bn_p39_556 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [3], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68360065839124822⟩), (false, ⟨false, 66834043991676036⟩), (false, ⟨false, 66071033067951643⟩), (false, ⟨false, 65880280337020544⟩), (false, ⟨false, 65784903971554995⟩), (false, ⟨false, 65761059880188607⟩), (true, ⟨false, 24416349559180573⟩), (true, ⟨false, 18312262169385429⟩), (true, ⟨false, 15260218474487857⟩), (true, ⟨false, 14878713012625660⟩), (true, ⟨false, 14783336647160111⟩), (true, ⟨false, 14735648464427336⟩), (true, ⟨false, 14711804373060949⟩), (true, ⟨false, 14699882327377755⟩)], [(false, ⟨false, 65755733380286203⟩)], (.coupledZero 12)⟩, [], [3], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 54681], [0, 0, 0, 149892]⟩) (.active ⟨[0, 0, 0, 3420540], [0, 0, 0, 3325328], [0, 0, 0, 3230117], [0, 0, 0, 3134905], [0, 0, 0, 3039694]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)))))

private theorem ok_bn_p39_556 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨12, 32⟩, uShiftU := ⟨13, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_556 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_557 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 149892], [0, 0, 0, 245104], [0, 0, 0, 340316], [0, 0, 0, 435527], [0, 0, 0, 530739]⟩) (.active ⟨[0, 0, 0, 3039694], [0, 0, 0, 2944482], [0, 0, 0, 2849271], [0, 0, 0, 2754059], [0, 0, 0, 2658847]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [3], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 530739], [0, 0, 0, 625950], [0, 0, 0, 721162], [0, 0, 0, 816373], [0, 0, 0, 911585]⟩) (.active ⟨[0, 0, 0, 2658847], [0, 0, 0, 2563636], [0, 0, 0, 2468424], [0, 0, 0, 2373213], [0, 0, 0, 2278001]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 911585], [0, 0, 0, 1006796], [0, 0, 0, 1102008], [0, 0, 0, 1197219], [0, 0, 0, 1292431]⟩) (.active ⟨[0, 0, 0, 2278001], [0, 0, 0, 2182790], [0, 0, 0, 2087578], [0, 0, 0, 1992367], [0, 0, 0, 1897155]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 1292431], [0, 0, 0, 1387642], [0, 0, 0, 1482854], [0, 0, 0, 1578065], [0, 0, 0, 1673277]⟩) (.active ⟨[0, 0, 0, 1897155], [0, 0, 0, 1801944], [0, 0, 0, 1706732], [0, 0, 0, 1611521], [0, 0, 0, 1516309]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)))))

private theorem ok_bn_p39_557 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨13, 32⟩, uShiftU := ⟨14, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_557 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_558 : SlimCountTreeJ := .split 3 t_bn_p39_556 t_bn_p39_557

private theorem ok_bn_p39_558 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_558 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨12, 32⟩, uShiftU := ⟨13, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨13, 32⟩, uShiftU := ⟨14, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_556 ok_bn_p39_557

private def t_bn_p39_559 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 0 .leafJointInward (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_559 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_559 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_560 : SlimCountTreeJ := .split 2 t_bn_p39_558 t_bn_p39_559

private theorem ok_bn_p39_560 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_560 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_558 ok_bn_p39_559

private def t_bn_p39_561 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 2202038], [0, 0, 0, 2333179], [0, 0, 0, 2464320], [0, 0, 0, 2595461], [0, 0, 0, 2726602]⟩) (.active ⟨[0, 0, 0, 1008625], [0, 0, 0, 877484], [0, 0, 0, 746344], [0, 0, 0, 615203], [0, 0, 0, 484062]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 1673277], [0, 0, 0, 1768489], [0, 0, 0, 1863700], [0, 0, 0, 1958912], [0, 0, 0, 2054123]⟩) (.active ⟨[0, 0, 0, 1516309], [0, 0, 0, 1421098], [0, 0, 0, 1325886], [0, 0, 0, 1230674], [0, 0, 0, 1135463]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 2726602], [0, 0, 0, 2857743], [0, 0, 0, 2988884], [0, 0, 0, 3120024], [0, 0, 0, 3251165]⟩) (.active ⟨[0, 0, 0, 484062], [0, 0, 0, 352921], [0, 0, 0, 221780], [0, 0, 0, 90639], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 2054123], [0, 0, 0, 2149335], [0, 0, 0, 2244546], [0, 0, 0, 2339758], [0, 0, 0, 2434969]⟩) (.active ⟨[0, 0, 0, 1135463], [0, 0, 0, 1040251], [0, 0, 0, 945040], [0, 0, 0, 849828], [0, 0, 0, 754617]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 3251165], [0, 0, 0, 3382306], [0, 0, 0, 3513447], [0, 0, 0, 3644588], [0, 0, 0, 3775729]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 2434969], [0, 0, 0, 2530181], [0, 0, 0, 2625392], [0, 0, 0, 2720604], [0, 0, 0, 2815815]⟩) (.active ⟨[0, 0, 0, 754617], [0, 0, 0, 659405], [0, 0, 0, 564194], [0, 0, 0, 468982], [0, 0, 0, 373771]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 2741273], [0, 0, 0, 2836485], [0, 0, 0, 2931697], [0, 0, 0, 3026908], [0, 0, 0, 3122120]⟩) (.active ⟨[0, 0, 0, 469390], [0, 0, 0, 374179], [0, 0, 0, 278967], [0, 0, 0, 183756], [0, 0, 0, 88544]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 2815815], [0, 0, 0, 2911027], [0, 0, 0, 3006239], [0, 0, 0, 3101450], [0, 0, 0, 3196662]⟩) (.active ⟨[0, 0, 0, 373771], [0, 0, 0, 278559], [0, 0, 0, 183348], [0, 0, 0, 88136], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_561 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_561 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_562 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3122120], [0, 0, 0, 3217331], [0, 0, 0, 3312543], [0, 0, 0, 3407754], [0, 0, 0, 3502966]⟩) (.active ⟨[0, 0, 0, 88544], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3196662], [0, 0, 0, 3291873], [0, 0, 0, 3387085], [0, 0, 0, 3482296], [0, 0, 0, 3577508]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3502966], [0, 0, 0, 3598177], [0, 0, 0, 3693389], [0, 0, 0, 3788600], [0, 0, 0, 3883812]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3577508], [0, 0, 0, 3672719], [0, 0, 0, 3767931], [0, 0, 0, 3863142], [0, 0, 0, 3958354]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3883812], [0, 0, 0, 3979023], [0, 0, 0, 4074235], [0, 0, 0, 4169447], [0, 0, 0, 4264658]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2942903], [0, 0, 0, 3013689], [0, 0, 0, 3084476], [0, 0, 0, 3155262], [0, 0, 0, 3226049]⟩) (.active ⟨[0, 0, 0, 246683], [0, 0, 0, 175897], [0, 0, 0, 105110], [0, 0, 0, 34324], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4264658], [0, 0, 0, 4359870], [0, 0, 0, 4455081], [0, 0, 0, 4550293], [0, 0, 0, 4645504]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3226049], [0, 0, 0, 3296835], [0, 0, 0, 3367622], [0, 0, 0, 3438409], [0, 0, 0, 3509195]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_562 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_562 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_563 : SlimCountTreeJ := .split 3 t_bn_p39_561 t_bn_p39_562

private theorem ok_bn_p39_563 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_563 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_561 ok_bn_p39_562

private def t_bn_p39_564 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 0 .leafJointInward (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_564 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_564 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_565 : SlimCountTreeJ := .split 2 t_bn_p39_563 t_bn_p39_564

private theorem ok_bn_p39_565 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_565 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_563 ok_bn_p39_564

private def t_bn_p39_566 : SlimCountTreeJ := .split 3 t_bn_p39_560 t_bn_p39_565

private theorem ok_bn_p39_566 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_566 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_560 ok_bn_p39_565

private def t_bn_p39_567 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [3], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [3], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p39_567 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨12, 32⟩, uShiftU := ⟨13, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_567 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_568 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 13)⟩, [], [3], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 1160675], [0, 0, 0, 1256342], [0, 0, 0, 1352008], [0, 0, 0, 1447675], [0, 0, 0, 1543341]⟩) (.active ⟨[0, 0, 0, 2009745], [0, 0, 0, 1914079], [0, 0, 0, 1818412], [0, 0, 0, 1722746], [0, 0, 0, 1627079]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 1630319], [0, 0, 0, 1762086], [0, 0, 0, 1893854], [0, 0, 0, 2025622], [0, 0, 0, 2157389]⟩) (.active ⟨[0, 0, 0, 1560968], [0, 0, 0, 1429200], [0, 0, 0, 1297433], [0, 0, 0, 1165665], [0, 0, 0, 1033898]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 1543341], [0, 0, 0, 1639008], [0, 0, 0, 1734674], [0, 0, 0, 1830341], [0, 0, 0, 1926008]⟩) (.active ⟨[0, 0, 0, 1627079], [0, 0, 0, 1531413], [0, 0, 0, 1435746], [0, 0, 0, 1340079], [0, 0, 0, 1244413]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_568 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨13, 32⟩, uShiftU := ⟨14, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_568 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_569 : SlimCountTreeJ := .split 3 t_bn_p39_567 t_bn_p39_568

private theorem ok_bn_p39_569 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_569 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨12, 32⟩, uShiftU := ⟨13, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨13, 32⟩, uShiftU := ⟨14, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_567 ok_bn_p39_568

private def t_bn_p39_570 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 52874063807999076⟩), (false, ⟨false, 52084886872008953⟩), (false, ⟨false, 51690298404013892⟩), (false, ⟨false, 51493004170016361⟩), (false, ⟨false, 51394357053017596⟩), (false, ⟨false, 51345033494518213⟩), (true, ⟨false, 43737653504025831⟩), (true, ⟨false, 40449988010619713⟩), (true, ⟨false, 38806155263916654⟩), (true, ⟨false, 37984238890565124⟩), (true, ⟨false, 37573280703889359⟩), (true, ⟨false, 37367801610551477⟩), (true, ⟨false, 37265062063882536⟩), (true, ⟨false, 37252219620548918⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 8879239], [0, 0, 0, 8811518], [0, 0, 0, 8743797], [0, 0, 0, 8676077], [0, 0, 0, 8608356]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11546845], [0, 0, 0, 11501673], [0, 0, 0, 11456501], [0, 0, 0, 11411330], [0, 0, 0, 11366158]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11366158], [0, 0, 0, 11320986], [0, 0, 0, 11275814], [0, 0, 0, 11230643], [0, 0, 0, 11185471]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 5, true⟩)))

private theorem ok_bn_p39_570 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨48, 128⟩, uShiftU := ⟨49, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_570 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_571 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 52874063807999076⟩), (false, ⟨false, 52084886872008953⟩), (false, ⟨false, 51690298404013892⟩), (false, ⟨false, 51493004170016361⟩), (false, ⟨false, 51394357053017596⟩), (false, ⟨false, 51345033494518213⟩), (true, ⟨false, 43737653504025831⟩), (true, ⟨false, 40449988010619713⟩), (true, ⟨false, 38806155263916654⟩), (true, ⟨false, 37984238890565124⟩), (true, ⟨false, 37573280703889359⟩), (true, ⟨false, 37367801610551477⟩), (true, ⟨false, 37265062063882536⟩), (true, ⟨false, 37252219620548918⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 8608356], [0, 0, 0, 8540635], [0, 0, 0, 8472915], [0, 0, 0, 8405194], [0, 0, 0, 8337473]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11185471], [0, 0, 0, 11140299], [0, 0, 0, 11095128], [0, 0, 0, 11049956], [0, 0, 0, 11004784]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53140161387420452⟩), (false, ⟨false, 47103627009121121⟩), (false, ⟨false, 47009306159460193⟩), (true, ⟨false, 42077735965527216⟩), (true, ⟨false, 36041201587227885⟩), (true, ⟨false, 33022934398078220⟩), (true, ⟨false, 32928613548417292⟩), (true, ⟨false, 32881453123586828⟩), (true, ⟨false, 32869663017379212⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11004784], [0, 0, 0, 10959612], [0, 0, 0, 10914441], [0, 0, 0, 10869269], [0, 0, 0, 10824097]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 8219052], [0, 0, 0, 8185469], [0, 0, 0, 8151885], [0, 0, 0, 8118301], [0, 0, 0, 8084718]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)))

private theorem ok_bn_p39_571 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨49, 128⟩, uShiftU := ⟨50, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_571 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_572 : SlimCountTreeJ := .split 3 t_bn_p39_570 t_bn_p39_571

private theorem ok_bn_p39_572 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨24, 64⟩, uShiftU := ⟨25, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_572 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨48, 128⟩, uShiftU := ⟨49, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨49, 128⟩, uShiftU := ⟨50, 128⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_570 ok_bn_p39_571

private def t_bn_p39_573 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 52874063807999076⟩), (false, ⟨false, 52084886872008953⟩), (false, ⟨false, 51690298404013892⟩), (false, ⟨false, 51493004170016361⟩), (false, ⟨false, 51394357053017596⟩), (false, ⟨false, 51345033494518213⟩), (true, ⟨false, 43737653504025831⟩), (true, ⟨false, 40449988010619713⟩), (true, ⟨false, 38806155263916654⟩), (true, ⟨false, 37984238890565124⟩), (true, ⟨false, 37573280703889359⟩), (true, ⟨false, 37367801610551477⟩), (true, ⟨false, 37265062063882536⟩), (true, ⟨false, 37252219620548918⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 11214326], [0, 0, 0, 11123238], [0, 0, 0, 11032150], [0, 0, 0, 10941063], [0, 0, 0, 10849975]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52980994339468596⟩), (false, ⟨false, 52195158982586896⟩), (false, ⟨false, 51998700143366471⟩), (false, ⟨false, 51986421465915194⟩), (true, ⟨false, 43519725451286217⟩), (true, ⟨false, 40231551584155027⟩), (true, ⟨false, 38587464650589432⟩), (true, ⟨false, 37765421183806634⟩), (true, ⟨false, 37559910317110934⟩), (true, ⟨false, 37508532600437009⟩), (true, ⟨false, 37482843742100046⟩), (true, ⟨false, 37469999312931565⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 8299137], [0, 0, 0, 8231970], [0, 0, 0, 8164803], [0, 0, 0, 8097635], [0, 0, 0, 8030468]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.split 1 (.split 4 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 52874063807999076⟩), (false, ⟨false, 52084886872008953⟩), (false, ⟨false, 51690298404013892⟩), (false, ⟨false, 51493004170016361⟩), (false, ⟨false, 51394357053017596⟩), (false, ⟨false, 51345033494518213⟩), (true, ⟨false, 43737653504025831⟩), (true, ⟨false, 40449988010619713⟩), (true, ⟨false, 38806155263916654⟩), (true, ⟨false, 37984238890565124⟩), (true, ⟨false, 37573280703889359⟩), (true, ⟨false, 37367801610551477⟩), (true, ⟨false, 37265062063882536⟩), (true, ⟨false, 37252219620548918⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 10849975], [0, 0, 0, 10758887], [0, 0, 0, 10667799], [0, 0, 0, 10576711], [0, 0, 0, 10485624]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52980994339468596⟩), (false, ⟨false, 52195158982586896⟩), (false, ⟨false, 51998700143366471⟩), (false, ⟨false, 51986421465915194⟩), (true, ⟨false, 43519725451286217⟩), (true, ⟨false, 40231551584155027⟩), (true, ⟨false, 38587464650589432⟩), (true, ⟨false, 37765421183806634⟩), (true, ⟨false, 37559910317110934⟩), (true, ⟨false, 37508532600437009⟩), (true, ⟨false, 37482843742100046⟩), (true, ⟨false, 37469999312931565⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 8030468], [0, 0, 0, 7963301], [0, 0, 0, 7896134], [0, 0, 0, 7828966], [0, 0, 0, 7761799]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩))))

private theorem ok_bn_p39_573 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨25, 64⟩, uShiftU := ⟨26, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_573 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_574 : SlimCountTreeJ := .split 3 t_bn_p39_572 t_bn_p39_573

private theorem ok_bn_p39_574 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨12, 32⟩, uShiftU := ⟨13, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_574 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨24, 64⟩, uShiftU := ⟨25, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨25, 64⟩, uShiftU := ⟨26, 64⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_572 ok_bn_p39_573

private def t_bn_p39_575 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.split 4 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 52874063807999076⟩), (false, ⟨false, 52084886872008953⟩), (false, ⟨false, 51690298404013892⟩), (false, ⟨false, 51493004170016361⟩), (false, ⟨false, 51394357053017596⟩), (false, ⟨false, 51345033494518213⟩), (true, ⟨false, 43737653504025831⟩), (true, ⟨false, 40449988010619713⟩), (true, ⟨false, 38806155263916654⟩), (true, ⟨false, 37984238890565124⟩), (true, ⟨false, 37573280703889359⟩), (true, ⟨false, 37367801610551477⟩), (true, ⟨false, 37265062063882536⟩), (true, ⟨false, 37252219620548918⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 10485624], [0, 0, 0, 10394536], [0, 0, 0, 10303448], [0, 0, 0, 10212360], [0, 0, 0, 10121273]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52980994339468596⟩), (false, ⟨false, 52195158982586896⟩), (false, ⟨false, 51998700143366471⟩), (false, ⟨false, 51986421465915194⟩), (true, ⟨false, 43519725451286217⟩), (true, ⟨false, 40231551584155027⟩), (true, ⟨false, 38587464650589432⟩), (true, ⟨false, 37765421183806634⟩), (true, ⟨false, 37559910317110934⟩), (true, ⟨false, 37508532600437009⟩), (true, ⟨false, 37482843742100046⟩), (true, ⟨false, 37469999312931565⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 10440015], [0, 0, 0, 10349671], [0, 0, 0, 10259328], [0, 0, 0, 10168984], [0, 0, 0, 10078641]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 54007247208253830⟩), (false, ⟨false, 53181066033719473⟩), (false, ⟨false, 52974520740085883⟩), (true, ⟨false, 43652132099336111⟩), (true, ⟨false, 40347407401198684⟩), (true, ⟨false, 38695045052129971⟩), (true, ⟨false, 38591772405313176⟩), (true, ⟨false, 38540136081904778⟩), (true, ⟨false, 38514317920200579⟩), (true, ⟨false, 38501408839348480⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 7508977], [0, 0, 0, 7441599], [0, 0, 0, 7374220], [0, 0, 0, 7306842], [0, 0, 0, 7239463]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 54007247208253830⟩), (false, ⟨false, 53181066033719473⟩), (false, ⟨false, 52974520740085883⟩), (true, ⟨false, 43652132099336111⟩), (true, ⟨false, 40347407401198684⟩), (true, ⟨false, 38695045052129971⟩), (true, ⟨false, 38591772405313176⟩), (true, ⟨false, 38540136081904778⟩), (true, ⟨false, 38514317920200579⟩), (true, ⟨false, 38501408839348480⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 7239463], [0, 0, 0, 7172085], [0, 0, 0, 7104706], [0, 0, 0, 7037328], [0, 0, 0, 6969949]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 54007247208253830⟩), (false, ⟨false, 53181066033719473⟩), (false, ⟨false, 52974520740085883⟩), (true, ⟨false, 43652132099336111⟩), (true, ⟨false, 40347407401198684⟩), (true, ⟨false, 38695045052129971⟩), (true, ⟨false, 38591772405313176⟩), (true, ⟨false, 38540136081904778⟩), (true, ⟨false, 38514317920200579⟩), (true, ⟨false, 38501408839348480⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 9374937], [0, 0, 0, 9284309], [0, 0, 0, 9193682], [0, 0, 0, 9103054], [0, 0, 0, 9012427]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩)))))

private theorem ok_bn_p39_575 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨13, 32⟩, uShiftU := ⟨14, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_575 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_576 : SlimCountTreeJ := .split 3 t_bn_p39_574 t_bn_p39_575

private theorem ok_bn_p39_576 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_576 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨12, 32⟩, uShiftU := ⟨13, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨13, 32⟩, uShiftU := ⟨14, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_574 ok_bn_p39_575

private def t_bn_p39_577 : SlimCountTreeJ := .split 2 t_bn_p39_569 t_bn_p39_576

private theorem ok_bn_p39_577 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_577 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_569 ok_bn_p39_576

private def t_bn_p39_578 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 2157389], [0, 0, 0, 2289157], [0, 0, 0, 2420924], [0, 0, 0, 2552692], [0, 0, 0, 2684460]⟩) (.active ⟨[0, 0, 0, 1033898], [0, 0, 0, 902130], [0, 0, 0, 770362], [0, 0, 0, 638595], [0, 0, 0, 506827]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 1926008], [0, 0, 0, 2021674], [0, 0, 0, 2117341], [0, 0, 0, 2213007], [0, 0, 0, 2308674]⟩) (.active ⟨[0, 0, 0, 1244413], [0, 0, 0, 1148746], [0, 0, 0, 1053080], [0, 0, 0, 957413], [0, 0, 0, 861746]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 1948985], [0, 0, 0, 2044651], [0, 0, 0, 2140318], [0, 0, 0, 2235985], [0, 0, 0, 2331651]⟩) (.active ⟨[0, 0, 0, 1242302], [0, 0, 0, 1146635], [0, 0, 0, 1050969], [0, 0, 0, 955302], [0, 0, 0, 859636]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 2308674], [0, 0, 0, 2404341], [0, 0, 0, 2500007], [0, 0, 0, 2595674], [0, 0, 0, 2691340]⟩) (.active ⟨[0, 0, 0, 861746], [0, 0, 0, 766080], [0, 0, 0, 670413], [0, 0, 0, 574747], [0, 0, 0, 479080]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 2331651], [0, 0, 0, 2427318], [0, 0, 0, 2522984], [0, 0, 0, 2618651], [0, 0, 0, 2714318]⟩) (.active ⟨[0, 0, 0, 859636], [0, 0, 0, 763969], [0, 0, 0, 668302], [0, 0, 0, 572636], [0, 0, 0, 476969]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 2691340], [0, 0, 0, 2787007], [0, 0, 0, 2882674], [0, 0, 0, 2978340], [0, 0, 0, 3074007]⟩) (.active ⟨[0, 0, 0, 479080], [0, 0, 0, 383413], [0, 0, 0, 287747], [0, 0, 0, 192080], [0, 0, 0, 96414]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 2714318], [0, 0, 0, 2809984], [0, 0, 0, 2905651], [0, 0, 0, 3001317], [0, 0, 0, 3096984]⟩) (.active ⟨[0, 0, 0, 476969], [0, 0, 0, 381303], [0, 0, 0, 285636], [0, 0, 0, 189969], [0, 0, 0, 94303]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68697848923384355⟩), (false, ⟨false, 67192938518701790⟩), (false, ⟨false, 66440483316360507⟩), (false, ⟨false, 66064255715189866⟩), (false, ⟨false, 65970198814897205⟩), (false, ⟨false, 65958441702360622⟩), (true, ⟨false, 24078566474921040⟩), (true, ⟨false, 18058924856190780⟩), (true, ⟨false, 15049104046825650⟩), (true, ⟨false, 14672876445655008⟩), (true, ⟨false, 14578819545362347⟩), (true, ⟨false, 14531791095216017⟩), (true, ⟨false, 14508276870142852⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 3074007], [0, 0, 0, 3169673], [0, 0, 0, 3265340], [0, 0, 0, 3361006], [0, 0, 0, 3456673]⟩) (.active ⟨[0, 0, 0, 96414], [0, 0, 0, 747], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_578 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_578 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_579 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3096984], [0, 0, 0, 3192651], [0, 0, 0, 3288317], [0, 0, 0, 3383984], [0, 0, 0, 3479650]⟩) (.active ⟨[0, 0, 0, 94303], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2358153], [0, 0, 0, 2429278], [0, 0, 0, 2500403], [0, 0, 0, 2571528], [0, 0, 0, 2642653]⟩) (.active ⟨[0, 0, 0, 812267], [0, 0, 0, 741142], [0, 0, 0, 670018], [0, 0, 0, 598893], [0, 0, 0, 527768]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3479650], [0, 0, 0, 3575317], [0, 0, 0, 3670983], [0, 0, 0, 3766650], [0, 0, 0, 3862317]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2642653], [0, 0, 0, 2713777], [0, 0, 0, 2784902], [0, 0, 0, 2856027], [0, 0, 0, 2927152]⟩) (.active ⟨[0, 0, 0, 527768], [0, 0, 0, 456643], [0, 0, 0, 385518], [0, 0, 0, 314393], [0, 0, 0, 243268]⟩))⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3862317], [0, 0, 0, 3957983], [0, 0, 0, 4053650], [0, 0, 0, 4149316], [0, 0, 0, 4244983]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2927152], [0, 0, 0, 2998277], [0, 0, 0, 3069402], [0, 0, 0, 3140527], [0, 0, 0, 3211652]⟩) (.active ⟨[0, 0, 0, 243268], [0, 0, 0, 172143], [0, 0, 0, 101019], [0, 0, 0, 29894], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4244983], [0, 0, 0, 4340650], [0, 0, 0, 4436316], [0, 0, 0, 4531983], [0, 0, 0, 4627649]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3211652], [0, 0, 0, 3282776], [0, 0, 0, 3353901], [0, 0, 0, 3425026], [0, 0, 0, 3496151]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_579 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_579 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_580 : SlimCountTreeJ := .split 3 t_bn_p39_578 t_bn_p39_579

private theorem ok_bn_p39_580 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_580 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_578 ok_bn_p39_579

private def t_bn_p39_581 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 54007247208253830⟩), (false, ⟨false, 53181066033719473⟩), (false, ⟨false, 52974520740085883⟩), (true, ⟨false, 43652132099336111⟩), (true, ⟨false, 40347407401198684⟩), (true, ⟨false, 38695045052129971⟩), (true, ⟨false, 38591772405313176⟩), (true, ⟨false, 38540136081904778⟩), (true, ⟨false, 38514317920200579⟩), (true, ⟨false, 38501408839348480⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 9012427], [0, 0, 0, 8921799], [0, 0, 0, 8831171], [0, 0, 0, 8740544], [0, 0, 0, 8649916]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6194622], [0, 0, 0, 6127244], [0, 0, 0, 6059865], [0, 0, 0, 5992487], [0, 0, 0, 5925108]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7969572], [0, 0, 0, 7878945], [0, 0, 0, 7788317], [0, 0, 0, 7697690], [0, 0, 0, 7607062]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7607062], [0, 0, 0, 7516435], [0, 0, 0, 7425807], [0, 0, 0, 7335180], [0, 0, 0, 7244552]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)))))

private theorem ok_bn_p39_581 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_581 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_582 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7244552], [0, 0, 0, 7153924], [0, 0, 0, 7063297], [0, 0, 0, 6972669], [0, 0, 0, 6882042]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [3], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6882042], [0, 0, 0, 6791414], [0, 0, 0, 6700787], [0, 0, 0, 6610159], [0, 0, 0, 6519532]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [3], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4847052], [0, 0, 0, 4779673], [0, 0, 0, 4712295], [0, 0, 0, 4644916], [0, 0, 0, 4577538]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [3], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4577538], [0, 0, 0, 4510159], [0, 0, 0, 4442781], [0, 0, 0, 4375402], [0, 0, 0, 4308024]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p39_582 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_582 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_583 : SlimCountTreeJ := .split 3 t_bn_p39_581 t_bn_p39_582

private theorem ok_bn_p39_583 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_583 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_581 ok_bn_p39_582

private def t_bn_p39_584 : SlimCountTreeJ := .split 2 t_bn_p39_580 t_bn_p39_583

private theorem ok_bn_p39_584 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_584 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_580 ok_bn_p39_583

private def t_bn_p39_585 : SlimCountTreeJ := .split 3 t_bn_p39_577 t_bn_p39_584

private theorem ok_bn_p39_585 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_585 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_577 ok_bn_p39_584

private def t_bn_p39_586 : SlimCountTreeJ := .split 0 t_bn_p39_566 t_bn_p39_585

private theorem ok_bn_p39_586 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_586 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_566 ok_bn_p39_585

private def t_bn_p39_587 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 67420541961578342⟩), (false, ⟨false, 62302314579717715⟩), (false, ⟨false, 61022757734252558⟩), (false, ⟨false, 60382979311519980⟩), (false, ⟨false, 60063090100153691⟩), (false, ⟨false, 59903145494470546⟩), (false, ⟨false, 59823173191628974⟩), (true, ⟨false, 20472909527442506⟩), (true, ⟨false, 10236454763721253⟩), (true, ⟨false, 8956897918256096⟩), (true, ⟨false, 8317119495523517⟩), (true, ⟨false, 8157174889840372⟩), (true, ⟨false, 8117188738419586⟩), (true, ⟨false, 8107192200564389⟩)], [(false, ⟨false, 59018451894285652⟩), (false, ⟨false, 58616091245613991⟩), (false, ⟨false, 58414910921278161⟩), (false, ⟨false, 58314320759110246⟩), (false, ⟨false, 58264025678026288⟩), (false, ⟨false, 58238878137484309⟩), (false, ⟨false, 58226304367213320⟩), (false, ⟨false, 58220017482077825⟩), (false, ⟨false, 58216874039510078⟩), (false, ⟨false, 58128833089468091⟩), (false, ⟨false, 58084812614447098⟩), (false, ⟨false, 58062802376936601⟩), (false, ⟨false, 58051797258181353⟩), (false, ⟨false, 58046294698803729⟩), (false, ⟨false, 58043543419114917⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 418380], [0, 0, 0, 1550965], [0, 0, 0, 2683550], [0, 0, 0, 3816135]⟩) (.active ⟨[0, 0, 0, 3862322], [0, 0, 0, 2729737], [0, 0, 0, 1597152], [0, 0, 0, 464567], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 67780460286876192⟩), (false, ⟨false, 62752212486340028⟩), (false, ⟨false, 60238088586071946⟩), (false, ⟨false, 60080955842305190⟩), (false, ⟨false, 60071135045819767⟩), (true, ⟨false, 20112991202144655⟩), (true, ⟨false, 10056495601072327⟩), (true, ⟨false, 8799433650938286⟩), (true, ⟨false, 8170902675871265⟩), (true, ⟨false, 8013769932104510⟩), (true, ⟨false, 7935203560221132⟩), (true, ⟨false, 7895920374279443⟩), (true, ⟨false, 7876278781308599⟩), (true, ⟨false, 7866457984823177⟩)], [(false, ⟨false, 59295905923251752⟩), (false, ⟨false, 58908291361967745⟩), (false, ⟨false, 58714484081325741⟩), (false, ⟨false, 58617580441004739⟩), (false, ⟨false, 58569128620844238⟩), (false, ⟨false, 58544902710763988⟩), (false, ⟨false, 58532789755723863⟩), (false, ⟨false, 58526733278203800⟩), (false, ⟨false, 58523705039443769⟩), (false, ⟨false, 58354076352651390⟩), (false, ⟨false, 58269262009255200⟩), (false, ⟨false, 58226854837557105⟩), (false, ⟨false, 58205651251708058⟩), (false, ⟨false, 58195049458783534⟩), (false, ⟨false, 58189748562321272⟩), (false, ⟨false, 58187098114090141⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 389361], [0, 0, 0, 1527359], [0, 0, 0, 2665358], [0, 0, 0, 3803356]⟩) (.active ⟨[0, 0, 0, 3878000], [0, 0, 0, 2740002], [0, 0, 0, 1602004], [0, 0, 0, 464006], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))

private theorem ok_bn_p39_587 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨101507, 500000⟩, lamU := ⟨116008, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_587 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_588 : SlimCountTreeJ := .split 1 t_bn_p39_586 t_bn_p39_587

private theorem ok_bn_p39_588 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_588 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨101507, 500000⟩, lamU := ⟨116008, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_586 ok_bn_p39_587

private def t_bn_p39_589 : SlimCountTreeJ := .split 3 t_bn_p39_555 t_bn_p39_588

private theorem ok_bn_p39_589 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_589 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_555 ok_bn_p39_588

private def t_bn_p39_590 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_590 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_590 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_591 : SlimCountTreeJ := .split 2 t_bn_p39_589 t_bn_p39_590

private theorem ok_bn_p39_591 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_591 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_589 ok_bn_p39_590

private def t_bn_p39_592 : SlimCountTreeJ := .split 1 t_bn_p39_492 t_bn_p39_591

private theorem ok_bn_p39_592 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_592 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_492 ok_bn_p39_591

private def t_bn_p39_593 : SlimCountTreeJ := .split 3 t_bn_p39_337 t_bn_p39_592

private theorem ok_bn_p39_593 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_593 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_337 ok_bn_p39_592

private def t_bn_p39_594 : SlimCountTreeJ := .split 1 t_bn_p39_106 t_bn_p39_593

private theorem ok_bn_p39_594 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_594 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_106 ok_bn_p39_593

private def t_bn_p39_595 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p39_595 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨14501, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_595 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_596 : SlimCountTreeJ :=
  (.slim (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩)))

private theorem ok_bn_p39_596 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_596 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_597 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_597 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_597 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_598 : SlimCountTreeJ := .split 1 t_bn_p39_596 t_bn_p39_597

private theorem ok_bn_p39_598 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_598 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 500000⟩, lamU := ⟨43503, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 500000⟩, lamU := ⟨58004, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_596 ok_bn_p39_597

private def t_bn_p39_599 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_599 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_599 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_600 : SlimCountTreeJ := .split 3 t_bn_p39_598 t_bn_p39_599

private theorem ok_bn_p39_600 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_600 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_598 ok_bn_p39_599

private def t_bn_p39_601 : SlimCountTreeJ := .split 1 t_bn_p39_595 t_bn_p39_600

private theorem ok_bn_p39_601 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_601 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨14501, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 250000⟩, lamU := ⟨29002, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_595 ok_bn_p39_600

private def t_bn_p39_602 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p39_602 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_602 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_603 : SlimCountTreeJ := .split 3 t_bn_p39_601 t_bn_p39_602

private theorem ok_bn_p39_603 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_603 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_601 ok_bn_p39_602

private def t_bn_p39_604 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_604 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_604 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_605 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_605 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_605 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_606 : SlimCountTreeJ := .split 3 t_bn_p39_604 t_bn_p39_605

private theorem ok_bn_p39_606 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_606 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_604 ok_bn_p39_605

private def t_bn_p39_607 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_607 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_607 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_608 : SlimCountTreeJ := .split 2 t_bn_p39_606 t_bn_p39_607

private theorem ok_bn_p39_608 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_608 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_606 ok_bn_p39_607

private def t_bn_p39_609 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_609 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_609 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_610 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_610 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_610 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_611 : SlimCountTreeJ := .split 3 t_bn_p39_609 t_bn_p39_610

private theorem ok_bn_p39_611 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_611 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_609 ok_bn_p39_610

private def t_bn_p39_612 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4, 6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p39_612 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_612 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_613 : SlimCountTreeJ := .split 2 t_bn_p39_611 t_bn_p39_612

private theorem ok_bn_p39_613 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_613 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_611 ok_bn_p39_612

private def t_bn_p39_614 : SlimCountTreeJ := .split 0 t_bn_p39_608 t_bn_p39_613

private theorem ok_bn_p39_614 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_614 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_608 ok_bn_p39_613

private def t_bn_p39_615 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5602212], [0, 0, 0, 5429801], [0, 0, 0, 6190875], [0, 0, 0, 6951949], [0, 0, 0, 7713023]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5578102], [0, 0, 0, 5395641], [0, 0, 0, 6158904], [0, 0, 0, 6922167], [0, 0, 0, 7685430]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5705385], [0, 0, 0, 5519794], [0, 0, 0, 6280868], [0, 0, 0, 7041942], [0, 0, 0, 7803016]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5680334], [0, 0, 0, 5485371], [0, 0, 0, 6248634], [0, 0, 0, 7011897], [0, 0, 0, 7775160]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p39_615 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_615 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_616 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5834139], [0, 0, 0, 6401599], [0, 0, 0, 6969059], [0, 0, 0, 7536519], [0, 0, 0, 8103979]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_616 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_616 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_617 : SlimCountTreeJ := .split 3 t_bn_p39_615 t_bn_p39_616

private theorem ok_bn_p39_617 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_617 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_615 ok_bn_p39_616

private def t_bn_p39_618 : SlimCountTreeJ :=
  (.split 2 (.split 0 .leafJointInward (.split 4 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p39_618 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_618 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_619 : SlimCountTreeJ :=
  (.split 2 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p39_619 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨13553, 400000⟩, a0U := ⟨27106, 400000⟩ } t_bn_p39_619 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_620 : SlimCountTreeJ := .split 4 t_bn_p39_618 t_bn_p39_619

private theorem ok_bn_p39_620 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_620 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨13553, 400000⟩, a0U := ⟨27106, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_618 ok_bn_p39_619

private def t_bn_p39_621 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_621 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ } t_bn_p39_621 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_622 : SlimCountTreeJ := .split 4 t_bn_p39_620 t_bn_p39_621

private theorem ok_bn_p39_622 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_622 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_620 ok_bn_p39_621

private def t_bn_p39_623 : SlimCountTreeJ := .split 2 t_bn_p39_617 t_bn_p39_622

private theorem ok_bn_p39_623 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_623 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_617 ok_bn_p39_622

private def t_bn_p39_624 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7684257], [0, 0, 0, 7182413], [0, 0, 0, 7420602], [0, 0, 0, 7947590], [0, 0, 0, 8474578]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 5, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5577501], [0, 0, 0, 5216127], [0, 0, 0, 5377431], [0, 0, 0, 5760893], [0, 0, 0, 6144355]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [2, 3, 4, 6, 8], 4, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4223280], [0, 0, 0, 4072181], [0, 0, 0, 4641091], [0, 0, 0, 5210001], [0, 0, 0, 5778911]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4221680], [0, 0, 0, 4064659], [0, 0, 0, 4634841], [0, 0, 0, 5205023], [0, 0, 0, 5775205]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p39_624 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_624 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_625 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5797884], [0, 0, 0, 6366794], [0, 0, 0, 6935704], [0, 0, 0, 7504614], [0, 0, 0, 8073524]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5775205], [0, 0, 0, 6345387], [0, 0, 0, 6915569], [0, 0, 0, 7485751], [0, 0, 0, 8055933]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_625 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_625 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_626 : SlimCountTreeJ := .split 3 t_bn_p39_624 t_bn_p39_625

private theorem ok_bn_p39_626 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_626 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_624 ok_bn_p39_625

private def t_bn_p39_627 : SlimCountTreeJ :=
  (.split 0 (.split 4 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward)) (.split 4 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(true, ⟨false, 65903475604015181⟩), (true, ⟨false, 58434324981076086⟩), (true, ⟨false, 58200914024109239⟩), (true, ⟨false, 58084208545625815⟩), (true, ⟨false, 58025855806384103⟩), (true, ⟨false, 58011267621573675⟩)], [], (.coupledZero 13)⟩, [], [3], 3, true⟩))) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 34180880019861306⟩), (false, ⟨false, 33570507162363782⟩), (false, ⟨false, 33417913947989401⟩), (true, ⟨false, 61960124399248546⟩), (true, ⟨false, 55476811577501110⟩), (true, ⟨false, 52235155166627392⟩), (true, ⟨false, 51424741063908962⟩), (true, ⟨false, 51019534012549747⟩), (true, ⟨false, 50918232249709943⟩), (true, ⟨false, 50892906808999992⟩), (true, ⟨false, 50880244088645016⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_627 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_627 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_628 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_628 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_628 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_629 : SlimCountTreeJ := .split 2 t_bn_p39_627 t_bn_p39_628

private theorem ok_bn_p39_629 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ } t_bn_p39_629 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_627 ok_bn_p39_628

private def t_bn_p39_630 : SlimCountTreeJ :=
  (.split 2 (.split 0 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 48829828599801865⟩), (false, ⟨false, 43946845739821678⟩), (false, ⟨false, 41505354309831585⟩), (false, ⟨false, 40284608594836538⟩), (false, ⟨false, 39979422166087776⟩), (false, ⟨false, 39903125558900585⟩), (false, ⟨false, 39864977255306990⟩), (false, ⟨false, 39845903103510192⟩), (false, ⟨false, 39836366027611793⟩), (true, ⟨false, 48777815863001990⟩), (true, ⟨false, 38986001671344213⟩), (true, ⟨false, 34090094575515325⟩), (true, ⟨false, 31642141027600881⟩), (true, ⟨false, 30418164253643659⟩), (true, ⟨false, 30112170060154353⟩), (true, ⟨false, 30035671511782026⟩)], [(false, ⟨false, 39643240240669217⟩), (false, ⟨false, 39546677347197929⟩), (false, ⟨false, 39498395900462285⟩), (false, ⟨false, 39474255177094463⟩), (false, ⟨false, 39471237586673485⟩), (false, ⟨false, 39469728791462996⟩), (false, ⟨false, 39469540192061684⟩), (true, ⟨false, 29614929495734231⟩), (true, ⟨false, 29509743991722282⟩), (true, ⟨false, 29483447615719295⟩), (true, ⟨false, 29476873521718548⟩), (true, ⟨false, 29473586474718174⟩), (true, ⟨false, 29471942951217987⟩), (true, ⟨false, 29471121189467894⟩), (true, ⟨false, 29470710308592847⟩), (true, ⟨false, 29470504868155324⟩), (false, ⟨false, 39368120864006636⟩), (false, ⟨false, 39342766031992874⟩), (false, ⟨false, 39330088615985993⟩), (false, ⟨false, 39326919261984272⟩), (false, ⟨false, 39325334584983412⟩), (false, ⟨false, 39324542246482982⟩), (false, ⟨false, 39324146077232767⟩), (false, ⟨false, 39323947992607659⟩), (false, ⟨false, 39323848950295105⟩), (true, ⟨false, 29453235031376018⟩), (true, ⟨false, 29448917572181191⟩), (true, ⟨false, 29446758842583778⟩), (true, ⟨false, 29446219160184424⟩), (true, ⟨false, 29445949318984747⟩), (true, ⟨false, 29445881858684828⟩)], (.ownSingle 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.slim (.split 4 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 48829828599801865⟩), (false, ⟨false, 43946845739821678⟩), (false, ⟨false, 41505354309831585⟩), (false, ⟨false, 40894981452334061⟩), (false, ⟨false, 40818684845146870⟩), (false, ⟨false, 40780536541553275⟩), (false, ⟨false, 40761462389756477⟩), (false, ⟨false, 40756693851807277⟩), (true, ⟨false, 48591471368062293⟩), (true, ⟨false, 38706484928934668⟩), (true, ⟨false, 33763991709370855⟩), (true, ⟨false, 31292745099588949⟩), (true, ⟨false, 30674933447143472⟩)], [(false, ⟨false, 40703792883933346⟩), (false, ⟨false, 40677342399996380⟩), (false, ⟨false, 40664117158027897⟩), (false, ⟨false, 40660810847535776⟩), (false, ⟨false, 40659157692289716⟩), (false, ⟨false, 40658331114666686⟩), (false, ⟨false, 40657917825855171⟩), (true, ⟨false, 30443254077476418⟩), (true, ⟨false, 30385334235059654⟩), (true, ⟨false, 30356374313851272⟩), (true, ⟨false, 30341894353247081⟩), (true, ⟨false, 30334654372944986⟩), (true, ⟨false, 30331034382793938⟩), (true, ⟨false, 30329224387718414⟩), (true, ⟨false, 30328319390180652⟩), (true, ⟨false, 30327866891411771⟩), (false, ⟨false, 40608103608792243⟩), (false, ⟨false, 40583196500260779⟩), (false, ⟨false, 40576969723127913⟩), (false, ⟨false, 40573856334561480⟩), (false, ⟨false, 40573077987419871⟩), (false, ⟨false, 40572688813849067⟩), (true, ⟨false, 30316098388274234⟩), (true, ⟨false, 30313156262489849⟩), (true, ⟨false, 30312420731043753⟩), (true, ⟨false, 30312052965320705⟩)], (.coupled 13 ⟨[0, 0, 345905], [0, 0, 448111], [0, 0, 550318], [0, 0, 652525], [0, 0, 754732]⟩)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p39_630 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨13553, 400000⟩, a0U := ⟨27106, 400000⟩ } t_bn_p39_630 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_631 : SlimCountTreeJ := .split 4 t_bn_p39_629 t_bn_p39_630

private theorem ok_bn_p39_631 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ } t_bn_p39_631 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 400000⟩, a0U := ⟨13553, 400000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨13553, 400000⟩, a0U := ⟨27106, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_629 ok_bn_p39_630

private def t_bn_p39_632 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_632 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ } t_bn_p39_632 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_633 : SlimCountTreeJ := .split 4 t_bn_p39_631 t_bn_p39_632

private theorem ok_bn_p39_633 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_633 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨13553, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨13553, 200000⟩, a0U := ⟨27106, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_631 ok_bn_p39_632

private def t_bn_p39_634 : SlimCountTreeJ := .split 2 t_bn_p39_626 t_bn_p39_633

private theorem ok_bn_p39_634 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_634 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_626 ok_bn_p39_633

private def t_bn_p39_635 : SlimCountTreeJ := .split 0 t_bn_p39_623 t_bn_p39_634

private theorem ok_bn_p39_635 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_635 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_623 ok_bn_p39_634

private def t_bn_p39_636 : SlimCountTreeJ := .split 1 t_bn_p39_614 t_bn_p39_635

private theorem ok_bn_p39_636 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_636 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_614 ok_bn_p39_635

private def t_bn_p39_637 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p39_637 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_637 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_638 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p39_638 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_638 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_639 : SlimCountTreeJ := .split 0 t_bn_p39_637 t_bn_p39_638

private theorem ok_bn_p39_639 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_639 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_637 ok_bn_p39_638

private def t_bn_p39_640 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p39_640 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_640 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_641 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_641 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_641 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_642 : SlimCountTreeJ := .split 2 t_bn_p39_640 t_bn_p39_641

private theorem ok_bn_p39_642 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_642 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_640 ok_bn_p39_641

private def t_bn_p39_643 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 6, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 5, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p39_643 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_643 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_644 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_644 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_644 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_645 : SlimCountTreeJ := .split 2 t_bn_p39_643 t_bn_p39_644

private theorem ok_bn_p39_645 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_645 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_643 ok_bn_p39_644

private def t_bn_p39_646 : SlimCountTreeJ := .split 0 t_bn_p39_642 t_bn_p39_645

private theorem ok_bn_p39_646 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_646 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_642 ok_bn_p39_645

private def t_bn_p39_647 : SlimCountTreeJ := .split 1 t_bn_p39_639 t_bn_p39_646

private theorem ok_bn_p39_647 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_647 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_639 ok_bn_p39_646

private def t_bn_p39_648 : SlimCountTreeJ := .split 3 t_bn_p39_636 t_bn_p39_647

private theorem ok_bn_p39_648 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_648 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_636 ok_bn_p39_647

private def t_bn_p39_649 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4645504], [0, 0, 0, 4740716], [0, 0, 0, 4835927], [0, 0, 0, 4931139], [0, 0, 0, 5026350]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3509195], [0, 0, 0, 3579982], [0, 0, 0, 3650768], [0, 0, 0, 3721555], [0, 0, 0, 3792341]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5026350], [0, 0, 0, 5121562], [0, 0, 0, 5216773], [0, 0, 0, 5311985], [0, 0, 0, 5407196]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3792341], [0, 0, 0, 3863128], [0, 0, 0, 3933915], [0, 0, 0, 4004701], [0, 0, 0, 4075487]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5414528], [0, 0, 0, 5509739], [0, 0, 0, 5604951], [0, 0, 0, 5700163], [0, 0, 0, 5795374]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4081175], [0, 0, 0, 4151961], [0, 0, 0, 4222748], [0, 0, 0, 4293534], [0, 0, 0, 4364321]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5805008], [0, 0, 0, 5900219], [0, 0, 0, 5995431], [0, 0, 0, 6090642], [0, 0, 0, 6185854]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4371479], [0, 0, 0, 4442265], [0, 0, 0, 4513052], [0, 0, 0, 4583838], [0, 0, 0, 4654625]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_649 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_649 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_650 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6195948], [0, 0, 0, 6291159], [0, 0, 0, 6386371], [0, 0, 0, 6481582], [0, 0, 0, 6576794]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4662123], [0, 0, 0, 4732910], [0, 0, 0, 4803696], [0, 0, 0, 4874483], [0, 0, 0, 4945269]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4897471], [0, 0, 0, 4968257], [0, 0, 0, 5039044], [0, 0, 0, 5109830], [0, 0, 0, 5180617]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4953108], [0, 0, 0, 5023895], [0, 0, 0, 5094681], [0, 0, 0, 5165468], [0, 0, 0, 5236254]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5188805], [0, 0, 0, 5259592], [0, 0, 0, 5330378], [0, 0, 0, 5401165], [0, 0, 0, 5471952]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5244433], [0, 0, 0, 5315220], [0, 0, 0, 5386007], [0, 0, 0, 5456793], [0, 0, 0, 5527580]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5480482], [0, 0, 0, 5551268], [0, 0, 0, 5622055], [0, 0, 0, 5692842], [0, 0, 0, 5763628]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5536099], [0, 0, 0, 5606886], [0, 0, 0, 5677672], [0, 0, 0, 5748459], [0, 0, 0, 5819246]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_650 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_650 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_651 : SlimCountTreeJ := .split 3 t_bn_p39_649 t_bn_p39_650

private theorem ok_bn_p39_651 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_651 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_649 ok_bn_p39_650

private def t_bn_p39_652 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 0 .leafJointInward (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_652 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_652 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_653 : SlimCountTreeJ := .split 2 t_bn_p39_651 t_bn_p39_652

private theorem ok_bn_p39_653 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_653 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_651 ok_bn_p39_652

private def t_bn_p39_654 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5828106], [0, 0, 0, 5898892], [0, 0, 0, 5969679], [0, 0, 0, 6040465], [0, 0, 0, 6111252]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4644411], [0, 0, 0, 4698126], [0, 0, 0, 4751841], [0, 0, 0, 4805557], [0, 0, 0, 4859272]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4866512], [0, 0, 0, 4920227], [0, 0, 0, 4973943], [0, 0, 0, 5027658], [0, 0, 0, 5081373]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 63880132011443713⟩), (false, ⟨false, 62422838161494495⟩), (false, ⟨false, 62058514699007190⟩), (false, ⟨false, 61876352967763538⟩), (true, ⟨false, 23316701599187485⟩), (true, ⟨false, 17487526199390613⟩), (true, ⟨false, 16030232349441395⟩), (true, ⟨false, 15301585424466786⟩), (true, ⟨false, 14937261961979481⟩), (true, ⟨false, 14755100230735829⟩), (true, ⟨false, 14732330014330372⟩)], [(false, ⟨false, 61793099364031087⟩), (false, ⟨false, 61751472562164862⟩), (false, ⟨false, 61730659161231749⟩), (false, ⟨false, 61720252460765193⟩), (false, ⟨false, 61715049110531915⟩), (false, ⟨false, 61694393232896880⟩), (false, ⟨false, 61689229263488121⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 4025962], [0, 0, 0, 4067456], [0, 0, 0, 4108950], [0, 0, 0, 4150444], [0, 0, 0, 4191938]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))) (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 3201773], [0, 0, 0, 3332008], [0, 0, 0, 3462243], [0, 0, 0, 3592478], [0, 0, 0, 3722712]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 4 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 40692587878900374⟩), (true, ⟨false, 34915108242011957⟩), (true, ⟨false, 33470738332789853⟩), (true, ⟨false, 32748553378178801⟩), (true, ⟨false, 32387460900873275⟩), (true, ⟨false, 32297187781546893⟩), (true, ⟨false, 32252051221883702⟩)], [], (.normalized 15 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56162993458226488⟩), (false, ⟨false, 47613428169033990⟩), (false, ⟨false, 45476036846735865⟩), (false, ⟨false, 45342449889092232⟩), (false, ⟨false, 45309053149681323⟩), (true, ⟨false, 34681799909731704⟩), (true, ⟨false, 26132234620539206⟩), (true, ⟨false, 23994843298241081⟩), (true, ⟨false, 23727669382953815⟩), (true, ⟨false, 23594082425310182⟩), (true, ⟨false, 23527288946488366⟩), (true, ⟨false, 23510590576782912⟩), (true, ⟨false, 23502241391930185⟩)], [], (.coupled 14 ⟨[0, 0, 409627], [0, 0, 447362], [0, 0, 485096], [0, 0, 522831], [0, 0, 560565]⟩)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_654 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_654 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_655 : SlimCountTreeJ := .split 3 t_bn_p39_653 t_bn_p39_654

private theorem ok_bn_p39_655 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_31 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_655 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_653 ok_bn_p39_654

private def t_bn_p39_656 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4627649], [0, 0, 0, 4723316], [0, 0, 0, 4818983], [0, 0, 0, 4914649], [0, 0, 0, 5010316]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3496151], [0, 0, 0, 3567276], [0, 0, 0, 3638401], [0, 0, 0, 3709526], [0, 0, 0, 3780651]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3725001], [0, 0, 0, 3796126], [0, 0, 0, 3867251], [0, 0, 0, 3938375], [0, 0, 0, 4009500]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3780651], [0, 0, 0, 3851776], [0, 0, 0, 3922900], [0, 0, 0, 3994025], [0, 0, 0, 4065150]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4009500], [0, 0, 0, 4080625], [0, 0, 0, 4151750], [0, 0, 0, 4222875], [0, 0, 0, 4293999]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4065150], [0, 0, 0, 4136275], [0, 0, 0, 4207400], [0, 0, 0, 4278524], [0, 0, 0, 4349649]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4293999], [0, 0, 0, 4365124], [0, 0, 0, 4436249], [0, 0, 0, 4507374], [0, 0, 0, 4578499]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4349649], [0, 0, 0, 4420774], [0, 0, 0, 4491899], [0, 0, 0, 4563024], [0, 0, 0, 4634149]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_656 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_656 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_657 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4578499], [0, 0, 0, 4649624], [0, 0, 0, 4720749], [0, 0, 0, 4791874], [0, 0, 0, 4862998]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4634149], [0, 0, 0, 4705274], [0, 0, 0, 4776399], [0, 0, 0, 4847523], [0, 0, 0, 4918648]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4862998], [0, 0, 0, 4934123], [0, 0, 0, 5005248], [0, 0, 0, 5076373], [0, 0, 0, 5147498]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3732440], [0, 0, 0, 3786412], [0, 0, 0, 3840384], [0, 0, 0, 3894356], [0, 0, 0, 3948328]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5147498], [0, 0, 0, 5218623], [0, 0, 0, 5289748], [0, 0, 0, 5360873], [0, 0, 0, 5431997]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3948328], [0, 0, 0, 4002300], [0, 0, 0, 4056272], [0, 0, 0, 4110244], [0, 0, 0, 4164216]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5431997], [0, 0, 0, 5503122], [0, 0, 0, 5574247], [0, 0, 0, 5645372], [0, 0, 0, 5716497]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4164216], [0, 0, 0, 4218188], [0, 0, 0, 4272161], [0, 0, 0, 4326133], [0, 0, 0, 4380105]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_657 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_657 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_658 : SlimCountTreeJ := .split 3 t_bn_p39_656 t_bn_p39_657

private theorem ok_bn_p39_658 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_658 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_656 ok_bn_p39_657

private def t_bn_p39_659 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4308024], [0, 0, 0, 4240645], [0, 0, 0, 4173267], [0, 0, 0, 4105888], [0, 0, 0, 4038510]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51978949640881076⟩), (false, ⟨false, 46420759305404692⟩), (false, ⟨false, 45031211721535596⟩), (false, ⟨false, 44683824825568322⟩), (false, ⟨false, 44596978101576503⟩), (false, ⟨false, 44553554739580594⟩), (false, ⟨false, 44531843058582639⟩), (false, ⟨false, 44520987218083662⟩), (true, ⟨false, 40797465757424319⟩), (true, ⟨false, 35239275421947935⟩), (true, ⟨false, 32460180254209743⟩), (true, ⟨false, 31070632670340647⟩), (true, ⟨false, 30723245774373373⟩), (true, ⟨false, 30679822412377463⟩), (true, ⟨false, 30658110731379508⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4038510], [0, 0, 0, 3971131], [0, 0, 0, 4003182], [0, 0, 0, 4074307], [0, 0, 0, 4145432]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3121258], [0, 0, 0, 3070129], [0, 0, 0, 3088074], [0, 0, 0, 3142046], [0, 0, 0, 3196018]⟩) (.active ⟨[0, 0, 0, 49162], [0, 0, 0, 100291], [0, 0, 0, 82346], [0, 0, 0, 28374], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4145432], [0, 0, 0, 4216557], [0, 0, 0, 4287682], [0, 0, 0, 4358807], [0, 0, 0, 4429932]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3196018], [0, 0, 0, 3249990], [0, 0, 0, 3303962], [0, 0, 0, 3357934], [0, 0, 0, 3411906]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4429932], [0, 0, 0, 4501057], [0, 0, 0, 4572182], [0, 0, 0, 4643306], [0, 0, 0, 4714431]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4496245], [0, 0, 0, 4567370], [0, 0, 0, 4638495], [0, 0, 0, 4709619], [0, 0, 0, 4780744]⟩) (.active ⟨[403777, 0, 0, 0], [336398, 0, 0, 0], [269020, 0, 0, 0], [201641, 0, 0, 0], [134263, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))))

private theorem ok_bn_p39_659 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_659 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_660 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4714431], [0, 0, 0, 4785556], [0, 0, 0, 4856681], [0, 0, 0, 4927806], [0, 0, 0, 4998931]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4780744], [0, 0, 0, 4851869], [0, 0, 0, 4922994], [0, 0, 0, 4994119], [0, 0, 0, 5065244]⟩) (.active ⟨[134263, 0, 0, 0], [66884, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4998931], [0, 0, 0, 5070056], [0, 0, 0, 5141181], [0, 0, 0, 5212305], [0, 0, 0, 5283430]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5065244], [0, 0, 0, 5136369], [0, 0, 0, 5207494], [0, 0, 0, 5278619], [0, 0, 0, 5349743]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5283430], [0, 0, 0, 5354555], [0, 0, 0, 5425680], [0, 0, 0, 5496805], [0, 0, 0, 5567930]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4059570], [0, 0, 0, 4113542], [0, 0, 0, 4167514], [0, 0, 0, 4221486], [0, 0, 0, 4275458]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5567930], [0, 0, 0, 5639055], [0, 0, 0, 5710180], [0, 0, 0, 5781305], [0, 0, 0, 5852429]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4275458], [0, 0, 0, 4329430], [0, 0, 0, 4383402], [0, 0, 0, 4437374], [0, 0, 0, 4491346]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_660 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_660 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_661 : SlimCountTreeJ := .split 3 t_bn_p39_659 t_bn_p39_660

private theorem ok_bn_p39_661 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_661 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_659 ok_bn_p39_660

private def t_bn_p39_662 : SlimCountTreeJ := .split 2 t_bn_p39_658 t_bn_p39_661

private theorem ok_bn_p39_662 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_662 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_658 ok_bn_p39_661

private def t_bn_p39_663 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5716497], [0, 0, 0, 5787622], [0, 0, 0, 5858747], [0, 0, 0, 5929872], [0, 0, 0, 6000997]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4380105], [0, 0, 0, 4434077], [0, 0, 0, 4488049], [0, 0, 0, 4542021], [0, 0, 0, 4595993]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4595993], [0, 0, 0, 4649965], [0, 0, 0, 4703937], [0, 0, 0, 4757909], [0, 0, 0, 4811881]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4814699], [0, 0, 0, 4868671], [0, 0, 0, 4922643], [0, 0, 0, 4976616], [0, 0, 0, 5030588]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5035959], [0, 0, 0, 5089931], [0, 0, 0, 5143903], [0, 0, 0, 5197875], [0, 0, 0, 5251847]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_663 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_663 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_664 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5257477], [0, 0, 0, 5311449], [0, 0, 0, 5365421], [0, 0, 0, 5419393], [0, 0, 0, 5473365]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5479253], [0, 0, 0, 5533225], [0, 0, 0, 5587197], [0, 0, 0, 5641169], [0, 0, 0, 5695141]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_664 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_664 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_665 : SlimCountTreeJ := .split 3 t_bn_p39_663 t_bn_p39_664

private theorem ok_bn_p39_665 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_665 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_663 ok_bn_p39_664

private def t_bn_p39_666 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5852429], [0, 0, 0, 5923554], [0, 0, 0, 5994679], [0, 0, 0, 6065804], [0, 0, 0, 6136929]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4491346], [0, 0, 0, 4545318], [0, 0, 0, 4599290], [0, 0, 0, 4653262], [0, 0, 0, 4707235]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6136929], [0, 0, 0, 6208054], [0, 0, 0, 6279179], [0, 0, 0, 6350304], [0, 0, 0, 6421428]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4707235], [0, 0, 0, 4761207], [0, 0, 0, 4815179], [0, 0, 0, 4869151], [0, 0, 0, 4923123]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6424905], [0, 0, 0, 6496030], [0, 0, 0, 6567155], [0, 0, 0, 6638280], [0, 0, 0, 6709405]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4925941], [0, 0, 0, 4979913], [0, 0, 0, 5033885], [0, 0, 0, 5087857], [0, 0, 0, 5141829]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6716487], [0, 0, 0, 6787612], [0, 0, 0, 6858737], [0, 0, 0, 6929862], [0, 0, 0, 7000987]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5147201], [0, 0, 0, 5201173], [0, 0, 0, 5255145], [0, 0, 0, 5309117], [0, 0, 0, 5363089]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_666 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_666 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_667 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 7008412], [0, 0, 0, 7079537], [0, 0, 0, 7150661], [0, 0, 0, 7221786], [0, 0, 0, 7292911]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5368719], [0, 0, 0, 5422691], [0, 0, 0, 5476663], [0, 0, 0, 5530635], [0, 0, 0, 5584607]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 7300678], [0, 0, 0, 7371803], [0, 0, 0, 7442928], [0, 0, 0, 7514053], [0, 0, 0, 7585178]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5590495], [0, 0, 0, 5644467], [0, 0, 0, 5698439], [0, 0, 0, 5752411], [0, 0, 0, 5806383]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5812530], [0, 0, 0, 5866502], [0, 0, 0, 5920474], [0, 0, 0, 5974446], [0, 0, 0, 6028418]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 51311235797373596⟩), (false, ⟨false, 48329583818737536⟩), (false, ⟨false, 48236407194405159⟩), (false, ⟨false, 48189818882238970⟩), (true, ⟨false, 40989866058798127⟩), (true, ⟨false, 35026562101526007⟩), (true, ⟨false, 34653855604196499⟩), (true, ⟨false, 34607267292030310⟩), (true, ⟨false, 34595620213988763⟩)], [], (.normalized 17 (.active ⟨[0, 0, 0, 3732875], [0, 0, 0, 3765590], [0, 0, 0, 3798304], [0, 0, 0, 3831018], [0, 0, 0, 3863733]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))))

private theorem ok_bn_p39_667 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_667 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_668 : SlimCountTreeJ := .split 3 t_bn_p39_666 t_bn_p39_667

private theorem ok_bn_p39_668 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_668 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨18, 32⟩, uShiftU := ⟨19, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨19, 32⟩, uShiftU := ⟨20, 32⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_666 ok_bn_p39_667

private def t_bn_p39_669 : SlimCountTreeJ := .split 2 t_bn_p39_665 t_bn_p39_668

private theorem ok_bn_p39_669 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_669 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_665 ok_bn_p39_668

private def t_bn_p39_670 : SlimCountTreeJ := .split 3 t_bn_p39_662 t_bn_p39_669

private theorem ok_bn_p39_670 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_32 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_670 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_662 ok_bn_p39_669

private def t_bn_p39_671 : SlimCountTreeJ := .split 0 t_bn_p39_655 t_bn_p39_670

private theorem ok_bn_p39_671 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_671 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_31_eq pc_bn_p39_32_eq ok_bn_p39_655 ok_bn_p39_670

private def t_bn_p39_672 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 67420541961578342⟩), (false, ⟨false, 62302314579717715⟩), (false, ⟨false, 61022757734252558⟩), (false, ⟨false, 60382979311519980⟩), (false, ⟨false, 60063090100153691⟩), (false, ⟨false, 59903145494470546⟩), (false, ⟨false, 59823173191628974⟩), (true, ⟨false, 20472909527442506⟩), (true, ⟨false, 10236454763721253⟩), (true, ⟨false, 8956897918256096⟩), (true, ⟨false, 8317119495523517⟩), (true, ⟨false, 8157174889840372⟩), (true, ⟨false, 8117188738419586⟩), (true, ⟨false, 8107192200564389⟩)], [(false, ⟨false, 59018451894285652⟩), (false, ⟨false, 58616091245613991⟩), (false, ⟨false, 58414910921278161⟩), (false, ⟨false, 58314320759110246⟩), (false, ⟨false, 58264025678026288⟩), (false, ⟨false, 58238878137484309⟩), (false, ⟨false, 58226304367213320⟩), (false, ⟨false, 58220017482077825⟩), (false, ⟨false, 58216874039510078⟩), (false, ⟨false, 58128833089468091⟩), (false, ⟨false, 58084812614447098⟩), (false, ⟨false, 58062802376936601⟩), (false, ⟨false, 58051797258181353⟩), (false, ⟨false, 58046294698803729⟩), (false, ⟨false, 58043543419114917⟩)], (.coupledZero 16)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 67780460286876192⟩), (false, ⟨false, 62752212486340028⟩), (false, ⟨false, 60238088586071946⟩), (false, ⟨false, 60080955842305190⟩), (false, ⟨false, 60071135045819767⟩), (true, ⟨false, 20112991202144655⟩), (true, ⟨false, 10056495601072327⟩), (true, ⟨false, 8799433650938286⟩), (true, ⟨false, 8170902675871265⟩), (true, ⟨false, 8013769932104510⟩), (true, ⟨false, 7935203560221132⟩), (true, ⟨false, 7895920374279443⟩), (true, ⟨false, 7876278781308599⟩), (true, ⟨false, 7866457984823177⟩)], [(false, ⟨false, 59295905923251752⟩), (false, ⟨false, 58908291361967745⟩), (false, ⟨false, 58714484081325741⟩), (false, ⟨false, 58617580441004739⟩), (false, ⟨false, 58569128620844238⟩), (false, ⟨false, 58544902710763988⟩), (false, ⟨false, 58532789755723863⟩), (false, ⟨false, 58526733278203800⟩), (false, ⟨false, 58523705039443769⟩), (false, ⟨false, 58354076352651390⟩), (false, ⟨false, 58269262009255200⟩), (false, ⟨false, 58226854837557105⟩), (false, ⟨false, 58205651251708058⟩), (false, ⟨false, 58195049458783534⟩), (false, ⟨false, 58189748562321272⟩), (false, ⟨false, 58187098114090141⟩)], (.coupledZero 16)⟩, [], [4], 3, true⟩)) .leafJointInward))

private theorem ok_bn_p39_672 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨101507, 500000⟩, lamU := ⟨116008, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_672 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_673 : SlimCountTreeJ := .split 1 t_bn_p39_671 t_bn_p39_672

private theorem ok_bn_p39_673 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_673 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨87006, 500000⟩, lamU := ⟨101507, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨101507, 500000⟩, lamU := ⟨116008, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_671 ok_bn_p39_672

private def t_bn_p39_674 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4767981], [0, 0, 0, 5099931], [0, 0, 0, 5431882], [0, 0, 0, 5763832], [0, 0, 0, 6095782]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45110122867428810⟩), (false, ⟨false, 36076204904466481⟩), (false, ⟨false, 33817725413725899⟩), (false, ⟨false, 33747147929640255⟩), (false, ⟨false, 33711859187597433⟩), (false, ⟨false, 33694214816576022⟩), (true, ⟨false, 35650505257271365⟩), (true, ⟨false, 26616587294309036⟩), (true, ⟨false, 24358107803568454⟩), (true, ⟨false, 23228868058198163⟩), (true, ⟨false, 22946558121855590⟩), (true, ⟨false, 22805403153684303⟩), (true, ⟨false, 22770114411641481⟩), (true, ⟨false, 22752470040620070⟩)], [(false, ⟨false, 33486342070480026⟩), (false, ⟨false, 33382405697432028⟩), (false, ⟨false, 33330437510908029⟩), (false, ⟨false, 33304453417646029⟩), (false, ⟨false, 33291461371015029⟩), (false, ⟨false, 33284965347699529⟩), (false, ⟨false, 33281717336041779⟩), (false, ⟨false, 33280093330212904⟩), (false, ⟨false, 33255726899007010⟩), (false, ⟨false, 33243543683404063⟩), (false, ⟨false, 33237452075602589⟩), (false, ⟨false, 33234406271701852⟩), (false, ⟨false, 33232883369751484⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45110122867428810⟩), (false, ⟨false, 36076204904466481⟩), (false, ⟨false, 33817725413725899⟩), (false, ⟨false, 33747147929640255⟩), (false, ⟨false, 33711859187597433⟩), (false, ⟨false, 33694214816576022⟩), (true, ⟨false, 35650505257271365⟩), (true, ⟨false, 26616587294309036⟩), (true, ⟨false, 24358107803568454⟩), (true, ⟨false, 23228868058198163⟩), (true, ⟨false, 22946558121855590⟩), (true, ⟨false, 22805403153684303⟩), (true, ⟨false, 22770114411641481⟩), (true, ⟨false, 22752470040620070⟩)], [(false, ⟨false, 33486342070480026⟩), (false, ⟨false, 33382405697432028⟩), (false, ⟨false, 33330437510908029⟩), (false, ⟨false, 33304453417646029⟩), (false, ⟨false, 33291461371015029⟩), (false, ⟨false, 33284965347699529⟩), (false, ⟨false, 33281717336041779⟩), (false, ⟨false, 33280093330212904⟩), (false, ⟨false, 33255726899007010⟩), (false, ⟨false, 33243543683404063⟩), (false, ⟨false, 33237452075602589⟩), (false, ⟨false, 33234406271701852⟩), (false, ⟨false, 33232883369751484⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.normalized 18 (.active ⟨[0, 0, 0, 2949812], [0, 0, 0, 3158037], [0, 0, 0, 3366262], [0, 0, 0, 3574488], [0, 0, 0, 3782713]⟩) (.active ⟨[0, 0, 0, 220609], [0, 0, 0, 12383], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50754442603066500⟩), (false, ⟨false, 47842389773718827⟩), (false, ⟨false, 47114376566381908⟩), (false, ⟨false, 47023374915464793⟩), (false, ⟨false, 47000624502735514⟩), (false, ⟨false, 46989249296370874⟩), (true, ⟨false, 40433072864491031⟩), (true, ⟨false, 34608967205795685⟩), (true, ⟨false, 33880953998458766⟩), (true, ⟨false, 33516947394790307⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4929611], [0, 0, 0, 5263148], [0, 0, 0, 5596685], [0, 0, 0, 5930222], [0, 0, 0, 6263759]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45540998931637822⟩), (false, ⟨false, 36499509449961470⟩), (false, ⟨false, 35369323264751926⟩), (false, ⟨false, 35228049991600733⟩), (false, ⟨false, 35157413355025136⟩), (false, ⟨false, 35139754195881237⟩), (false, ⟨false, 35130924616309287⟩), (true, ⟨false, 35219629193062353⟩), (true, ⟨false, 26178139711386001⟩), (true, ⟨false, 23917767340966913⟩), (true, ⟨false, 23352674248362141⟩), (true, ⟨false, 23282037611786544⟩), (true, ⟨false, 23246719293498746⟩), (true, ⟨false, 23237889713926796⟩)], [(false, ⟨false, 35070980048746598⟩), (false, ⟨false, 35041007764965253⟩), (false, ⟨false, 35026021623074581⟩), (false, ⟨false, 35018528552129245⟩), (false, ⟨false, 35014782016656577⟩), (false, ⟨false, 35012908748920243⟩), (false, ⟨false, 34983397464620887⟩), (false, ⟨false, 34976019643546048⟩), (false, ⟨false, 34972330733008628⟩)], .emptyVarId⟩, [], [], 0, false⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 64520581537799163⟩), (false, ⟨false, 56094025311265350⟩), (false, ⟨false, 51880747197998443⟩), (false, ⟨false, 51354087433840079⟩), (false, ⟨false, 51090757551760897⟩), (true, ⟨false, 16853112453067626⟩), (true, ⟨false, 8426556226533813⟩), (true, ⟨false, 4213278113266906⟩), (true, ⟨false, 2106639056633453⟩), (true, ⟨false, 2040806586113657⟩), (true, ⟨false, 2007890350853759⟩), (true, ⟨false, 1999661292038784⟩)], [(false, ⟨false, 49379113318246217⟩), (false, ⟨false, 48523291201488877⟩), (false, ⟨false, 48095380143110207⟩), (false, ⟨false, 47881424613920872⟩), (false, ⟨false, 47774446849326204⟩), (false, ⟨false, 47720957967028870⟩), (false, ⟨false, 47694213525880203⟩), (false, ⟨false, 47680841305305870⟩), (false, ⟨false, 47674155195018703⟩), (false, ⟨false, 47670812139875120⟩), (false, ⟨false, 47669140612303328⟩), (false, ⟨false, 47668304848517432⟩), (true, ⟨false, 999830646019392⟩), (true, ⟨false, 499915323009696⟩), (true, ⟨false, 249957661504848⟩), (true, ⟨false, 124978830752424⟩), (true, ⟨false, 62489415376212⟩), (true, ⟨false, 31244707688106⟩), (true, ⟨false, 15622353844053⟩), (true, ⟨false, 7811176922026⟩), (true, ⟨false, 3905588461013⟩), (true, ⟨false, 1952794230506⟩), (true, ⟨false, 976397115253⟩), (true, ⟨false, 488198557626⟩), (false, ⟨false, 47667886966624484⟩), (false, ⟨false, 47667678025678010⟩), (false, ⟨false, 47667573555204773⟩), (false, ⟨false, 47667521319968155⟩), (false, ⟨false, 47667495202349846⟩), (false, ⟨false, 47667482143540691⟩), (false, ⟨false, 47667475614136114⟩), (false, ⟨false, 47667472349433825⟩), (false, ⟨false, 47667470717082681⟩), (false, ⟨false, 47667469900907109⟩), (false, ⟨false, 47667469492819323⟩), (false, ⟨false, 47667469288775430⟩), (true, ⟨false, 244099278813⟩), (true, ⟨false, 122049639406⟩), (true, ⟨false, 61024819703⟩), (true, ⟨false, 30512409851⟩), (true, ⟨false, 15256204925⟩), (true, ⟨false, 7628102462⟩), (true, ⟨false, 3814051231⟩), (true, ⟨false, 1907025615⟩), (true, ⟨false, 953512807⟩), (true, ⟨false, 476756403⟩), (true, ⟨false, 238378201⟩), (true, ⟨false, 119189100⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p39_674 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_674 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_675 : SlimCountTreeJ := .split 3 t_bn_p39_673 t_bn_p39_674

private theorem ok_bn_p39_675 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_675 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_673 ok_bn_p39_674

private def t_bn_p39_676 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_676 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_676 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_677 : SlimCountTreeJ := .split 2 t_bn_p39_675 t_bn_p39_676

private theorem ok_bn_p39_677 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_677 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_675 ok_bn_p39_676

private def t_bn_p39_678 : SlimCountTreeJ := .split 1 t_bn_p39_648 t_bn_p39_677

private theorem ok_bn_p39_678 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_678 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_648 ok_bn_p39_677

private def t_bn_p39_679 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 22)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p39_679 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_679 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_680 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44938369312114671⟩), (false, ⟨false, 35990328126809412⟩), (false, ⟨false, 33753317830483097⟩), (false, ⟨false, 33473691543442307⟩), (false, ⟨false, 33333878399921912⟩), (false, ⟨false, 33263971828161715⟩), (true, ⟨false, 35478751701957226⟩), (true, ⟨false, 26530710516651967⟩), (true, ⟨false, 24293700220325652⟩), (true, ⟨false, 23175195072162494⟩), (true, ⟨false, 22615942498080915⟩), (true, ⟨false, 22476129354560520⟩), (true, ⟨false, 22406222782800323⟩)], [(false, ⟨false, 33069544175453666⟩), (false, ⟨false, 32972330349099641⟩), (false, ⟨false, 32923723435922629⟩), (false, ⟨false, 32899419979334123⟩), (false, ⟨false, 32887268251039870⟩), (false, ⟨false, 32881192386892743⟩), (false, ⟨false, 32878154454819180⟩), (false, ⟨false, 32876635488782398⟩), (false, ⟨false, 32785473792731175⟩), (false, ⟨false, 32739892944705563⟩), (false, ⟨false, 32717102520692757⟩), (false, ⟨false, 32705707308686354⟩), (false, ⟨false, 32700009702683153⟩), (false, ⟨false, 32697160899681552⟩), (false, ⟨false, 32695736498180752⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45540998931637822⟩), (false, ⟨false, 36499509449961470⟩), (false, ⟨false, 35369323264751926⟩), (false, ⟨false, 35228049991600733⟩), (false, ⟨false, 35157413355025136⟩), (false, ⟨false, 35139754195881237⟩), (false, ⟨false, 35130924616309287⟩), (true, ⟨false, 35219629193062353⟩), (true, ⟨false, 26178139711386001⟩), (true, ⟨false, 23917767340966913⟩), (true, ⟨false, 23352674248362141⟩), (true, ⟨false, 23282037611786544⟩), (true, ⟨false, 23246719293498746⟩), (true, ⟨false, 23237889713926796⟩)], [(false, ⟨false, 35070980048746598⟩), (false, ⟨false, 35041007764965253⟩), (false, ⟨false, 35026021623074581⟩), (false, ⟨false, 35018528552129245⟩), (false, ⟨false, 35014782016656577⟩), (false, ⟨false, 35012908748920243⟩), (false, ⟨false, 34983397464620887⟩), (false, ⟨false, 34976019643546048⟩), (false, ⟨false, 34972330733008628⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p39_680 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_680 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_681 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 56841045795015270⟩), (false, ⟨false, 49014037873721472⟩), (false, ⟨false, 45100533913074573⟩), (false, ⟨false, 44122157922912848⟩), (false, ⟨false, 43877563925372416⟩), (false, ⟨false, 43816415425987308⟩), (false, ⟨false, 43801128301141031⟩), (false, ⟨false, 43793484738717892⟩), (true, ⟨false, 15654015842587596⟩), (true, ⟨false, 7827007921293798⟩), (true, ⟨false, 3913503960646899⟩), (true, ⟨false, 1956751980323449⟩), (true, ⟨false, 1712157982783017⟩), (true, ⟨false, 1589860984012801⟩), (true, ⟨false, 1559286734320247⟩), (true, ⟨false, 1551643171897108⟩)], [(false, ⟨false, 42490257345572783⟩), (false, ⟨false, 41838643649000228⟩), (false, ⟨false, 41512836800713951⟩), (false, ⟨false, 41349933376570812⟩), (false, ⟨false, 41268481664499243⟩), (false, ⟨false, 41227755808463458⟩), (false, ⟨false, 41207392880445566⟩), (false, ⟨false, 41197211416436620⟩), (false, ⟨false, 41192120684432147⟩), (false, ⟨false, 41189575318429910⟩), (false, ⟨false, 41188302635428792⟩), (false, ⟨false, 41187666293928233⟩), (true, ⟨false, 775821585948554⟩), (true, ⟨false, 387910792974277⟩), (true, ⟨false, 193955396487138⟩), (true, ⟨false, 96977698243569⟩), (true, ⟨false, 48488849121784⟩), (true, ⟨false, 24244424560892⟩), (true, ⟨false, 12122212280446⟩), (true, ⟨false, 6061106140223⟩), (true, ⟨false, 3030553070111⟩), (true, ⟨false, 1515276535055⟩), (true, ⟨false, 757638267527⟩), (true, ⟨false, 378819133763⟩), (false, ⟨false, 41187348123177953⟩), (false, ⟨false, 41187189037802813⟩), (false, ⟨false, 41187109495115243⟩), (false, ⟨false, 41187069723771458⟩), (false, ⟨false, 41187049838099566⟩), (false, ⟨false, 41187039895263620⟩), (false, ⟨false, 41187034923845647⟩), (false, ⟨false, 41187032438136660⟩), (false, ⟨false, 41187031195282167⟩), (false, ⟨false, 41187030573854920⟩), (false, ⟨false, 41187030263141297⟩), (false, ⟨false, 41187030107784485⟩), (true, ⟨false, 189409566881⟩), (true, ⟨false, 94704783440⟩), (true, ⟨false, 47352391720⟩), (true, ⟨false, 23676195860⟩), (true, ⟨false, 11838097930⟩), (true, ⟨false, 5919048965⟩), (true, ⟨false, 2959524482⟩), (true, ⟨false, 1479762241⟩), (true, ⟨false, 739881120⟩), (true, ⟨false, 369940560⟩), (true, ⟨false, 184970280⟩), (true, ⟨false, 92485140⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p39_681 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_681 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_682 : SlimCountTreeJ := .split 3 t_bn_p39_680 t_bn_p39_681

private theorem ok_bn_p39_682 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_682 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_680 ok_bn_p39_681

private def t_bn_p39_683 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_683 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_683 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_684 : SlimCountTreeJ := .split 2 t_bn_p39_682 t_bn_p39_683

private theorem ok_bn_p39_684 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_684 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_682 ok_bn_p39_683

private def t_bn_p39_685 : SlimCountTreeJ := .split 1 t_bn_p39_679 t_bn_p39_684

private theorem ok_bn_p39_685 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_685 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_679 ok_bn_p39_684

private def t_bn_p39_686 : SlimCountTreeJ := .split 3 t_bn_p39_678 t_bn_p39_685

private theorem ok_bn_p39_686 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_686 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_678 ok_bn_p39_685

private def t_bn_p39_687 : SlimCountTreeJ := .split 1 t_bn_p39_603 t_bn_p39_686

private theorem ok_bn_p39_687 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_687 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_603 ok_bn_p39_686

private def t_bn_p39_688 : SlimCountTreeJ := .split 3 t_bn_p39_594 t_bn_p39_687

private theorem ok_bn_p39_688 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_688 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_594 ok_bn_p39_687

private def t_bn_p39_689 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_689 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 62500⟩, lamU := ⟨29002, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_689 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_690 : SlimCountTreeJ := .split 1 t_bn_p39_688 t_bn_p39_689

private theorem ok_bn_p39_690 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      spec_bn_p39.rootBoxShift t_bn_p39_690 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 62500⟩, lamU := ⟨29002, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_688 ok_bn_p39_689

private def t_bn_p39_691 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))))))

private theorem ok_bn_p39_691 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_691 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_692 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_692 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_692 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_693 : SlimCountTreeJ := .split 3 t_bn_p39_691 t_bn_p39_692

private theorem ok_bn_p39_693 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_693 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_691 ok_bn_p39_692

private def t_bn_p39_694 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_bn_p39_694 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_694 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_695 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 25299022029274792⟩), (false, ⟨false, 21857811816633117⟩), (false, ⟨false, 20137206710312279⟩), (false, ⟨false, 20029668891167226⟩), (false, ⟨false, 19975899981594700⟩), (false, ⟨false, 19949015526808437⟩), (false, ⟨false, 19935573299415305⟩), (false, ⟨false, 19928852185718739⟩), (true, ⟨false, 45625824521830398⟩), (true, ⟨false, 37223661505818720⟩), (true, ⟨false, 36698526317317990⟩), (true, ⟨false, 36665705368036694⟩), (true, ⟨false, 36649294893396046⟩)], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_695 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_695 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_696 : SlimCountTreeJ := .split 1 t_bn_p39_694 t_bn_p39_695

private theorem ok_bn_p39_696 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_696 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_694 ok_bn_p39_695

private def t_bn_p39_697 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_697 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_697 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_698 : SlimCountTreeJ :=
  (.split 0 (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_698 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_698 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_699 : SlimCountTreeJ := .split 1 t_bn_p39_697 t_bn_p39_698

private theorem ok_bn_p39_699 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_699 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨58004, 500000⟩, lamU := ⟨72505, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨72505, 500000⟩, lamU := ⟨87006, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_697 ok_bn_p39_698

private def t_bn_p39_700 : SlimCountTreeJ := .split 3 t_bn_p39_696 t_bn_p39_699

private theorem ok_bn_p39_700 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_700 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_696 ok_bn_p39_699

private def t_bn_p39_701 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p39_701 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_701 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_702 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p39_702 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_702 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_703 : SlimCountTreeJ := .split 3 t_bn_p39_701 t_bn_p39_702

private theorem ok_bn_p39_703 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_703 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_701 ok_bn_p39_702

private def t_bn_p39_704 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_704 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_704 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_705 : SlimCountTreeJ := .split 2 t_bn_p39_703 t_bn_p39_704

private theorem ok_bn_p39_705 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_705 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_703 ok_bn_p39_704

private def t_bn_p39_706 : SlimCountTreeJ := .split 1 t_bn_p39_700 t_bn_p39_705

private theorem ok_bn_p39_706 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_706 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_700 ok_bn_p39_705

private def t_bn_p39_707 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 1 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_707 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_707 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_708 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.split 0 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_bn_p39_708 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_708 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_709 : SlimCountTreeJ := .split 1 t_bn_p39_707 t_bn_p39_708

private theorem ok_bn_p39_709 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_709 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨29002, 250000⟩, lamU := ⟨43503, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨43503, 250000⟩, lamU := ⟨58004, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_707 ok_bn_p39_708

private def t_bn_p39_710 : SlimCountTreeJ := .split 3 t_bn_p39_706 t_bn_p39_709

private theorem ok_bn_p39_710 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_710 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_706 ok_bn_p39_709

private def t_bn_p39_711 : SlimCountTreeJ := .split 1 t_bn_p39_693 t_bn_p39_710

private theorem ok_bn_p39_711 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_711 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨14501, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 125000⟩, lamU := ⟨29002, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_693 ok_bn_p39_710

private def t_bn_p39_712 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_712 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_712 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_713 : SlimCountTreeJ := .split 3 t_bn_p39_711 t_bn_p39_712

private theorem ok_bn_p39_713 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_713 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_711 ok_bn_p39_712

private def t_bn_p39_714 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_714 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 62500⟩, lamU := ⟨29002, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ } t_bn_p39_714 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_715 : SlimCountTreeJ := .split 1 t_bn_p39_713 t_bn_p39_714

private theorem ok_bn_p39_715 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      spec_bn_p39.rootBoxShift t_bn_p39_715 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨14501, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨14501, 62500⟩, lamU := ⟨29002, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨13553, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_713 ok_bn_p39_714

private def t_bn_p39_716 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_716 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 7
      spec_bn_p39.rootBoxShift t_bn_p39_716 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_717 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_717 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 8
      spec_bn_p39.rootBoxShift t_bn_p39_717 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_718 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_718 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 9
      spec_bn_p39.rootBoxShift t_bn_p39_718 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_719 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_719 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 10
      spec_bn_p39.rootBoxShift t_bn_p39_719 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_720 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_720 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 11
      spec_bn_p39.rootBoxShift t_bn_p39_720 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_721 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_721 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 12
      spec_bn_p39.rootBoxShift t_bn_p39_721 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_722 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_722 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 13
      spec_bn_p39.rootBoxShift t_bn_p39_722 = true := by
  prawitz_kernel_rfl

private def roots_bn_p39 : List SlimCountTreeJ :=
  [t_bn_p39_1, t_bn_p39_2, t_bn_p39_3, t_bn_p39_4, t_bn_p39_27, t_bn_p39_690, t_bn_p39_715, t_bn_p39_716, t_bn_p39_717, t_bn_p39_718, t_bn_p39_719, t_bn_p39_720, t_bn_p39_721, t_bn_p39_722]

private theorem roots_bn_p39_ok :
    checkJointCountForestFast spec_bn_p39 roots_bn_p39 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p39_eq rc0_bn_p39_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p39_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p39_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p39_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p39_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p39_27
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p39_690
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p39_715
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p39_716
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p39_717
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p39_718
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p39_719
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p39_720
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p39_721
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p39_722
    (by decide)))))))))))))))

theorem bn_p39_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p39 P H) :
    Real.sqrt (spec_bn_p39.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p39.n H - gaussianCDF (H / Real.sqrt (spec_bn_p39.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p39_ok

end BerryEsseen.Data.Finite12To14.N13

end
