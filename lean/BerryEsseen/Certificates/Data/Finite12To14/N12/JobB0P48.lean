module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p48 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨48, 100⟩, pU := ⟨49, 100⟩,
    lamMax := ⟨7421, 62500⟩, d0 := ⟨21277, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨522349, 500000⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨9, 5⟩,
    outer0 := ⟨5902, 15625⟩, outer1 := ⟨398183, 1000000⟩,
    hMinus := ⟨284059, 250000⟩, hPlus := ⟨5569, 5000⟩,
    dCap := ⟨134817, 250000⟩,
    bCharge := ⟨89633, 1000000⟩, gCharge := ⟨2113283, 200000⟩, hCharge := ⟨3786851, 1000000⟩,
    gapA := ⟨216883, 250000⟩, gapB := ⟨46321, 50000⟩,
    quads := [
    { a := ⟨false, 75927, 200000⟩, fPlus := ⟨false, 220339, 1000000⟩, fMinus := ⟨false, 119187, 500000⟩, qBudget := ⟨503847, 1000000⟩ },
    { a := ⟨false, 404577, 1000000⟩, fPlus := ⟨false, 220339, 1000000⟩, fMinus := ⟨false, 119187, 500000⟩, qBudget := ⟨557967, 1000000⟩ },
    { a := ⟨false, 189853, 500000⟩, fPlus := ⟨false, 220341, 1000000⟩, fMinus := ⟨false, 11921, 50000⟩, qBudget := ⟨504087, 1000000⟩ },
    { a := ⟨false, 202331, 500000⟩, fPlus := ⟨false, 220341, 1000000⟩, fMinus := ⟨false, 11921, 50000⟩, qBudget := ⟨558217, 1000000⟩ },
    { a := ⟨false, 273581, 1000000⟩, fPlus := ⟨false, 220397, 1000000⟩, fMinus := ⟨false, 240139, 1000000⟩, qBudget := ⟨513153, 1000000⟩ },
    { a := ⟨false, 36787, 125000⟩, fPlus := ⟨false, 220397, 1000000⟩, fMinus := ⟨false, 240139, 1000000⟩, qBudget := ⟨283841, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 1303, 1000000⟩, ⟨false, 28799, 500000⟩)),
    useAlloc := false }

private def sqN_b0_p48 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_b0_p48_eq :
    sqN_b0_p48 = sqrtCheckedF (DInterval.ofNat spec_b0_p48.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p48 : ProbSlabCache :=
  { n := 12, pL := ⟨48, 100⟩, pU := ⟨49, 100⟩,
    massTbl := [(⟨false, 356978329587972⟩, ⟨false, 450650506434348⟩), (⟨false, 4115750152896624⟩, ⟨false, 4991820994349712⟩), (⟨false, 21748915023640002⟩, ⟨false, 25343091202083138⟩), (⟨false, 69653387984206400⟩, ⟨false, 77978742160255860⟩), (⟨false, 150574235789387520⟩, ⟨false, 161955849102069825⟩), (⟨false, 231470982076234824⟩, ⟨false, 239196330981518328⟩), (⟨false, 257596048749326364⟩, ⟨false, 259459303438395060⟩), (⟨false, 203812258351115304⟩, ⟨false, 213672367537501752⟩), (⟨false, 117583995202566750⟩, ⟨false, 128308161879137295⟩), (⟨false, 48239587775412000⟩, ⟨false, 54789541891744880⟩), (⟨false, 13358655076267908⟩, ⟨false, 15792279721738212⟩), (⟨false, 2242012040772228⟩, ⟨false, 2758722660838416⟩), (⟨false, 172462464674787⟩, ⟨false, 220878121537716⟩)],
    cumHiTbl := [⟨false, 450650506434348⟩, ⟨false, 5442471500784060⟩, ⟨false, 30785562702867198⟩, ⟨false, 108764304863123058⟩, ⟨false, 270720153965192883⟩, ⟨false, 509916484946711211⟩, ⟨false, 767512533696038499⟩, ⟨false, 971324792047154595⟩, ⟨false, 1088908787249721840⟩, ⟨false, 1137148375025134060⟩, ⟨false, 1150507030101402034⟩, ⟨false, 1152749042142174286⟩, ⟨false, 1152921504606849075⟩],
    cdfMidTbl := [⟨⟨false, 401316012419992⟩, ⟨false, 401316012419993⟩⟩, ⟨⟨false, 4936576579962424⟩, ⟨false, 4936576579962449⟩⟩, ⟨⟨false, 28427465053592386⟩, ⟨false, 28427465053592477⟩⟩, ⟨⟨false, 102169089064663886⟩, ⟨false, 102169089064664197⟩⟩, ⟨⟨false, 258422578777444016⟩, ⟨false, 258422578777444822⟩⟩, ⟨⟨false, 493864730266991744⟩, ⟨false, 493864730266994134⟩⟩, ⟨⟨false, 752546317421365820⟩, ⟨false, 752546317421369134⟩⟩, ⟨⟨false, 961357251851110412⟩, ⟨false, 961357251851114518⟩⟩, ⟨⟨false, 1084261746023957447⟩, ⟨false, 1084261746023962048⟩⟩, ⟨⟨false, 1135703972279690507⟩, ⟨false, 1135703972279695548⟩⟩, ⟨⟨false, 1150237649794659779⟩, ⟨false, 1150237649794664886⟩⟩, ⟨⟨false, 1152726205344442679⟩, ⟨false, 1152726205344447822⟩⟩, ⟨⟨false, 1152921504606844736⟩, ⟨false, 1152921504606849880⟩⟩] }

private theorem rc0_b0_p48_eq :
    rc0_b0_p48 = buildProbSlabCache spec_b0_p48.n
      spec_b0_p48.rootBoxShift.pL spec_b0_p48.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p48_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_1 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 0
      spec_b0_p48.rootBoxShift t_b0_p48_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_2 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 1
      spec_b0_p48.rootBoxShift t_b0_p48_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_3 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 2
      spec_b0_p48.rootBoxShift t_b0_p48_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_4 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 3
      spec_b0_p48.rootBoxShift t_b0_p48_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_5 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 4
      spec_b0_p48.rootBoxShift t_b0_p48_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_6 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) .leafJointInward))))

private theorem ok_b0_p48_6 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 5
      spec_b0_p48.rootBoxShift t_b0_p48_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_7 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.ownSingle 10)⟩, [], [], 0, true⟩)))

private theorem ok_b0_p48_7 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ } t_b0_p48_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_8 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))

private theorem ok_b0_p48_8 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ } t_b0_p48_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_9 : SlimCountTreeJ := .split 3 t_b0_p48_7 t_b0_p48_8

private theorem ok_b0_p48_9 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ } t_b0_p48_9 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_7 ok_b0_p48_8

private def t_b0_p48_10 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)

private theorem ok_b0_p48_10 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ } t_b0_p48_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_11 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20862092], [0, 0, 0, 18947308], [0, 0, 0, 17032525], [0, 0, 0, 15117742], [0, 0, 0, 13202959]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_b0_p48_11 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨7421, 125000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ } t_b0_p48_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_12 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [10], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [10], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p48_12 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨7421, 125000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ } t_b0_p48_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_13 : SlimCountTreeJ := .split 3 t_b0_p48_11 t_b0_p48_12

private theorem ok_b0_p48_13 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨7421, 125000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ } t_b0_p48_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨7421, 125000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨7421, 125000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_11 ok_b0_p48_12

private def t_b0_p48_14 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p48_14 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨7421, 125000⟩, lamU := ⟨14842, 125000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ } t_b0_p48_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_15 : SlimCountTreeJ := .split 1 t_b0_p48_13 t_b0_p48_14

private theorem ok_b0_p48_15 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ } t_b0_p48_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨7421, 125000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨7421, 125000⟩, lamU := ⟨14842, 125000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_13 ok_b0_p48_14

private def t_b0_p48_16 : SlimCountTreeJ := .split 3 t_b0_p48_10 t_b0_p48_15

private theorem ok_b0_p48_16 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ } t_b0_p48_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_10 ok_b0_p48_15

private def t_b0_p48_17 : SlimCountTreeJ := .split 2 t_b0_p48_9 t_b0_p48_16

private theorem ok_b0_p48_17 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ } t_b0_p48_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_9 ok_b0_p48_16

private def t_b0_p48_18 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p48_18 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ } t_b0_p48_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_19 : SlimCountTreeJ := .split 3 t_b0_p48_17 t_b0_p48_18

private theorem ok_b0_p48_19 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      spec_b0_p48.rootBoxShift t_b0_p48_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨7421, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨21277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_17 ok_b0_p48_18

private def t_b0_p48_20 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_20 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 7
      spec_b0_p48.rootBoxShift t_b0_p48_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_21 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_21 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 8
      spec_b0_p48.rootBoxShift t_b0_p48_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_22 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_22 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 9
      spec_b0_p48.rootBoxShift t_b0_p48_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_23 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_23 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 10
      spec_b0_p48.rootBoxShift t_b0_p48_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_24 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_24 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 11
      spec_b0_p48.rootBoxShift t_b0_p48_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_25 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_25 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 12
      spec_b0_p48.rootBoxShift t_b0_p48_25 = true := by
  prawitz_kernel_rfl

private def roots_b0_p48 : List SlimCountTreeJ :=
  [t_b0_p48_1, t_b0_p48_2, t_b0_p48_3, t_b0_p48_4, t_b0_p48_5, t_b0_p48_6, t_b0_p48_19, t_b0_p48_20, t_b0_p48_21, t_b0_p48_22, t_b0_p48_23, t_b0_p48_24, t_b0_p48_25]

private theorem roots_b0_p48_ok :
    checkJointCountForestFast spec_b0_p48 roots_b0_p48 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p48_eq rc0_b0_p48_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p48_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p48_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p48_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p48_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p48_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p48_6
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p48_19
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p48_20
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p48_21
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p48_22
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p48_23
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p48_24
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p48_25
    (by decide))))))))))))))

theorem b0_p48_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p48 P H) :
    Real.sqrt (spec_b0_p48.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p48.n H - gaussianCDF (H / Real.sqrt (spec_b0_p48.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p48_ok

end BerryEsseen.Data.Finite12To14.N12

end
