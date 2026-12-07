module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p51 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨51, 100⟩, pU := ⟨52, 100⟩,
    lamMax := ⟨213019, 1000000⟩, d0 := ⟨35663, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨1068819, 1000000⟩,
    rNeg := ⟨9, 5⟩, rPos := ⟨17, 10⟩,
    outer0 := ⟨101089, 250000⟩, outer1 := ⟨383559, 1000000⟩,
    hMinus := ⟨72267, 50000⟩, hPlus := ⟨72267, 50000⟩,
    dCap := ⟨886683, 1000000⟩,
    bCharge := ⟨195171, 1000000⟩, gCharge := ⟨4847589, 500000⟩, hCharge := ⟨1623123, 500000⟩,
    gapA := ⟨86349, 100000⟩, gapB := ⟨161, 200⟩,
    quads := [
    { a := ⟨false, 709307, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 70281, 1000000⟩, ⟨false, 12173, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p51 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_b0_p51_eq :
    sqN_b0_p51 = sqrtCheckedF (DInterval.ofNat spec_b0_p51.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p51 : ProbSlabCache :=
  { n := 12, pL := ⟨51, 100⟩, pU := ⟨52, 100⟩,
    massTbl := [(⟨false, 172462464674787⟩, ⟨false, 220878121537716⟩), (⟨false, 2242012040772228⟩, ⟨false, 2758722660838416⟩), (⟨false, 13358655076267908⟩, ⟨false, 15792279721738212⟩), (⟨false, 48239587775412000⟩, ⟨false, 54789541891744880⟩), (⟨false, 117583995202566750⟩, ⟨false, 128308161879137295⟩), (⟨false, 203812258351115304⟩, ⟨false, 213672367537501752⟩), (⟨false, 257596048749326364⟩, ⟨false, 259459303438395060⟩), (⟨false, 231470982076234824⟩, ⟨false, 239196330981518328⟩), (⟨false, 150574235789387520⟩, ⟨false, 161955849102069825⟩), (⟨false, 69653387984206400⟩, ⟨false, 77978742160255860⟩), (⟨false, 21748915023640002⟩, ⟨false, 25343091202083138⟩), (⟨false, 4115750152896624⟩, ⟨false, 4991820994349712⟩), (⟨false, 356978329587972⟩, ⟨false, 450650506434348⟩)],
    cumHiTbl := [⟨false, 220878121537716⟩, ⟨false, 2979600782376132⟩, ⟨false, 18771880504114344⟩, ⟨false, 73561422395859224⟩, ⟨false, 201869584274996519⟩, ⟨false, 415541951812498271⟩, ⟨false, 675001255250893331⟩, ⟨false, 906472237327128947⟩, ⟨false, 1057046473116516962⟩, ⟨false, 1126699861100723802⟩, ⟨false, 1148448776124363870⟩, ⟨false, 1152564526277260506⟩, ⟨false, 1152921504606848480⟩],
    cdfMidTbl := [⟨⟨false, 195299262402057⟩, ⟨false, 195299262402058⟩⟩, ⟨⟨false, 2683854812184957⟩, ⟨false, 2683854812184994⟩⟩, ⟨⟨false, 17217532327154229⟩, ⟨false, 17217532327154332⟩⟩, ⟨⟨false, 68659758582887289⟩, ⟨false, 68659758582887832⟩⟩, ⟨⟨false, 191564252755734324⟩, ⟨false, 191564252755735362⟩⟩, ⟨⟨false, 400375187185478916⟩, ⟨false, 400375187185480746⟩⟩, ⟨⟨false, 659056774339852992⟩, ⟨false, 659056774339855746⟩⟩, ⟨⟨false, 894498925829400720⟩, ⟨false, 894498925829405058⟩⟩, ⟨⟨false, 1050752415542180850⟩, ⟨false, 1050752415542185683⟩⟩, ⟨⟨false, 1124494039553252350⟩, ⟨false, 1124494039553257403⟩⟩, ⟨⟨false, 1147984928026882312⟩, ⟨false, 1147984928026887431⟩⟩, ⟨⟨false, 1152520188594424744⟩, ⟨false, 1152520188594429887⟩⟩, ⟨⟨false, 1152921504606844736⟩, ⟨false, 1152921504606849880⟩⟩] }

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
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 4, true⟩))) .leafJointInward))

private theorem ok_b0_p51_6 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 5
      spec_b0_p51.rootBoxShift t_b0_p51_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_7 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p51_7 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨213019, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ } t_b0_p51_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_8 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))))

private theorem ok_b0_p51_8 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨213019, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ } t_b0_p51_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_9 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p51_9 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨213019, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ } t_b0_p51_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_10 : SlimCountTreeJ := .split 3 t_b0_p51_8 t_b0_p51_9

private theorem ok_b0_p51_10 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨213019, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ } t_b0_p51_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨213019, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨213019, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_8 ok_b0_p51_9

private def t_b0_p51_11 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p51_11 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨213019, 4000000⟩, lamU := ⟨426038, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ } t_b0_p51_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_12 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19154086], [0, 0, 0, 17343791], [0, 0, 0, 15533496], [0, 0, 0, 13723201], [0, 0, 0, 11912906]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18957836], [0, 0, 0, 17172555], [0, 0, 0, 15387274], [0, 0, 0, 13601993], [0, 0, 0, 11816712]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p51_12 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨213019, 4000000⟩, lamU := ⟨426038, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ } t_b0_p51_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_13 : SlimCountTreeJ := .split 2 t_b0_p51_11 t_b0_p51_12

private theorem ok_b0_p51_13 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨213019, 4000000⟩, lamU := ⟨426038, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ } t_b0_p51_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨213019, 4000000⟩, lamU := ⟨426038, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨213019, 4000000⟩, lamU := ⟨426038, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_11 ok_b0_p51_12

private def t_b0_p51_14 : SlimCountTreeJ := .split 1 t_b0_p51_10 t_b0_p51_13

private theorem ok_b0_p51_14 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨213019, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ } t_b0_p51_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨213019, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨213019, 4000000⟩, lamU := ⟨426038, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_10 ok_b0_p51_13

private def t_b0_p51_15 : SlimCountTreeJ := .split 3 t_b0_p51_7 t_b0_p51_14

private theorem ok_b0_p51_15 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨213019, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ } t_b0_p51_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨213019, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨213019, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_7 ok_b0_p51_14

private def t_b0_p51_16 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p51_16 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨213019, 2000000⟩, lamU := ⟨426038, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ } t_b0_p51_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_17 : SlimCountTreeJ := .split 1 t_b0_p51_15 t_b0_p51_16

private theorem ok_b0_p51_17 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨213019, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ } t_b0_p51_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨213019, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨213019, 2000000⟩, lamU := ⟨426038, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_15 ok_b0_p51_16

private def t_b0_p51_18 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))))))

private theorem ok_b0_p51_18 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨213019, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ } t_b0_p51_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_19 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p51_19 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨213019, 2000000⟩, lamU := ⟨426038, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ } t_b0_p51_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_20 : SlimCountTreeJ := .split 1 t_b0_p51_18 t_b0_p51_19

private theorem ok_b0_p51_20 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨213019, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ } t_b0_p51_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨213019, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨213019, 2000000⟩, lamU := ⟨426038, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_18 ok_b0_p51_19

private def t_b0_p51_21 : SlimCountTreeJ := .split 3 t_b0_p51_17 t_b0_p51_20

private theorem ok_b0_p51_21 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      spec_b0_p51.rootBoxShift t_b0_p51_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨213019, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨213019, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨35663, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_17 ok_b0_p51_20

private def t_b0_p51_22 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 2, true⟩)))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p51_22 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      spec_b0_p51.rootBoxShift t_b0_p51_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_23 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_23 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 8
      spec_b0_p51.rootBoxShift t_b0_p51_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_24 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_24 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 9
      spec_b0_p51.rootBoxShift t_b0_p51_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_25 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_25 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 10
      spec_b0_p51.rootBoxShift t_b0_p51_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_26 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_26 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 11
      spec_b0_p51.rootBoxShift t_b0_p51_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_27 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_27 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 12
      spec_b0_p51.rootBoxShift t_b0_p51_27 = true := by
  prawitz_kernel_rfl

private def roots_b0_p51 : List SlimCountTreeJ :=
  [t_b0_p51_1, t_b0_p51_2, t_b0_p51_3, t_b0_p51_4, t_b0_p51_5, t_b0_p51_6, t_b0_p51_21, t_b0_p51_22, t_b0_p51_23, t_b0_p51_24, t_b0_p51_25, t_b0_p51_26, t_b0_p51_27]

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
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p51_21
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p51_22
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p51_23
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p51_24
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p51_25
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p51_26
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p51_27
    (by decide))))))))))))))

theorem b0_p51_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p51 P H) :
    Real.sqrt (spec_b0_p51.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p51.n H - gaussianCDF (H / Real.sqrt (spec_b0_p51.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p51_ok

end BerryEsseen.Data.Finite12To14.N12

end
