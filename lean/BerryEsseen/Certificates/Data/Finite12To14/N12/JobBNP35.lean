module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p35 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨35, 100⟩, pU := ⟨36, 100⟩,
    lamMax := ⟨146433, 250000⟩, d0 := ⟨204387, 1000000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨12, 5⟩,
    outer0 := ⟨467059, 1000000⟩, outer1 := ⟨146397, 250000⟩,
    hMinus := ⟨453149, 250000⟩, hPlus := ⟨453149, 250000⟩,
    dCap := ⟨1415433, 1000000⟩,
    bCharge := ⟨73877, 1000000⟩, gCharge := ⟨1640953, 250000⟩, hCharge := ⟨286299, 125000⟩,
    gapA := ⟨387699, 1000000⟩, gapB := ⟨425247, 500000⟩,
    quads := [
    { a := ⟨false, 523147, 500000⟩, fPlus := ⟨false, 580851, 1000000⟩, fMinus := ⟨false, 520271, 500000⟩, qBudget := ⟨396517, 1000000⟩ },
    { a := ⟨false, 1097391, 1000000⟩, fPlus := ⟨false, 580851, 1000000⟩, fMinus := ⟨false, 520271, 500000⟩, qBudget := ⟨228147, 500000⟩ },
    { a := ⟨false, 1046719, 1000000⟩, fPlus := ⟨false, 580793, 1000000⟩, fMinus := ⟨false, 1040959, 1000000⟩, qBudget := ⟨396781, 1000000⟩ },
    { a := ⟨false, 548923, 500000⟩, fPlus := ⟨false, 580793, 1000000⟩, fMinus := ⟨false, 1040959, 1000000⟩, qBudget := ⟨45657, 100000⟩ },
    { a := ⟨false, 984319, 1000000⟩, fPlus := ⟨false, 289741, 500000⟩, fMinus := ⟨false, 262613, 250000⟩, qBudget := ⟨402787, 1000000⟩ },
    { a := ⟨false, 258213, 250000⟩, fPlus := ⟨false, 289741, 500000⟩, fMinus := ⟨false, 262613, 250000⟩, qBudget := ⟨462849, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 26181, 200000⟩, ⟨false, 307221, 1000000⟩)),
    useAlloc := false }

private def sqN_bn_p35 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_bn_p35_eq :
    sqN_bn_p35 = sqrtCheckedF (DInterval.ofNat spec_bn_p35.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p35 : ProbSlabCache :=
  { n := 12, pL := ⟨35, 100⟩, pU := ⟨36, 100⟩,
    massTbl := [(⟨false, 5444517870735015⟩, ⟨false, 6557827967253221⟩), (⟨false, 36750495627461340⟩, ⟨false, 42373657634559276⟩), (⟨false, 113696845847458500⟩, ⟨false, 125491216840810194⟩), (⟨false, 213181585963984660⟩, ⟨false, 225240645611710740⟩), (⟨false, 269807944735668240⟩, ⟨false, 272887705260341820⟩), (⟨false, 235103253762755664⟩, ⟨false, 242827150262102208⟩), (⟨false, 147693069671474712⟩, ⟨false, 159355317359505036⟩), (⟨false, 68166032156065008⟩, ⟨false, 76832028012618648⟩), (⟨false, 22940491590983340⟩, ⟨false, 27011259848186460⟩), (⟨false, 5490032175619860⟩, ⟨false, 6752814962046560⟩), (⟨false, 886851351446280⟩, ⟨false, 1139537524845390⟩), (⟨false, 86824607833896⟩, ⟨false, 116543610495564⟩), (⟨false, 3895975992546⟩, ⟨false, 5462981741979⟩)],
    cumHiTbl := [⟨false, 6557827967253221⟩, ⟨false, 48931485601812497⟩, ⟨false, 174422702442622691⟩, ⟨false, 399663348054333431⟩, ⟨false, 672551053314675251⟩, ⟨false, 907654307077431707⟩, ⟨false, 1055347376748907343⟩, ⟨false, 1123513408904973143⟩, ⟨false, 1146453900495956978⟩, ⟨false, 1151943932671577058⟩, ⟨false, 1152830784023023404⟩, ⟨false, 1152917608630857312⟩, ⟨false, 1152921504606849859⟩],
    cdfMidTbl := [⟨⟨false, 5977455002143030⟩, ⟨false, 5977455002143031⟩⟩, ⟨⟨false, 45456460132576054⟩, ⟨false, 45456460132576079⟩⟩, ⟨⟨false, 164964611321987632⟩, ⟨false, 164964611321987723⟩⟩, ⟨⟨false, 384217291798685852⟩, ⟨false, 384217291798686163⟩⟩, ⟨⟨false, 655733692621573457⟩, ⟨false, 655733692621574263⟩⟩, ⟨⟨false, 894836507609791121⟩, ⟨false, 894836507609792719⟩⟩, ⟨⟨false, 1048368935321863145⟩, ⟨false, 1048368935321865667⟩⟩, ⟨⟨false, 1120799515837192577⟩, ⟨false, 1120799515837195891⟩⟩, ⟨⟨false, 1145715074057097512⟩, ⟨false, 1145715074057101321⟩⟩, ⟨⟨false, 1151809835930011292⟩, ⟨false, 1151809835930015321⟩⟩, ⟨⟨false, 1152816180332283050⟩, ⟨false, 1152816180332287211⟩⟩, ⟨⟨false, 1152916885691777474⟩, ⟨false, 1152916885691781647⟩⟩, ⟨⟨false, 1152921504606844725⟩, ⟨false, 1152921504606848899⟩⟩] }

private theorem rc0_bn_p35_eq :
    rc0_bn_p35 = buildProbSlabCache spec_bn_p35.n
      spec_bn_p35.rootBoxShift.pL spec_bn_p35.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p35_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_1 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 0
      spec_bn_p35.rootBoxShift t_bn_p35_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_2 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 1
      spec_bn_p35.rootBoxShift t_bn_p35_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_3 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 2
      spec_bn_p35.rootBoxShift t_bn_p35_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_4 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 3
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_5 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 28)⟩, [], [4], 5, true⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward)))

private theorem ok_bn_p35_5 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 3
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_6 : SlimCountTreeJ := .split 3 t_bn_p35_4 t_bn_p35_5

private theorem ok_bn_p35_6 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 3
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_6 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_4 ok_bn_p35_5

private def t_bn_p35_7 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_7 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 3
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 500000⟩, lamU := ⟨292866, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_8 : SlimCountTreeJ := .split 1 t_bn_p35_6 t_bn_p35_7

private theorem ok_bn_p35_8 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 3
      spec_bn_p35.rootBoxShift t_bn_p35_8 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 500000⟩, lamU := ⟨292866, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_6 ok_bn_p35_7

private def t_bn_p35_9 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p35_9 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_10 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward)))

private theorem ok_bn_p35_10 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_10 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_11 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_bn_p35_11 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_11 = true := by
  prawitz_kernel_rfl

private def pc_bn_p35_12 : ProbSlabCache :=
  { n := 12, pL := ⟨70, 200⟩, pU := ⟨71, 200⟩,
    massTbl := [(⟨false, 5977455002143030⟩, ⟨false, 6557827967253221⟩), (⟨false, 39479005130433024⟩, ⟨false, 42373657634559276⟩), (⟨false, 119508151189411578⟩, ⟨false, 125491216840810194⟩), (⟨false, 219252680476698220⟩, ⟨false, 225240645611710740⟩), (⟨false, 271516400822887605⟩, ⟨false, 272887705260341820⟩), (⟨false, 235103253762755664⟩, ⟨false, 239102814988218456⟩), (⟨false, 147693069671474712⟩, ⟨false, 153532427712072948⟩), (⟨false, 68166032156065008⟩, ⟨false, 72430580515330224⟩), (⟨false, 22940491590983340⟩, ⟨false, 24915558219905430⟩), (⟨false, 5490032175619860⟩, ⟨false, 6094761872914000⟩), (⟨false, 886851351446280⟩, ⟨false, 1006344402271890⟩), (⟨false, 86824607833896⟩, ⟨false, 100705359494436⟩), (⟨false, 3895975992546⟩, ⟨false, 4618915067252⟩)],
    cumHiTbl := [⟨false, 6557827967253221⟩, ⟨false, 48931485601812497⟩, ⟨false, 174422702442622691⟩, ⟨false, 399663348054333431⟩, ⟨false, 672551053314675251⟩, ⟨false, 907654307077431707⟩, ⟨false, 1055347376748907343⟩, ⟨false, 1123513408904973143⟩, ⟨false, 1146453900495956978⟩, ⟨false, 1151943932671577058⟩, ⟨false, 1152830784023023404⟩, ⟨false, 1152917608630857312⟩, ⟨false, 1152921504606849859⟩],
    cdfMidTbl := [⟨⟨false, 6261480218467220⟩, ⟨false, 6261480218467222⟩⟩, ⟨⟨false, 47166594232546508⟩, ⟨false, 47166594232546534⟩⟩, ⟨⟨false, 169645034070069596⟩, ⟨false, 169645034070069754⟩⟩, ⟨⟨false, 391903206748200196⟩, ⟨false, 391903206748200794⟩⟩, ⟨⟨false, 664148014787338801⟩, ⟨false, 664148014787339894⟩⟩, ⟨⟨false, 901284805110233329⟩, ⟨false, 901284805110235214⟩⟩, ⟨⟨false, 1051898712477476341⟩, ⟨false, 1051898712477480074⟩⟩, ⟨⟨false, 1122179664288114877⟩, ⟨false, 1122179664288119402⟩⟩, ⟨⟨false, 1146092825980441102⟩, ⟨false, 1146092825980446122⟩⟩, ⟨⟨false, 1151878764716808122⟩, ⟨false, 1151878764716813582⟩⟩, ⟨⟨false, 1152823726911975398⟩, ⟨false, 1152823726911980924⟩⟩, ⟨⟨false, 1152917261253511778⟩, ⟨false, 1152917261253517328⟩⟩, ⟨⟨false, 1152921504606844027⟩, ⟨false, 1152921504606849578⟩⟩] }

private theorem pc_bn_p35_12_eq :
    pc_bn_p35_12 = buildProbSlabCache spec_bn_p35.n ⟨70, 200⟩ ⟨71, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p35_13 : ProbSlabCache :=
  { n := 12, pL := ⟨71, 200⟩, pU := ⟨72, 200⟩,
    massTbl := [(⟨false, 5444517870735015⟩, ⟨false, 5977455002143031⟩), (⟨false, 36750495627461340⟩, ⟨false, 39479005130433048⟩), (⟨false, 113696845847458500⟩, ⟨false, 119508151189411644⟩), (⟨false, 213181585963984660⟩, ⟨false, 219252680476698440⟩), (⟨false, 269807944735668240⟩, ⟨false, 271516400822888100⟩), (⟨false, 239102814988217664⟩, ⟨false, 242827150262102208⟩), (⟨false, 153532427712072024⟩, ⟨false, 159355317359505036⟩), (⟨false, 72430580515329432⟩, ⟨false, 76832028012618648⟩), (⟨false, 24915558219904935⟩, ⟨false, 27011259848186460⟩), (⟨false, 6094761872913780⟩, ⟨false, 6752814962046560⟩), (⟨false, 1006344402271758⟩, ⟨false, 1139537524845390⟩), (⟨false, 100705359494424⟩, ⟨false, 116543610495564⟩), (⟨false, 4618915067251⟩, ⟨false, 5462981741979⟩)],
    cumHiTbl := [⟨false, 5977455002143031⟩, ⟨false, 45456460132576079⟩, ⟨false, 164964611321987723⟩, ⟨false, 384217291798686163⟩, ⟨false, 655733692621574263⟩, ⟨false, 894836507609792719⟩, ⟨false, 1048368935321865667⟩, ⟨false, 1120799515837195891⟩, ⟨false, 1145715074057101321⟩, ⟨false, 1151809835930015321⟩, ⟨false, 1152816180332287211⟩, ⟨false, 1152916885691781647⟩, ⟨false, 1152921504606848899⟩],
    cdfMidTbl := [⟨⟨false, 5705284736916910⟩, ⟨false, 5705284736916911⟩⟩, ⟨⟨false, 43799715120377674⟩, ⟨false, 43799715120377699⟩⟩, ⟨⟨false, 160380530282213842⟩, ⟨false, 160380530282213933⟩⟩, ⟨⟨false, 376606944914413022⟩, ⟨false, 376606944914413553⟩⟩, ⟨⟨false, 647310637163090402⟩, ⟨false, 647310637163091428⟩⟩, ⟨⟨false, 888310655787593474⟩, ⟨false, 888310655787595292⟩⟩, ⟨⟨false, 1044757490186508842⟩, ⟨false, 1044757490186511584⟩⟩, ⟨⟨false, 1119371933718620138⟩, ⟨false, 1119371933718624464⟩⟩, ⟨⟨false, 1145320050024777458⟩, ⟨false, 1145320050024782279⟩⟩, ⟨⟨false, 1151736964217220938⟩, ⟨false, 1151736964217225979⟩⟩, ⟨⟨false, 1152808114485142430⟩, ⟨false, 1152808114485147537⟩⟩, ⟨⟨false, 1152916479881897126⟩, ⟨false, 1152916479881902257⟩⟩, ⟨⟨false, 1152921504606843923⟩, ⟨false, 1152921504606849055⟩⟩] }

private theorem pc_bn_p35_13_eq :
    pc_bn_p35_13 = buildProbSlabCache spec_bn_p35.n ⟨71, 200⟩ ⟨72, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p35_14 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 108503086323823247⟩), (false, ⟨false, 99054072762746134⟩), (false, ⟨false, 97872946067611495⟩), (false, ⟨false, 97725305230719665⟩), (false, ⟨false, 97688395021496707⟩), (true, ⟨false, 75592108488616897⟩), (true, ⟨false, 56694081366462672⟩), (true, ⟨false, 51969574585924116⟩), (true, ⟨false, 50788447890789477⟩), (true, ⟨false, 50493166217005817⟩), (true, ⟨false, 50345525380113987⟩), (true, ⟨false, 50271704961668072⟩), (true, ⟨false, 50234794752445114⟩)], [(false, ⟨false, 97672580222378960⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p35_14 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_14 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_15 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 108617734765577273⟩), (false, ⟨false, 99183052259719414⟩), (false, ⟨false, 98888218431411355⟩), (false, ⟨false, 98740801517257326⟩), (false, ⟨false, 98667093060180311⟩), (true, ⟨false, 75477460046862870⟩), (true, ⟨false, 56608095035147152⟩), (true, ⟨false, 51890753782218222⟩), (true, ⟨false, 51301086125602105⟩), (true, ⟨false, 51006252297294047⟩), (true, ⟨false, 50932543840217032⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 108734444955985550⟩), (false, ⟨false, 104024398089957137⟩), (false, ⟨false, 101669374656942931⟩), (false, ⟨false, 100491862940435828⟩), (false, ⟨false, 99903107082182276⟩), (false, ⟨false, 99755918117618888⟩), (false, ⟨false, 99682323635337194⟩), (false, ⟨false, 99645526394196347⟩), (true, ⟨false, 75360749856454593⟩), (true, ⟨false, 56520562392340944⟩), (true, ⟨false, 51810515526312532⟩), (true, ⟨false, 51663326561749144⟩), (true, ⟨false, 51626529320608297⟩)], [(false, ⟨false, 99629346747884172⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p35_15 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_16 : SlimCountTreeJ := .split 0 t_bn_p35_14 t_bn_p35_15

private theorem ok_bn_p35_16 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_16 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_12_eq pc_bn_p35_13_eq ok_bn_p35_14 ok_bn_p35_15

private def t_bn_p35_17 : SlimCountTreeJ := .split 1 t_bn_p35_11 t_bn_p35_16

private theorem ok_bn_p35_17 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_11 ok_bn_p35_16

private def t_bn_p35_18 : SlimCountTreeJ := .split 3 t_bn_p35_10 t_bn_p35_17

private theorem ok_bn_p35_18 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_10 ok_bn_p35_17

private def t_bn_p35_19 : SlimCountTreeJ := .split 1 t_bn_p35_9 t_bn_p35_18

private theorem ok_bn_p35_19 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_9 ok_bn_p35_18

private def t_bn_p35_20 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p35_20 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_21 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22832738], [0, 0, 0, 21520375], [0, 0, 0, 20208012], [0, 0, 0, 18895649], [0, 0, 0, 17583286]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 147613745427843922⟩), (false, ⟨false, 136114713442979489⟩), (false, ⟨false, 130365197450547272⟩), (false, ⟨false, 130320279356856395⟩), (true, ⟨false, 152943795896750466⟩), (true, ⟨false, 127453163247292055⟩), (true, ⟨false, 114707846922562849⟩), (true, ⟨false, 113911264652267273⟩), (true, ⟨false, 113512973517119485⟩), (true, ⟨false, 113313827949545591⟩), (true, ⟨false, 113214255165758644⟩)], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) .leafJointInward))))

private theorem ok_bn_p35_21 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_22 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 149538499636826693⟩), (false, ⟨false, 137884689887379038⟩), (false, ⟨false, 132057785012655211⟩), (false, ⟨false, 131693603457984971⟩), (false, ⟨false, 131511512680649851⟩), (true, ⟨false, 152893230121262379⟩), (true, ⟨false, 127411025101051982⟩), (true, ⟨false, 114669922590946784⟩), (true, ⟨false, 114271763137505996⟩)], [(false, ⟨false, 131481771779761863⟩)], (.coupledZero 11)⟩, [], [6], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 151468287940626728⟩), (false, ⟨false, 139659383649520735⟩), (false, ⟨false, 133754931503967739⟩), (false, ⟨false, 133016874985773614⟩), (false, ⟨false, 132647846726676552⟩), (false, ⟨false, 132601718194289419⟩), (true, ⟨false, 152841739768337396⟩), (true, ⟨false, 127368116473614496⟩), (true, ⟨false, 120999710649933771⟩), (true, ⟨false, 117815507738093408⟩), (true, ⟨false, 116223406282173227⟩), (true, ⟨false, 115427355554213136⟩), (true, ⟨false, 115327849213218124⟩)], [], (.coupledZero 11)⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))))

private theorem ok_bn_p35_22 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_22 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_23 : SlimCountTreeJ := .split 0 t_bn_p35_21 t_bn_p35_22

private theorem ok_bn_p35_23 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_23 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_12_eq pc_bn_p35_13_eq ok_bn_p35_21 ok_bn_p35_22

private def t_bn_p35_24 : SlimCountTreeJ := .split 1 t_bn_p35_20 t_bn_p35_23

private theorem ok_bn_p35_24 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_20 ok_bn_p35_23

private def t_bn_p35_25 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 144102329663957384⟩), (false, ⟨false, 141100197795958271⟩), (false, ⟨false, 139599131861958715⟩), (false, ⟨false, 139411498620208770⟩), (true, ⟨false, 168447099976799787⟩), (true, ⟨false, 140372583313999822⟩), (true, ⟨false, 139495254668287323⟩), (true, ⟨false, 139385588587573260⟩)], [(false, ⟨false, 139377462609803445⟩)], (.normalized 10 (.active ⟨[0, 0, 0, 23390304], [0, 0, 0, 22429589], [0, 0, 0, 21468874], [0, 0, 0, 20508158], [0, 0, 0, 19547443]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 146004198350616775⟩), (false, ⟨false, 142962444218312258⟩), (false, ⟨false, 141441567152160000⟩), (false, ⟨false, 140681128619083871⟩), (true, ⟨false, 168447099976799787⟩), (true, ⟨false, 154409841645399804⟩), (true, ⟨false, 147391212479699813⟩), (true, ⟨false, 143881897896849817⟩), (true, ⟨false, 142127240605424819⟩), (true, ⟨false, 141249911959712320⟩), (true, ⟨false, 140811247636856071⟩), (true, ⟨false, 140701581556142008⟩)], [(true, ⟨false, 140667230584082403⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 15887325], [0, 0, 0, 15237524], [0, 0, 0, 14587723], [0, 0, 0, 13937922], [0, 0, 0, 13288122]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩))))))

private theorem ok_bn_p35_25 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_25 = true := by
  prawitz_kernel_rfl

private def pc_bn_p35_26 : ProbSlabCache :=
  { n := 12, pL := ⟨140, 400⟩, pU := ⟨141, 400⟩,
    massTbl := [(⟨false, 6261480218467220⟩, ⟨false, 6557827967253221⟩), (⟨false, 40905114014079288⟩, ⟨false, 42373657634559276⟩), (⟨false, 122478439837523088⟩, ⟨false, 125491216840810194⟩), (⟨false, 222258172678130600⟩, ⟨false, 225240645611710740⟩), (⟨false, 272244808039138605⟩, ⟨false, 272887705260341820⟩), (⟨false, 235103253762755664⟩, ⟨false, 237136790322895320⟩), (⟨false, 147693069671474712⟩, ⟨false, 150613907367244860⟩), (⟨false, 68166032156065008⟩, ⟨false, 70280951810639328⟩), (⟨false, 22940491590983340⟩, ⟨false, 23913161692326720⟩), (⟨false, 5490032175619860⟩, ⟨false, 5785938736367460⟩), (⟨false, 886851351446280⟩, ⟨false, 944962195167342⟩), (⟨false, 86824607833896⟩, ⟨false, 93534341536404⟩), (⟨false, 3895975992546⟩, ⟨false, 4243353332250⟩)],
    cumHiTbl := [⟨false, 6557827967253221⟩, ⟨false, 48931485601812497⟩, ⟨false, 174422702442622691⟩, ⟨false, 399663348054333431⟩, ⟨false, 672551053314675251⟩, ⟨false, 907654307077431707⟩, ⟨false, 1055347376748907343⟩, ⟨false, 1123513408904973143⟩, ⟨false, 1146453900495956978⟩, ⟨false, 1151943932671577058⟩, ⟨false, 1152830784023023404⟩, ⟨false, 1152917608630857312⟩, ⟨false, 1152921504606849859⟩],
    cdfMidTbl := [⟨⟨false, 6408083912639848⟩, ⟨false, 6408083912639850⟩⟩, ⟨⟨false, 48042108871062904⟩, ⟨false, 48042108871062930⟩⟩, ⟨⟨false, 172021657181742724⟩, ⟨false, 172021657181742816⟩⟩, ⟨⟨false, 395774085411036424⟩, ⟨false, 395774085411036736⟩⟩, ⟨⟨false, 668351104193254024⟩, ⟨false, 668351104193254831⟩⟩, ⟨⟨false, 904479481157579056⟩, ⟨false, 904479481157580655⟩⟩, ⟨⟨false, 1053633147660092344⟩, ⟨false, 1053633147660094867⟩⟩, ⟨⟨false, 1122852272824760152⟩, ⟨false, 1122852272824763467⟩⟩, ⟨⟨false, 1146275411277640252⟩, ⟨false, 1146275411277644062⟩⟩, ⟨⟨false, 1151911807685483772⟩, ⟨false, 1151911807685487802⟩⟩, ⟨⟨false, 1152827314847682588⟩, ⟨false, 1152827314847686750⟩⟩, ⟨⟨false, 1152917438341316448⟩, ⟨false, 1152917438341320634⟩⟩, ⟨⟨false, 1152921504606844886⟩, ⟨false, 1152921504606849073⟩⟩] }

private theorem pc_bn_p35_26_eq :
    pc_bn_p35_26 = buildProbSlabCache spec_bn_p35.n ⟨140, 400⟩ ⟨141, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p35_27 : ProbSlabCache :=
  { n := 12, pL := ⟨141, 400⟩, pU := ⟨142, 400⟩,
    massTbl := [(⟨false, 5977455002143030⟩, ⟨false, 6261480218467222⟩), (⟨false, 39479005130433024⟩, ⟨false, 40905114014079312⟩), (⟨false, 119508151189411578⟩, ⟨false, 122478439837523220⟩), (⟨false, 219252680476698220⟩, ⟨false, 222258172678131040⟩), (⟨false, 271516400822887605⟩, ⟨false, 272244808039139100⟩), (⟨false, 237136790322894528⟩, ⟨false, 239102814988218456⟩), (⟨false, 150613907367243012⟩, ⟨false, 153532427712072948⟩), (⟨false, 70280951810638536⟩, ⟨false, 72430580515330224⟩), (⟨false, 23913161692326225⟩, ⟨false, 24915558219905430⟩), (⟨false, 5785938736367020⟩, ⟨false, 6094761872914000⟩), (⟨false, 944962195167276⟩, ⟨false, 1006344402271890⟩), (⟨false, 93534341536380⟩, ⟨false, 100705359494436⟩), (⟨false, 4243353332249⟩, ⟨false, 4618915067252⟩)],
    cumHiTbl := [⟨false, 6261480218467222⟩, ⟨false, 47166594232546534⟩, ⟨false, 169645034070069754⟩, ⟨false, 391903206748200794⟩, ⟨false, 664148014787339894⟩, ⟨false, 901284805110235214⟩, ⟨false, 1051898712477480074⟩, ⟨false, 1122179664288119402⟩, ⟨false, 1146092825980446122⟩, ⟨false, 1151878764716813582⟩, ⟨false, 1152823726911980924⟩, ⟨false, 1152917261253517328⟩, ⟨false, 1152921504606849578⟩],
    cdfMidTbl := [⟨⟨false, 6117956899106998⟩, ⟨false, 6117956899106999⟩⟩, ⟨⟨false, 46304768561326258⟩, ⟨false, 46304768561326283⟩⟩, ⟨⟨false, 167292722820986350⟩, ⟨false, 167292722820986507⟩⟩, ⟨⟨false, 388050885654537550⟩, ⟨false, 388050885654538147⟩⟩, ⟨⟨false, 659942104579612420⟩, ⟨false, 659942104579613512⟩⟩, ⟨⟨false, 898070429394455476⟩, ⟨false, 898070429394457360⟩⟩, ⟨⟨false, 1050143998529917912⟩, ⟨false, 1050143998529920720⟩⟩, ⟨⟨false, 1121495454841610128⟩, ⟨false, 1121495454841613728⟩⟩, ⟨⟨false, 1145906071543990003⟩, ⟨false, 1145906071543994098⟩⟩, ⟨⟨false, 1151844781646524663⟩, ⟨false, 1151844781646528978⟩⟩, ⟨⟨false, 1152820016632414729⟩, ⟨false, 1152820016632419176⟩⟩, ⟨⟨false, 1152917077121603005⟩, ⟨false, 1152917077121607476⟩⟩, ⟨⟨false, 1152921504606844830⟩, ⟨false, 1152921504606849302⟩⟩] }

private theorem pc_bn_p35_27_eq :
    pc_bn_p35_27 = buildProbSlabCache spec_bn_p35.n ⟨141, 400⟩ ⟨142, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p35_28 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 144636589154248130⟩), (false, ⟨false, 138610064606154457⟩), (false, ⟨false, 137856749037642748⟩), (false, ⟨false, 137668420145514820⟩), (true, ⟨false, 173969955225430638⟩), (true, ⟨false, 144974962687858865⟩), (true, ⟨false, 137726214553465921⟩), (true, ⟨false, 137669583708665976⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 19476000], [0, 0, 0, 18515285], [0, 0, 0, 17554570], [0, 0, 0, 16593854], [0, 0, 0, 15633139]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [10], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7527424], [0, 0, 0, 7199916], [0, 0, 0, 6872408], [0, 0, 0, 6544900], [0, 0, 0, 6217392]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13118867], [0, 0, 0, 12158152], [0, 0, 0, 11197437], [0, 0, 0, 10236721], [0, 0, 0, 9276006]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p35_28 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_26 spec_bn_p35 4
      { pL := ⟨140, 400⟩, pU := ⟨141, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_29 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 145456728540303958⟩), (false, ⟨false, 139396031517791293⟩), (false, ⟨false, 138638444389977209⟩), (false, ⟨false, 138259650826070167⟩), (false, ⟨false, 138070254044116646⟩), (true, ⟨false, 173969955225430638⟩), (true, ⟨false, 144974962687858865⟩), (true, ⟨false, 141350588620662393⟩), (true, ⟨false, 139538401587064157⟩), (true, ⟨false, 138632308070265039⟩), (true, ⟨false, 138179261311865480⟩), (true, ⟨false, 138065999622265590⟩)], [(false, ⟨false, 138036545486000406⟩), (true, ⟨false, 138032292102826560⟩)], (.normalized 10 (.active ⟨[0, 0, 0, 19404056], [0, 0, 0, 18449683], [0, 0, 0, 17495310], [0, 0, 0, 16540937], [0, 0, 0, 15586564]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 146409029520045312⟩), (false, ⟨false, 140308653290043424⟩), (false, ⟨false, 138783559232542952⟩), (false, ⟨false, 138688240853949172⟩), (true, ⟨false, 173969955225430638⟩), (true, ⟨false, 144974962687858865⟩), (true, ⟨false, 141350588620662393⟩), (true, ⟨false, 139538401587064157⟩), (true, ⟨false, 139085354828664598⟩), (true, ⟨false, 138858831449464818⟩), (true, ⟨false, 138745569759864928⟩), (true, ⟨false, 138688938915064983⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 19357300], [0, 0, 0, 18407604], [0, 0, 0, 17457909], [0, 0, 0, 16508213], [0, 0, 0, 15558517]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7536309], [0, 0, 0, 7210384], [0, 0, 0, 6884459], [0, 0, 0, 6558535], [0, 0, 0, 6232610]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5326742], [0, 0, 0, 5097745], [0, 0, 0, 4868748], [0, 0, 0, 4639751], [0, 0, 0, 4410754]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13123099], [0, 0, 0, 12171726], [0, 0, 0, 11220352], [0, 0, 0, 10268979], [0, 0, 0, 9317605]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_bn_p35_29 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_27 spec_bn_p35 4
      { pL := ⟨141, 400⟩, pU := ⟨142, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_29 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_30 : SlimCountTreeJ := .split 0 t_bn_p35_28 t_bn_p35_29

private theorem ok_bn_p35_30 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_30 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨140, 400⟩, pU := ⟨141, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨141, 400⟩, pU := ⟨142, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_26_eq pc_bn_p35_27_eq ok_bn_p35_28 ok_bn_p35_29

private def t_bn_p35_31 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17118556], [0, 0, 0, 16157840], [0, 0, 0, 15197125], [0, 0, 0, 14236410], [0, 0, 0, 13275694]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17275286], [0, 0, 0, 16314571], [0, 0, 0, 15353856], [0, 0, 0, 14393140], [0, 0, 0, 13432425]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13275694], [0, 0, 0, 12314979], [0, 0, 0, 11354264], [0, 0, 0, 10393549], [0, 0, 0, 9432833]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13432425], [0, 0, 0, 12471710], [0, 0, 0, 11510994], [0, 0, 0, 10550279], [0, 0, 0, 9589564]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17083804], [0, 0, 0, 16132430], [0, 0, 0, 15181057], [0, 0, 0, 14229683], [0, 0, 0, 13278310]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17238919], [0, 0, 0, 16287545], [0, 0, 0, 15336172], [0, 0, 0, 14384798], [0, 0, 0, 13433425]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13278310], [0, 0, 0, 12326936], [0, 0, 0, 11375563], [0, 0, 0, 10424189], [0, 0, 0, 9472816]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13433425], [0, 0, 0, 12482051], [0, 0, 0, 11530677], [0, 0, 0, 10579304], [0, 0, 0, 9627930]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p35_31 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨146433, 8000000⟩, lamU := ⟨292866, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_31 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_32 : SlimCountTreeJ := .split 1 t_bn_p35_30 t_bn_p35_31

private theorem ok_bn_p35_32 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨146433, 8000000⟩, lamU := ⟨292866, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_30 ok_bn_p35_31

private def t_bn_p35_33 : SlimCountTreeJ := .split 3 t_bn_p35_25 t_bn_p35_32

private theorem ok_bn_p35_33 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_33 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_25 ok_bn_p35_32

private def t_bn_p35_34 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 146829978864673923⟩), (false, ⟨false, 143771020971659882⟩), (false, ⟨false, 142241542025152862⟩), (false, ⟨false, 141476802551899352⟩), (false, ⟨false, 141094432815272597⟩), (false, ⟨false, 141046636598194252⟩), (true, ⟨false, 168447099976799787⟩), (true, ⟨false, 154409841645399804⟩), (true, ⟨false, 147391212479699813⟩), (true, ⟨false, 143881897896849817⟩), (true, ⟨false, 142127240605424819⟩), (true, ⟨false, 141249911959712320⟩), (true, ⟨false, 141030579798284195⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 23159705], [0, 0, 0, 22214727], [0, 0, 0, 21269750], [0, 0, 0, 20324772], [0, 0, 0, 19379794]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 147785084883571987⟩), (false, ⟨false, 144706228948497570⟩), (false, ⟨false, 143166800980960362⟩), (false, ⟨false, 142397086997191758⟩), (false, ⟨false, 142012230005307456⟩), (false, ⟨false, 141819801509365305⟩), (false, ⟨false, 141723587261394229⟩), (false, ⟨false, 141675480137408691⟩), (true, ⟨false, 168447099976799787⟩), (true, ⟨false, 154409841645399804⟩), (true, ⟨false, 147391212479699813⟩), (true, ⟨false, 143881897896849817⟩), (true, ⟨false, 142127240605424819⟩), (true, ⟨false, 141688576282568569⟩), (true, ⟨false, 141633743242211537⟩)], [(false, ⟨false, 141640891397140768⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 15771984], [0, 0, 0, 15129801], [0, 0, 0, 14487618], [0, 0, 0, 13845435], [0, 0, 0, 13203252]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))))))

private theorem ok_bn_p35_34 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_34 = true := by
  prawitz_kernel_rfl

private def pc_bn_p35_35 : ProbSlabCache :=
  { n := 12, pL := ⟨142, 400⟩, pU := ⟨143, 400⟩,
    massTbl := [(⟨false, 5705284736916910⟩, ⟨false, 5977455002143031⟩), (⟨false, 38094430383460764⟩, ⟨false, 39479005130433048⟩), (⟨false, 116580815161836168⟩, ⟨false, 119508151189411644⟩), (⟨false, 216226414632199180⟩, ⟨false, 219252680476698440⟩), (⟨false, 270703692248677380⟩, ⟨false, 271516400822888100⟩), (⟨false, 239102814988217664⟩, ⟨false, 241000018624503864⟩), (⟨false, 153532427712072024⟩, ⟨false, 156446834398916292⟩), (⟨false, 72430580515329432⟩, ⟨false, 74614443532112880⟩), (⟨false, 24915558219904935⟩, ⟨false, 25948116306157815⟩), (⟨false, 6094761872913780⟩, ⟨false, 6416914192443700⟩), (⟨false, 1006344402271758⟩, ⟨false, 1071150267921558⟩), (⟨false, 100705359494424⟩, ⟨false, 108365396754720⟩), (⟨false, 4618915067251⟩, ⟨false, 5024724946798⟩)],
    cumHiTbl := [⟨false, 5977455002143031⟩, ⟨false, 45456460132576079⟩, ⟨false, 164964611321987723⟩, ⟨false, 384217291798686163⟩, ⟨false, 655733692621574263⟩, ⟨false, 894836507609792719⟩, ⟨false, 1048368935321865667⟩, ⟨false, 1120799515837195891⟩, ⟨false, 1145715074057101321⟩, ⟨false, 1151809835930015321⟩, ⟨false, 1152816180332287211⟩, ⟨false, 1152916885691781647⟩, ⟨false, 1152921504606848899⟩],
    cdfMidTbl := [⟨⟨false, 5839916592521948⟩, ⟨false, 5839916592521950⟩⟩, ⟨⟨false, 44621498624415272⟩, ⟨false, 44621498624415298⟩⟩, ⟨⟨false, 162660585682653662⟩, ⟨false, 162660585682653754⟩⟩, ⟨⟨false, 380402590935714742⟩, ⟨false, 380402590935715054⟩⟩, ⟨⟨false, 651523097476540882⟩, ⟨false, 651523097476541689⟩⟩, ⟨⟨false, 891583196471912746⟩, ⟨false, 891583196471914345⟩⟩, ⟨⟨false, 1046573454561157786⟩, ⟨false, 1046573454561160309⟩⟩, ⟨⟨false, 1120091718453697714⟩, ⟨false, 1120091718453701821⟩⟩, ⟨⟨false, 1145519758756335874⟩, ⟨false, 1145519758756340476⟩⟩, ⟨⟨false, 1151773904591288934⟩, ⟨false, 1151773904591293756⟩⟩, ⟨⟨false, 1152812214239616072⟩, ⟨false, 1152812214239620960⟩⟩, ⟨⟨false, 1152916686702024972⟩, ⟨false, 1152916686702029884⟩⟩, ⟨⟨false, 1152921504606844800⟩, ⟨false, 1152921504606849713⟩⟩] }

private theorem pc_bn_p35_35_eq :
    pc_bn_p35_35 = buildProbSlabCache spec_bn_p35.n ⟨142, 400⟩ ⟨143, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p35_36 : ProbSlabCache :=
  { n := 12, pL := ⟨143, 400⟩, pU := ⟨144, 400⟩,
    massTbl := [(⟨false, 5444517870735015⟩, ⟨false, 5705284736916911⟩), (⟨false, 36750495627461340⟩, ⟨false, 38094430383460788⟩), (⟨false, 113696845847458500⟩, ⟨false, 116580815161836234⟩), (⟨false, 213181585963984660⟩, ⟨false, 216226414632199620⟩), (⟨false, 269807944735668240⟩, ⟨false, 270703692248677875⟩), (⟨false, 241000018624503072⟩, ⟨false, 242827150262102208⟩), (⟨false, 156446834398915368⟩, ⟨false, 159355317359505036⟩), (⟨false, 74614443532111296⟩, ⟨false, 76832028012618648⟩), (⟨false, 25948116306157320⟩, ⟨false, 27011259848186460⟩), (⟨false, 6416914192443480⟩, ⟨false, 6752814962046560⟩), (⟨false, 1071150267921492⟩, ⟨false, 1139537524845390⟩), (⟨false, 108365396754696⟩, ⟨false, 116543610495564⟩), (⟨false, 5024724946797⟩, ⟨false, 5462981741979⟩)],
    cumHiTbl := [⟨false, 5705284736916911⟩, ⟨false, 43799715120377699⟩, ⟨false, 160380530282213933⟩, ⟨false, 376606944914413553⟩, ⟨false, 647310637163091428⟩, ⟨false, 888310655787595292⟩, ⟨false, 1044757490186511584⟩, ⟨false, 1119371933718624464⟩, ⟨false, 1145320050024782279⟩, ⟨false, 1151736964217225979⟩, ⟨false, 1152808114485147537⟩, ⟨false, 1152916479881902257⟩, ⟨false, 1152921504606849055⟩],
    cdfMidTbl := [⟨⟨false, 5573503488302022⟩, ⟨false, 5573503488302023⟩⟩, ⟨⟨false, 42990942111522606⟩, ⟨false, 42990942111522631⟩⟩, ⟨⟨false, 158124327816695496⟩, ⟨false, 158124327816695587⟩⟩, ⟨⟨false, 372830511685341416⟩, ⟨false, 372830511685341727⟩⟩, ⟨⟨false, 643096629098943836⟩, ⟨false, 643096629098944642⟩⟩, ⟨⟨false, 885019048429013996⟩, ⟨false, 885019048429015594⟩⟩, ⟨⟨false, 1042920978394611968⟩, ⟨false, 1042920978394614490⟩⟩, ⟨⟨false, 1118640032530161848⟩, ⟨false, 1118640032530165162⟩⟩, ⟨⟨false, 1145115871390910708⟩, ⟨false, 1145115871390914517⟩⟩, ⟨⟨false, 1151698990951694628⟩, ⟨false, 1151698990951698657⟩⟩, ⟨⟨false, 1152803877100200438⟩, ⟨false, 1152803877100204533⟩⟩, ⟨⟨false, 1152916264952272434⟩, ⟨false, 1152916264952276553⟩⟩, ⟨⟨false, 1152921504606844342⟩, ⟨false, 1152921504606848462⟩⟩] }

private theorem pc_bn_p35_36_eq :
    pc_bn_p35_36 = buildProbSlabCache spec_bn_p35.n ⟨143, 400⟩ ⟨144, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p35_37 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 147362526206066651⟩), (false, ⟨false, 141222420947480540⟩), (false, ⟨false, 139687394632834012⟩), (false, ⟨false, 139303638054172380⟩), (true, ⟨false, 173969955225430638⟩), (true, ⟨false, 144974962687858865⟩), (true, ⟨false, 141350588620662393⟩), (true, ⟨false, 139538401587064157⟩), (true, ⟨false, 139311878207864377⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 19309865], [0, 0, 0, 18364887], [0, 0, 0, 17419910], [0, 0, 0, 16474932], [0, 0, 0, 15529954]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3870933], [0, 0, 0, 3705502], [0, 0, 0, 3540070], [0, 0, 0, 3374639], [0, 0, 0, 3209207]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 6679], [0, 0, 0, 172110], [0, 0, 0, 337542], [0, 0, 0, 502973]⟩))⟩, [], [10], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13121456], [0, 0, 0, 12179586], [0, 0, 0, 11237717], [0, 0, 0, 10295847], [0, 0, 0, 9353978]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩))))

private theorem ok_bn_p35_37 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_35 spec_bn_p35 4
      { pL := ⟨142, 400⟩, pU := ⟨143, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_38 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩)))))

private theorem ok_bn_p35_38 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_36 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_38 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_39 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12990788], [0, 0, 0, 12523076], [0, 0, 0, 12055364], [0, 0, 0, 11587652], [0, 0, 0, 11119940]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [10], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12987019], [0, 0, 0, 12521724], [0, 0, 0, 12056429], [0, 0, 0, 11591135], [0, 0, 0, 11125840]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11049935], [0, 0, 0, 10584640], [0, 0, 0, 10119346], [0, 0, 0, 9654051], [0, 0, 0, 9188756]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 150353959278483873⟩), (false, ⟨false, 144089210975213711⟩), (false, ⟨false, 142523023899396170⟩), (false, ⟨false, 141739930361487400⟩), (false, ⟨false, 141544156977010207⟩), (false, ⟨false, 141446270284771611⟩), (false, ⟨false, 141397326938652313⟩), (true, ⟨false, 173969955225430638⟩), (true, ⟨false, 144974962687858865⟩), (true, ⟨false, 143162775654260629⟩), (true, ⟨false, 142256682137461511⟩), (true, ⟨false, 141803635379061952⟩), (true, ⟨false, 141577111999862172⟩), (true, ⟨false, 141463850310262282⟩), (true, ⟨false, 141407219465462337⟩)], [(false, ⟨false, 141362806106880181⟩), (true, ⟨false, 141372696218522526⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 10557936], [0, 0, 0, 9921223], [0, 0, 0, 9284511], [0, 0, 0, 8647798], [0, 0, 0, 8011085]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_bn_p35_39 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_36 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_40 : SlimCountTreeJ := .split 3 t_bn_p35_38 t_bn_p35_39

private theorem ok_bn_p35_40 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_36 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_40 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_38 ok_bn_p35_39

private def t_bn_p35_41 : SlimCountTreeJ := .split 0 t_bn_p35_37 t_bn_p35_40

private theorem ok_bn_p35_41 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_41 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨142, 400⟩, pU := ⟨143, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_35_eq pc_bn_p35_36_eq ok_bn_p35_37 ok_bn_p35_40

private def t_bn_p35_42 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 148176896186119567⟩), (false, ⟨false, 142002858845031251⟩), (false, ⟨false, 141231104177395211⟩), (false, ⟨false, 141038165510486201⟩), (true, ⟨false, 171208527601115212⟩), (true, ⟨false, 142673773000929343⟩), (true, ⟨false, 141782061919673534⟩), (true, ⟨false, 141336206379045630⟩), (true, ⟨false, 141113278608731678⟩), (true, ⟨false, 141057546666153190⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 19322634], [0, 0, 0, 18380765], [0, 0, 0, 17438895], [0, 0, 0, 16497026], [0, 0, 0, 15555156]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11745087], [0, 0, 0, 11101777], [0, 0, 0, 10458467], [0, 0, 0, 9815158], [0, 0, 0, 9171848]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13275027], [0, 0, 0, 12333157], [0, 0, 0, 11391288], [0, 0, 0, 10449418], [0, 0, 0, 9507548]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13428503], [0, 0, 0, 12486633], [0, 0, 0, 11544764], [0, 0, 0, 10602894], [0, 0, 0, 9661025]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 150087880557569259⟩), (false, ⟨false, 143834218867670539⟩), (false, ⟨false, 142270803445195859⟩), (false, ⟨false, 142221946713243525⟩), (true, ⟨false, 171208527601115212⟩), (true, ⟨false, 142673773000929343⟩), (true, ⟨false, 142227917460301438⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 19221234], [0, 0, 0, 18289023], [0, 0, 0, 17356812], [0, 0, 0, 16424601], [0, 0, 0, 15492390]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 149822240303833189⟩), (false, ⟨false, 143579646957840139⟩), (false, ⟨false, 143189484873715573⟩), (false, ⟨false, 143091944352684431⟩), (true, ⟨false, 168447099976799787⟩), (true, ⟨false, 154409841645399804⟩), (true, ⟨false, 147391212479699813⟩), (true, ⟨false, 143881897896849817⟩), (true, ⟨false, 143443233573993567⟩), (true, ⟨false, 143223901412565442⟩), (true, ⟨false, 143114235331851380⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 19254852], [0, 0, 0, 18322641], [0, 0, 0, 17390430], [0, 0, 0, 16458219], [0, 0, 0, 15526008]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13265924], [0, 0, 0, 12333713], [0, 0, 0, 11401502], [0, 0, 0, 10469291], [0, 0, 0, 9537080]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13417741], [0, 0, 0, 12485530], [0, 0, 0, 11553319], [0, 0, 0, 10621107], [0, 0, 0, 9688896]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p35_42 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨146433, 8000000⟩, lamU := ⟨292866, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_43 : SlimCountTreeJ := .split 1 t_bn_p35_41 t_bn_p35_42

private theorem ok_bn_p35_43 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨146433, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨146433, 8000000⟩, lamU := ⟨292866, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_41 ok_bn_p35_42

private def t_bn_p35_44 : SlimCountTreeJ := .split 3 t_bn_p35_34 t_bn_p35_43

private theorem ok_bn_p35_44 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_34 ok_bn_p35_43

private def t_bn_p35_45 : SlimCountTreeJ := .split 0 t_bn_p35_33 t_bn_p35_44

private theorem ok_bn_p35_45 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_45 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_12_eq pc_bn_p35_13_eq ok_bn_p35_33 ok_bn_p35_44

private def t_bn_p35_46 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 143835864879493713⟩), (false, ⟨false, 140839284361170927⟩), (false, ⟨false, 140464711796380578⟩), (false, ⟨false, 140277425513985404⟩), (true, ⟨false, 165685672352484362⟩), (true, ⟨false, 151878532989777331⟩), (true, ⟨false, 144974963308423816⟩), (true, ⟨false, 141523178467747058⟩), (true, ⟨false, 140660232257577868⟩), (true, ⟨false, 140444495705035570⟩), (true, ⟨false, 140336627428764421⟩), (true, ⟨false, 140282693290628847⟩)], [(false, ⟨false, 140243178095647028⟩), (true, ⟨false, 140248444586212189⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 16000103], [0, 0, 0, 15343922], [0, 0, 0, 14687740], [0, 0, 0, 14031559], [0, 0, 0, 13375377]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 143569840470386724⟩), (false, ⟨false, 142074321298820195⟩), (false, ⟨false, 141326561713036931⟩), (false, ⟨false, 141139621816591115⟩), (true, ⟨false, 162924244728168936⟩), (true, ⟨false, 149347224334154858⟩), (true, ⟨false, 142558714137147819⟩), (true, ⟨false, 141710150362521939⟩), (true, ⟨false, 141285868475208999⟩), (true, ⟨false, 141179798003380764⟩), (true, ⟨false, 141126762767466646⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 16023967], [0, 0, 0, 15367786], [0, 0, 0, 14711604], [0, 0, 0, 14055423], [0, 0, 0, 13399241]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p35_46 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_26 spec_bn_p35 4
      { pL := ⟨140, 400⟩, pU := ⟨141, 400⟩, lamL := ⟨292866, 8000000⟩, lamU := ⟨439299, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_46 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_47 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) .leafJointInward))) (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 144657299131636475⟩), (false, ⟨false, 141643605399727381⟩), (false, ⟨false, 140890181966750107⟩), (false, ⟨false, 140701826108505788⟩), (false, ⟨false, 140654737143944708⟩), (true, ⟨false, 165685672352484362⟩), (true, ⟨false, 151878532989777331⟩), (true, ⟨false, 144974963308423816⟩), (true, ⟨false, 141523178467747058⟩), (true, ⟨false, 140660232257577868⟩)], [(false, ⟨false, 140620397608509174⟩), (true, ⟨false, 140625891380561857⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 15932794], [0, 0, 0, 15280944], [0, 0, 0, 14629095], [0, 0, 0, 13977245], [0, 0, 0, 13325395]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 145610237071574877⟩), (false, ⟨false, 142576690465917067⟩), (false, ⟨false, 141818303814502614⟩), (false, ⟨false, 141439110488795388⟩), (false, ⟨false, 141344312157368581⟩), (false, ⟨false, 141296912991655178⟩), (true, ⟨false, 165685672352484362⟩), (true, ⟨false, 151878532989777331⟩), (true, ⟨false, 144974963308423816⟩), (true, ⟨false, 141523178467747058⟩), (true, ⟨false, 141307441915204760⟩)], [(false, ⟨false, 141262416675006824⟩), (true, ⟨false, 141272943028018430⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 15887806], [0, 0, 0, 15239151], [0, 0, 0, 14590496], [0, 0, 0, 13941841], [0, 0, 0, 13293186]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.slim (.leaf ⟨⟨[(false, ⟨false, 144391702076175264⟩), (false, ⟨false, 142887621846215105⟩), (false, ⟨false, 142135581731235025⟩), (false, ⟨false, 141759561673744985⟩), (false, ⟨false, 141571551644999965⟩), (false, ⟨false, 141524549137813710⟩), (true, ⟨false, 162924244728168936⟩), (true, ⟨false, 149347224334154858⟩), (true, ⟨false, 142558714137147819⟩), (true, ⟨false, 141710150362521939⟩), (true, ⟨false, 141498009418865469⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 15956581], [0, 0, 0, 15304731], [0, 0, 0, 14652881], [0, 0, 0, 14001032], [0, 0, 0, 13349182]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) .leafJointInward))))

private theorem ok_bn_p35_47 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_27 spec_bn_p35 4
      { pL := ⟨141, 400⟩, pU := ⟨142, 400⟩, lamL := ⟨292866, 8000000⟩, lamU := ⟨439299, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_47 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_48 : SlimCountTreeJ := .split 0 t_bn_p35_46 t_bn_p35_47

private theorem ok_bn_p35_48 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 8000000⟩, lamU := ⟨439299, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_48 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨140, 400⟩, pU := ⟨141, 400⟩, lamL := ⟨292866, 8000000⟩, lamU := ⟨439299, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨141, 400⟩, pU := ⟨142, 400⟩, lamL := ⟨292866, 8000000⟩, lamU := ⟨439299, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_26_eq pc_bn_p35_27_eq ok_bn_p35_46 ok_bn_p35_47

private def t_bn_p35_49 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 5, true⟩)) .leafJointInward))

private theorem ok_bn_p35_49 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 8000000⟩, lamU := ⟨585732, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_50 : SlimCountTreeJ := .split 1 t_bn_p35_48 t_bn_p35_49

private theorem ok_bn_p35_50 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 8000000⟩, lamU := ⟨439299, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 8000000⟩, lamU := ⟨585732, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_48 ok_bn_p35_49

private def t_bn_p35_51 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17431920], [0, 0, 0, 16471205], [0, 0, 0, 15510489], [0, 0, 0, 14549774], [0, 0, 0, 13589059]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12013153], [0, 0, 0, 11356972], [0, 0, 0, 10700790], [0, 0, 0, 10044609], [0, 0, 0, 9388428]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9321370], [0, 0, 0, 8665189], [0, 0, 0, 8009007], [0, 0, 0, 7352826], [0, 0, 0, 6696644]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11880294], [0, 0, 0, 11230493], [0, 0, 0, 10580692], [0, 0, 0, 9930891], [0, 0, 0, 9281090]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11986110], [0, 0, 0, 11336309], [0, 0, 0, 10686508], [0, 0, 0, 10036707], [0, 0, 0, 9386906]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6580896], [0, 0, 0, 6122093], [0, 0, 0, 5663290], [0, 0, 0, 5204487], [0, 0, 0, 4745684]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_51 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_51 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_52 : SlimCountTreeJ := .split 3 t_bn_p35_50 t_bn_p35_51

private theorem ok_bn_p35_52 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_50 ok_bn_p35_51

private def t_bn_p35_53 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 146564363796069431⟩), (false, ⟨false, 143510939550317984⟩), (false, ⟨false, 141984227427442261⟩), (false, ⟨false, 141888807919762528⟩), (true, ⟨false, 165685672352484362⟩), (true, ⟨false, 151878532989777331⟩), (true, ⟨false, 144974963308423816⟩), (true, ⟨false, 143249070888085437⟩), (true, ⟨false, 142386124677916247⟩), (true, ⟨false, 141954651572831652⟩), (true, ⟨false, 141900717434696077⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 15841982], [0, 0, 0, 15196549], [0, 0, 0, 14551117], [0, 0, 0, 13905684], [0, 0, 0, 13260252]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))))))

private theorem ok_bn_p35_53 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_35 spec_bn_p35 4
      { pL := ⟨142, 400⟩, pU := ⟨143, 400⟩, lamL := ⟨292866, 8000000⟩, lamU := ⟨439299, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_53 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_54 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))))))

private theorem ok_bn_p35_54 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_36 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨292866, 8000000⟩, lamU := ⟨439299, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_54 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_55 : SlimCountTreeJ := .split 0 t_bn_p35_53 t_bn_p35_54

private theorem ok_bn_p35_55 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 8000000⟩, lamU := ⟨439299, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_55 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨142, 400⟩, pU := ⟨143, 400⟩, lamL := ⟨292866, 8000000⟩, lamU := ⟨439299, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨292866, 8000000⟩, lamU := ⟨439299, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_35_eq pc_bn_p35_36_eq ok_bn_p35_53 ok_bn_p35_54

private def t_bn_p35_56 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 149027928828788023⟩), (false, ⟨false, 124189940690656686⟩), (false, ⟨false, 111770946621591017⟩), (false, ⟨false, 110218572362957808⟩), (false, ⟨false, 109442385233641204⟩), (false, ⟨false, 109054291668982902⟩), (false, ⟨false, 109005779973400614⟩), (true, ⟨false, 163637849982088786⟩), (true, ⟨false, 138681563570564172⟩), (true, ⟨false, 132442491967683018⟩), (true, ⟨false, 129322956166242441⟩), (true, ⟨false, 128933014191062369⟩), (true, ⟨false, 128738043203472333⟩), (true, ⟨false, 128640557709677315⟩)], [(true, ⟨false, 128612544910312877⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 18655177], [0, 0, 0, 17381752], [0, 0, 0, 16108326], [0, 0, 0, 14834901], [0, 0, 0, 13561475]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p35_56 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 8000000⟩, lamU := ⟨585732, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_57 : SlimCountTreeJ := .split 1 t_bn_p35_55 t_bn_p35_56

private theorem ok_bn_p35_57 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_57 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 8000000⟩, lamU := ⟨439299, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 8000000⟩, lamU := ⟨585732, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_55 ok_bn_p35_56

private def t_bn_p35_58 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11849849], [0, 0, 0, 11206539], [0, 0, 0, 10563230], [0, 0, 0, 9919920], [0, 0, 0, 9276611]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8440708], [0, 0, 0, 7986489], [0, 0, 0, 7532269], [0, 0, 0, 7078050], [0, 0, 0, 6623830]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 147645227706638349⟩), (false, ⟨false, 144569285462750050⟩), (false, ⟨false, 143800299901777975⟩), (false, ⟨false, 143704176706656465⟩), (false, ⟨false, 143656115109095710⟩), (true, ⟨false, 165685672352484362⟩), (true, ⟨false, 151878532989777331⟩), (true, ⟨false, 144974963308423816⟩), (true, ⟨false, 144112017098254626⟩), (true, ⟨false, 143680543993170031⟩)], [(true, ⟨false, 143645465735359198⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 7551549], [0, 0, 0, 7097330], [0, 0, 0, 6643110], [0, 0, 0, 6188891], [0, 0, 0, 5734671]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 149557036356762609⟩), (false, ⟨false, 146441264765996721⟩), (false, ⟨false, 144883378970613777⟩), (false, ⟨false, 144104436072922305⟩), (false, ⟨false, 144007068210710871⟩), (true, ⟨false, 165685672352484362⟩), (true, ⟨false, 151878532989777331⟩), (true, ⟨false, 144974963308423816⟩), (true, ⟨false, 144112017098254626⟩), (true, ⟨false, 144004148821983477⟩)], [(false, ⟨false, 143971910235073490⟩), (true, ⟨false, 143968991559087484⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 13174780], [0, 0, 0, 12538067], [0, 0, 0, 11901354], [0, 0, 0, 11264642], [0, 0, 0, 10627929]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 149292266573529329⟩), (false, ⟨false, 146182011019914134⟩), (false, ⟨false, 145404447131510335⟩), (false, ⟨false, 145015665187308436⟩), (false, ⟨false, 144918469701257961⟩), (false, ⟨false, 144869871958232723⟩), (true, ⟨false, 162924244728168936⟩), (true, ⟨false, 149347224334154858⟩), (true, ⟨false, 145952969235651338⟩), (true, ⟨false, 145104405461025458⟩), (true, ⟨false, 144892264517368988⟩), (true, ⟨false, 144839229281454870⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 13197900], [0, 0, 0, 12561187], [0, 0, 0, 11924474], [0, 0, 0, 11287762], [0, 0, 0, 10651049]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 149557036356762609⟩), (false, ⟨false, 146441264765996721⟩), (false, ⟨false, 144883378970613777⟩), (true, ⟨false, 165685672352484362⟩), (true, ⟨false, 151878532989777331⟩), (true, ⟨false, 144974963308423816⟩), (true, ⟨false, 144867095032152667⟩)], [(false, ⟨false, 144848007051919779⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 7520004], [0, 0, 0, 7070442], [0, 0, 0, 6620880], [0, 0, 0, 6171319], [0, 0, 0, 5721757]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12060425], [0, 0, 0, 10787000], [0, 0, 0, 9513575], [0, 0, 0, 8240149], [0, 0, 0, 6966724]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [672286, 0, 0, 0], [2097132, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p35_58 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_58 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_59 : SlimCountTreeJ := .split 3 t_bn_p35_57 t_bn_p35_58

private theorem ok_bn_p35_59 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_57 ok_bn_p35_58

private def t_bn_p35_60 : SlimCountTreeJ := .split 0 t_bn_p35_52 t_bn_p35_59

private theorem ok_bn_p35_60 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_60 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_12_eq pc_bn_p35_13_eq ok_bn_p35_52 ok_bn_p35_59

private def t_bn_p35_61 : SlimCountTreeJ := .split 1 t_bn_p35_45 t_bn_p35_60

private theorem ok_bn_p35_61 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_45 ok_bn_p35_60

private def t_bn_p35_62 : SlimCountTreeJ := .split 3 t_bn_p35_24 t_bn_p35_61

private theorem ok_bn_p35_62 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_62 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_24 ok_bn_p35_61

private def t_bn_p35_63 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 146312845665772544⟩), (false, ⟨false, 124814054317822529⟩), (false, ⟨false, 122126705399328777⟩), (false, ⟨false, 120783030940081901⟩), (false, ⟨false, 120447112325270182⟩), (false, ⟨false, 120405122498418717⟩), (true, ⟨false, 133365605798722041⟩), (true, ⟨false, 111138004832268367⟩), (true, ⟨false, 100024204349041530⟩), (true, ⟨false, 94467304107428112⟩), (true, ⟨false, 91688853986621403⟩), (true, ⟨false, 91515200854070983⟩), (true, ⟨false, 91428374287795773⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19533912], [0, 0, 0, 19070604], [0, 0, 0, 18607296], [0, 0, 0, 18143988], [0, 0, 0, 17680680]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 148248006957703149⟩), (false, ⟨false, 126446632235978171⟩), (false, ⟨false, 123721460395762548⟩), (false, ⟨false, 122358874475654737⟩), (false, ⟨false, 121677581515600831⟩), (false, ⟨false, 121592419895594092⟩), (false, ⟨false, 121549839085590723⟩), (true, ⟨false, 133275860011761421⟩), (true, ⟨false, 111063216676467851⟩), (true, ⟨false, 99956895008821066⟩), (true, ⟨false, 94403734174997673⟩), (true, ⟨false, 93015443966541825⟩), (true, ⟨false, 92668371414427863⟩), (true, ⟨false, 92494835138370882⟩), (true, ⟨false, 92408067000342391⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19394618], [0, 0, 0, 18935815], [0, 0, 0, 18477012], [0, 0, 0, 18018209], [0, 0, 0, 17559407]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward)))

private theorem ok_bn_p35_63 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_63 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_64 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 145941994065872470⟩), (false, ⟨false, 134836029974834726⟩), (false, ⟨false, 129283047929315854⟩), (false, ⟨false, 126506556906556418⟩), (false, ⟨false, 126159495528711488⟩), (false, ⟨false, 126072730184250255⟩), (true, ⟨false, 145137143125158003⟩), (true, ⟨false, 120947619270965002⟩), (true, ⟨false, 108852857343868502⟩), (true, ⟨false, 105829166862094377⟩), (true, ⟨false, 104317321621207314⟩), (true, ⟨false, 104128340966096431⟩), (true, ⟨false, 104081095802318710⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 24731638], [0, 0, 0, 23419275], [0, 0, 0, 22106912], [0, 0, 0, 20794549], [0, 0, 0, 19482186]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 147867901344633128⟩), (false, ⟨false, 136608749067919838⟩), (false, ⟨false, 130979172929563193⟩), (false, ⟨false, 128164384860384871⟩), (false, ⟨false, 127460687843090290⟩), (false, ⟨false, 127284763588766645⟩), (false, ⟨false, 127240782525185733⟩), (true, ⟨false, 145071406337167420⟩), (true, ⟨false, 120892838614306183⟩), (true, ⟨false, 108803554752875565⟩), (true, ⟨false, 105781233787517910⟩), (true, ⟨false, 105403443666848203⟩), (true, ⟨false, 105214548606513349⟩), (true, ⟨false, 105120101076345922⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 24561938], [0, 0, 0, 23262337], [0, 0, 0, 21962735], [0, 0, 0, 20663133], [0, 0, 0, 19363531]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16474854], [0, 0, 0, 16011546], [0, 0, 0, 15548238], [0, 0, 0, 15084930], [0, 0, 0, 14621622]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 146312845665772544⟩), (false, ⟨false, 124814054317822529⟩), (false, ⟨false, 122126705399328777⟩), (false, ⟨false, 120783030940081901⟩), (false, ⟨false, 120447112325270182⟩), (false, ⟨false, 120405122498418717⟩), (true, ⟨false, 133365605798722041⟩), (true, ⟨false, 111138004832268367⟩), (true, ⟨false, 100024204349041530⟩), (true, ⟨false, 94467304107428112⟩), (true, ⟨false, 91688853986621403⟩), (true, ⟨false, 91515200854070983⟩), (true, ⟨false, 91428374287795773⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 25041089], [0, 0, 0, 24384907], [0, 0, 0, 23728726], [0, 0, 0, 23072544], [0, 0, 0, 22416363]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 146182634323057705⟩), (false, ⟨false, 124443119144680277⟩), (false, ⟨false, 123084399446031687⟩), (false, ⟨false, 122914559483700613⟩), (true, ⟨false, 137307949166996954⟩), (true, ⟨false, 114423290972497461⟩), (true, ⟨false, 102980961875247715⟩), (true, ⟨false, 97259797326622842⟩), (true, ⟨false, 96544651758044732⟩), (true, ⟨false, 96365865365900204⟩), (true, ⟨false, 96276472169827940⟩), (true, ⟨false, 96231775571791808⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15765680], [0, 0, 0, 15302372], [0, 0, 0, 14839064], [0, 0, 0, 14375756], [0, 0, 0, 13912448]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 148126275825210171⟩), (false, ⟨false, 126088694030314604⟩), (false, ⟨false, 123333996305952658⟩), (false, ⟨false, 123247912002066347⟩), (false, ⟨false, 123204869850123191⟩), (true, ⟨false, 137191517814714229⟩), (true, ⟨false, 114326264845595191⟩), (true, ⟨false, 102893638361035672⟩), (true, ⟨false, 97177325118755912⟩), (true, ⟨false, 96462785963470942⟩), (true, ⟨false, 96284151174649699⟩)], [(false, ⟨false, 123178672563796460⟩)], (.coupledZero 11)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 148248006957703149⟩), (false, ⟨false, 126446632235978171⟩), (false, ⟨false, 123721460395762548⟩), (false, ⟨false, 122358874475654737⟩), (false, ⟨false, 121677581515600831⟩), (false, ⟨false, 121592419895594092⟩), (false, ⟨false, 121549839085590723⟩), (true, ⟨false, 133275860011761421⟩), (true, ⟨false, 111063216676467851⟩), (true, ⟨false, 99956895008821066⟩), (true, ⟨false, 94403734174997673⟩), (true, ⟨false, 93015443966541825⟩), (true, ⟨false, 92668371414427863⟩), (true, ⟨false, 92494835138370882⟩), (true, ⟨false, 92408067000342391⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 24869329], [0, 0, 0, 24219528], [0, 0, 0, 23569728], [0, 0, 0, 22919927], [0, 0, 0, 22270126]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 148114661067467633⟩), (false, ⟨false, 126071271893700797⟩), (false, ⟨false, 124693560070340369⟩), (false, ⟨false, 124349132114500262⟩), (false, ⟨false, 124176918136580208⟩), (false, ⟨false, 124090811147620181⟩), (true, ⟨false, 137226362087941844⟩), (true, ⟨false, 114355301739951536⟩), (true, ⟨false, 102919771565956382⟩), (true, ⟨false, 100060889022457593⟩), (true, ⟨false, 98631447750708199⟩), (true, ⟨false, 97916727114833502⟩), (true, ⟨false, 97559366796896153⟩), (true, ⟨false, 97380686637927479⟩), (true, ⟨false, 97291346558443142⟩), (true, ⟨false, 97246676518700973⟩)], [(false, ⟨false, 124064386224494508⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 15662579], [0, 0, 0, 15203776], [0, 0, 0, 14744973], [0, 0, 0, 14286170], [0, 0, 0, 13827368]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward)))

private theorem ok_bn_p35_64 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_64 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_65 : SlimCountTreeJ := .split 3 t_bn_p35_63 t_bn_p35_64

private theorem ok_bn_p35_65 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_65 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_63 ok_bn_p35_64

private def t_bn_p35_66 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 150188413449067312⟩), (false, ⟨false, 128083942430546878⟩), (false, ⟨false, 125320883553231823⟩), (false, ⟨false, 123939354114574296⟩), (false, ⟨false, 123248589395245532⟩), (false, ⟨false, 122903207035581150⟩), (false, ⟨false, 122730515855748959⟩), (false, ⟨false, 122644170265832864⟩), (true, ⟨false, 133184488478817851⟩), (true, ⟨false, 110987073732348209⟩), (true, ⟨false, 99888366359113388⟩), (true, ⟨false, 94339012672495977⟩), (true, ⟨false, 93645343461668800⟩), (true, ⟨false, 93471926158962006⟩), (true, ⟨false, 93385217507608609⟩), (true, ⟨false, 93341863181931910⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19251106], [0, 0, 0, 18796887], [0, 0, 0, 18342667], [0, 0, 0, 17888448], [0, 0, 0, 17434228]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 150777085231579211⟩), (false, ⟨false, 128595175192517894⟩), (false, ⟨false, 125822436437635229⟩), (false, ⟨false, 124436067060193896⟩), (false, ⟨false, 123742882371473230⟩), (false, ⟨false, 123699558328428188⟩), (true, ⟨false, 133091460234367902⟩), (true, ⟨false, 110909550195306585⟩), (true, ⟨false, 99818595175775926⟩), (true, ⟨false, 94273117666010597⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19102968], [0, 0, 0, 18653407], [0, 0, 0, 18203845], [0, 0, 0, 17754283], [0, 0, 0, 17304722]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) .leafJointInward)))

private theorem ok_bn_p35_66 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_66 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_67 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 149798937314785734⟩), (false, ⟨false, 138386302333798574⟩), (false, ⟨false, 132679984843304994⟩), (false, ⟨false, 129826826098058204⟩), (false, ⟨false, 128400246725434809⟩), (true, ⟨false, 145004473698017798⟩), (true, ⟨false, 120837061415014831⟩), (true, ⟨false, 108753355273513348⟩), (true, ⟨false, 107242892005825662⟩), (true, ⟨false, 106487660371981819⟩), (true, ⟨false, 106110044555059898⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 24386834], [0, 0, 0, 23100215], [0, 0, 0, 21813596], [0, 0, 0, 20526977], [0, 0, 0, 19240358]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 151735087530892010⟩), (false, ⟨false, 140168679067074021⟩), (false, ⟨false, 134385474835165027⟩), (false, ⟨false, 131493872719210530⟩), (false, ⟨false, 130048071661233281⟩), (false, ⟨false, 129686621396738969⟩), (false, ⟨false, 129505896264491813⟩), (true, ⟨false, 144936322381415549⟩), (true, ⟨false, 120780268651179624⟩), (true, ⟨false, 108702241786061661⟩), (true, ⟨false, 107192488427921915⟩), (true, ⟨false, 107098128843038180⟩)], [(false, ⟨false, 129477437350844494⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 17090807], [0, 0, 0, 16191683], [0, 0, 0, 15292560], [0, 0, 0, 14393436], [0, 0, 0, 13494313]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6, 8], 5, true⟩)) .leafJointInward))

private theorem ok_bn_p35_67 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 8000000⟩, lamU := ⟨732165, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_67 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_68 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 150063607112387914⟩), (false, ⟨false, 127721662150420961⟩), (false, ⟨false, 124928919030175091⟩), (false, ⟨false, 124579826140144357⟩), (false, ⟨false, 124405279695128990⟩), (false, ⟨false, 124318006472621306⟩), (true, ⟨false, 137108153601152163⟩), (true, ⟨false, 114256794667626802⟩), (true, ⟨false, 102831115200864122⟩), (true, ⟨false, 99974695334173452⟩), (true, ⟨false, 98546485400828117⟩), (true, ⟨false, 97832380434155449⟩), (true, ⟨false, 97475327950819115⟩), (true, ⟨false, 97296801709150948⟩), (true, ⟨false, 97252170148733906⟩)], [(false, ⟨false, 124291564561212117⟩)], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 150188413449067312⟩), (false, ⟨false, 128083942430546878⟩), (false, ⟨false, 125320883553231823⟩), (false, ⟨false, 123939354114574296⟩), (false, ⟨false, 123248589395245532⟩), (false, ⟨false, 122903207035581150⟩), (false, ⟨false, 122730515855748959⟩), (false, ⟨false, 122644170265832864⟩), (true, ⟨false, 133184488478817851⟩), (true, ⟨false, 110987073732348209⟩), (true, ⟨false, 99888366359113388⟩), (true, ⟨false, 94339012672495977⟩), (true, ⟨false, 93645343461668800⟩), (true, ⟨false, 93471926158962006⟩), (true, ⟨false, 93385217507608609⟩), (true, ⟨false, 93341863181931910⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17434228], [0, 0, 0, 16980009], [0, 0, 0, 16525789], [0, 0, 0, 16071570], [0, 0, 0, 15617350]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 150051892626774254⟩), (false, ⟨false, 127704090422000470⟩), (false, ⟨false, 126307352784202108⟩), (false, ⟨false, 125608983965302927⟩), (false, ⟨false, 125259799555853337⟩), (false, ⟨false, 125172503453490939⟩), (true, ⟨false, 137143297057993144⟩), (true, ⟨false, 114286080881660953⟩), (true, ⟨false, 102857472793494858⟩), (true, ⟨false, 100000320771453334⟩), (true, ⟨false, 98571744760432572⟩), (true, ⟨false, 98214600757677381⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15555919], [0, 0, 0, 15101700], [0, 0, 0, 14647480], [0, 0, 0, 14193261], [0, 0, 0, 13739041]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 152006133627843909⟩), (false, ⟨false, 129359296222652147⟩), (false, ⟨false, 126528441547003176⟩), (false, ⟨false, 125820727878090933⟩), (false, ⟨false, 125466871043634812⟩), (false, ⟨false, 125378406835020781⟩), (true, ⟨false, 137023274709071805⟩), (true, ⟨false, 114186062257559837⟩), (true, ⟨false, 102767456031803853⟩), (true, ⟨false, 99912804475364857⟩), (true, ⟨false, 98485478697145359⟩), (true, ⟨false, 98307062974867921⟩), (true, ⟨false, 98217855113729202⟩), (true, ⟨false, 98173251183159843⟩)], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 150777085231579211⟩), (false, ⟨false, 128595175192517894⟩), (false, ⟨false, 125822436437635229⟩), (false, ⟨false, 124436067060193896⟩), (false, ⟨false, 123742882371473230⟩), (false, ⟨false, 123699558328428188⟩), (true, ⟨false, 133091460234367902⟩), (true, ⟨false, 110909550195306585⟩), (true, ⟨false, 99818595175775926⟩), (true, ⟨false, 94273117666010597⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17304722], [0, 0, 0, 16855160], [0, 0, 0, 16405598], [0, 0, 0, 15956037], [0, 0, 0, 15506475]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14376205], [0, 0, 0, 13926643], [0, 0, 0, 13477082], [0, 0, 0, 13027520], [0, 0, 0, 12577958]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 150777085231579211⟩), (false, ⟨false, 128595175192517894⟩), (false, ⟨false, 125822436437635229⟩), (false, ⟨false, 124436067060193896⟩), (false, ⟨false, 123742882371473230⟩), (false, ⟨false, 123699558328428188⟩), (true, ⟨false, 133091460234367902⟩), (true, ⟨false, 110909550195306585⟩), (true, ⟨false, 99818595175775926⟩), (true, ⟨false, 94273117666010597⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) .leafJointInward))

private theorem ok_bn_p35_68 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨732165, 8000000⟩, lamU := ⟨878598, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_68 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_69 : SlimCountTreeJ := .split 1 t_bn_p35_67 t_bn_p35_68

private theorem ok_bn_p35_69 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_69 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 8000000⟩, lamU := ⟨732165, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨732165, 8000000⟩, lamU := ⟨878598, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_67 ok_bn_p35_68

private def t_bn_p35_70 : SlimCountTreeJ := .split 3 t_bn_p35_66 t_bn_p35_69

private theorem ok_bn_p35_70 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_70 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_66 ok_bn_p35_69

private def t_bn_p35_71 : SlimCountTreeJ := .split 0 t_bn_p35_65 t_bn_p35_70

private theorem ok_bn_p35_71 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_71 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_12_eq pc_bn_p35_13_eq ok_bn_p35_65 ok_bn_p35_70

private def t_bn_p35_72 : SlimCountTreeJ :=
  (.split 0 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 1 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) .leafJointInward)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 1 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward))))

private theorem ok_bn_p35_72 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨878598, 8000000⟩, lamU := ⟨1025031, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_72 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_73 : SlimCountTreeJ :=
  (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 108503086323823247⟩), (false, ⟨false, 99054072762746134⟩), (false, ⟨false, 97872946067611495⟩), (false, ⟨false, 97725305230719665⟩), (false, ⟨false, 97688395021496707⟩), (true, ⟨false, 75592108488616897⟩), (true, ⟨false, 56694081366462672⟩), (true, ⟨false, 51969574585924116⟩), (true, ⟨false, 50788447890789477⟩), (true, ⟨false, 50493166217005817⟩), (true, ⟨false, 50345525380113987⟩), (true, ⟨false, 50271704961668072⟩), (true, ⟨false, 50234794752445114⟩)], [(false, ⟨false, 97672580222378960⟩)], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward))

private theorem ok_bn_p35_73 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1025031, 8000000⟩, lamU := ⟨1171464, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_73 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_74 : SlimCountTreeJ := .split 1 t_bn_p35_72 t_bn_p35_73

private theorem ok_bn_p35_74 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨878598, 8000000⟩, lamU := ⟨1025031, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨1025031, 8000000⟩, lamU := ⟨1171464, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_72 ok_bn_p35_73

private def t_bn_p35_75 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 146429763530758873⟩), (false, ⟨false, 125164765600914436⟩), (false, ⟨false, 119848516118453326⟩), (false, ⟨false, 119183984933145687⟩), (false, ⟨false, 118851719340491867⟩), (false, ⟨false, 118768652942328412⟩), (true, ⟨false, 129464419394191771⟩), (true, ⟨false, 107887016161826476⟩), (true, ⟨false, 97098314545643828⟩), (true, ⟨false, 91703963737552504⟩), (true, ⟨false, 89006788333506842⟩), (true, ⟨false, 87658200631484011⟩)], [(false, ⟨false, 118744256243844369⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 17756988], [0, 0, 0, 17293680], [0, 0, 0, 16830372], [0, 0, 0, 16367065], [0, 0, 0, 15903757]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 146429763530758873⟩), (false, ⟨false, 125164765600914436⟩), (false, ⟨false, 119848516118453326⟩), (false, ⟨false, 119183984933145687⟩), (false, ⟨false, 118851719340491867⟩), (false, ⟨false, 118768652942328412⟩), (true, ⟨false, 129464419394191771⟩), (true, ⟨false, 107887016161826476⟩), (true, ⟨false, 97098314545643828⟩), (true, ⟨false, 91703963737552504⟩), (true, ⟨false, 89006788333506842⟩), (true, ⟨false, 87658200631484011⟩)], [(false, ⟨false, 118744256243844369⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 22524438], [0, 0, 0, 21868256], [0, 0, 0, 21212075], [0, 0, 0, 20555893], [0, 0, 0, 19899712]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 148336714773010184⟩), (false, ⟨false, 126775571254207970⟩), (false, ⟨false, 121385285374507416⟩), (false, ⟨false, 120037713904582277⟩), (false, ⟨false, 119869267470841634⟩), (true, ⟨false, 129366861112813284⟩), (true, ⟨false, 107805717594011070⟩), (true, ⟨false, 97025145834609963⟩), (true, ⟨false, 91634859954909409⟩), (true, ⟨false, 88939717015059132⟩), (true, ⟨false, 88602824147577847⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17635377], [0, 0, 0, 17176574], [0, 0, 0, 16717772], [0, 0, 0, 16258969], [0, 0, 0, 15800166]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 148336714773010184⟩), (false, ⟨false, 126775571254207970⟩), (false, ⟨false, 121385285374507416⟩), (false, ⟨false, 120037713904582277⟩), (false, ⟨false, 119869267470841634⟩), (true, ⟨false, 129366861112813284⟩), (true, ⟨false, 107805717594011070⟩), (true, ⟨false, 97025145834609963⟩), (true, ⟨false, 91634859954909409⟩), (true, ⟨false, 88939717015059132⟩), (true, ⟨false, 88602824147577847⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 22377723], [0, 0, 0, 21727922], [0, 0, 0, 21078121], [0, 0, 0, 20428320], [0, 0, 0, 19778519]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 145955615804692614⟩), (false, ⟨false, 125044874551275232⟩), (false, ⟨false, 119817189237920886⟩), (false, ⟨false, 118510267909582299⟩), (false, ⟨false, 118183537577497652⟩), (true, ⟨false, 125464447520504292⟩), (true, ⟨false, 104553706267086910⟩), (true, ⟨false, 94098335640378219⟩), (true, ⟨false, 88870650327023873⟩), (true, ⟨false, 86256807670346700⟩), (true, ⟨false, 84949886342008114⟩), (true, ⟨false, 84868203758986952⟩), (true, ⟨false, 84827362467476371⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15875713], [0, 0, 0, 15416911], [0, 0, 0, 14958108], [0, 0, 0, 14499305], [0, 0, 0, 14040502]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_75 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_75 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_76 : SlimCountTreeJ := .split 3 t_bn_p35_74 t_bn_p35_75

private theorem ok_bn_p35_76 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_76 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_74 ok_bn_p35_75

private def t_bn_p35_77 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_77 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_77 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_78 : SlimCountTreeJ := .split 2 t_bn_p35_76 t_bn_p35_77

private theorem ok_bn_p35_78 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_78 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_76 ok_bn_p35_77

private def t_bn_p35_79 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 1 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_79 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_35 spec_bn_p35 4
      { pL := ⟨142, 400⟩, pU := ⟨143, 400⟩, lamL := ⟨878598, 8000000⟩, lamU := ⟨1025031, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_79 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_80 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 1 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_80 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_36 spec_bn_p35 4
      { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨878598, 8000000⟩, lamU := ⟨1025031, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_80 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_81 : SlimCountTreeJ := .split 0 t_bn_p35_79 t_bn_p35_80

private theorem ok_bn_p35_81 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨878598, 8000000⟩, lamU := ⟨1025031, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_81 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨142, 400⟩, pU := ⟨143, 400⟩, lamL := ⟨878598, 8000000⟩, lamU := ⟨1025031, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨143, 400⟩, pU := ⟨144, 400⟩, lamL := ⟨878598, 8000000⟩, lamU := ⟨1025031, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_35_eq pc_bn_p35_36_eq ok_bn_p35_79 ok_bn_p35_80

private def t_bn_p35_82 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 108617734765577273⟩), (false, ⟨false, 99183052259719414⟩), (false, ⟨false, 98888218431411355⟩), (false, ⟨false, 98740801517257326⟩), (false, ⟨false, 98667093060180311⟩), (true, ⟨false, 75477460046862870⟩), (true, ⟨false, 56608095035147152⟩), (true, ⟨false, 51890753782218222⟩), (true, ⟨false, 51301086125602105⟩), (true, ⟨false, 51006252297294047⟩), (true, ⟨false, 50932543840217032⟩)], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 108734444955985550⟩), (false, ⟨false, 104024398089957137⟩), (false, ⟨false, 101669374656942931⟩), (false, ⟨false, 100491862940435828⟩), (false, ⟨false, 99903107082182276⟩), (false, ⟨false, 99755918117618888⟩), (false, ⟨false, 99682323635337194⟩), (false, ⟨false, 99645526394196347⟩), (true, ⟨false, 75360749856454593⟩), (true, ⟨false, 56520562392340944⟩), (true, ⟨false, 51810515526312532⟩), (true, ⟨false, 51663326561749144⟩), (true, ⟨false, 51626529320608297⟩)], [(false, ⟨false, 99629346747884172⟩)], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward))

private theorem ok_bn_p35_82 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1025031, 8000000⟩, lamU := ⟨1171464, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_82 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_83 : SlimCountTreeJ := .split 1 t_bn_p35_81 t_bn_p35_82

private theorem ok_bn_p35_83 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_83 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨878598, 8000000⟩, lamU := ⟨1025031, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1025031, 8000000⟩, lamU := ⟨1171464, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_81 ok_bn_p35_82

private def t_bn_p35_84 : SlimCountTreeJ :=
  (.split 0 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 148369822060732644⟩), (false, ⟨false, 126825232185791660⟩), (false, ⟨false, 121439084717056414⟩), (false, ⟨false, 121102450500260461⟩), (false, ⟨false, 121018291946061472⟩), (false, ⟨false, 120976212668961978⟩), (true, ⟨false, 129267539249645902⟩), (true, ⟨false, 107722949374704918⟩), (true, ⟨false, 96950654437234426⟩), (true, ⟨false, 91564506968499180⟩), (true, ⟨false, 90217970101315368⟩), (true, ⟨false, 89544701667723462⟩), (true, ⟨false, 89502622390623967⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17509828], [0, 0, 0, 17055608], [0, 0, 0, 16601389], [0, 0, 0, 16147169], [0, 0, 0, 15692950]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 148369822060732644⟩), (false, ⟨false, 126825232185791660⟩), (false, ⟨false, 121439084717056414⟩), (false, ⟨false, 121102450500260461⟩), (false, ⟨false, 121018291946061472⟩), (false, ⟨false, 120976212668961978⟩), (true, ⟨false, 129267539249645902⟩), (true, ⟨false, 107722949374704918⟩), (true, ⟨false, 96950654437234426⟩), (true, ⟨false, 91564506968499180⟩), (true, ⟨false, 90217970101315368⟩), (true, ⟨false, 89544701667723462⟩), (true, ⟨false, 89502622390623967⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15692950], [0, 0, 0, 15238730], [0, 0, 0, 14784511], [0, 0, 0, 14330291], [0, 0, 0, 13876072]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 145991354431123282⟩), (false, ⟨false, 125098482490921234⟩), (false, ⟨false, 119875264505870722⟩), (false, ⟨false, 119548813381805065⟩), (false, ⟨false, 119385587819772236⟩), (false, ⟨false, 119303975038755822⟩), (false, ⟨false, 119263168648247615⟩), (true, ⟨false, 125357231641212288⟩), (true, ⟨false, 104464359701010240⟩), (true, ⟨false, 94017923730909216⟩), (true, ⟨false, 88794705745858704⟩), (true, ⟨false, 86183096753333448⟩), (true, ⟨false, 85856645629267791⟩), (true, ⟨false, 85775032848251376⟩), (true, ⟨false, 85734226457743169⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15767613], [0, 0, 0, 15313393], [0, 0, 0, 14859174], [0, 0, 0, 14404954], [0, 0, 0, 13950735]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 148403528394062165⟩), (false, ⟨false, 126875791685785942⟩), (false, ⟨false, 124184824597251414⟩), (false, ⟨false, 122839341052984150⟩), (false, ⟨false, 122166599280850518⟩), (false, ⟨false, 122082506559333814⟩), (false, ⟨false, 122040460198575462⟩), (true, ⟨false, 129166420249657339⟩), (true, ⟨false, 107638683541381116⟩), (true, ⟨false, 96874815187243004⟩), (true, ⟨false, 91492881010173948⟩), (true, ⟨false, 90820139238040316⟩), (true, ⟨false, 90483768351973500⟩), (true, ⟨false, 90399675630456796⟩)], [(false, ⟨false, 122015361723952861⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 17379933], [0, 0, 0, 16930371], [0, 0, 0, 16480810], [0, 0, 0, 16031248], [0, 0, 0, 15581686]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 148403528394062165⟩), (false, ⟨false, 126875791685785942⟩), (false, ⟨false, 124184824597251414⟩), (false, ⟨false, 122839341052984150⟩), (false, ⟨false, 122166599280850518⟩), (false, ⟨false, 122082506559333814⟩), (false, ⟨false, 122040460198575462⟩), (true, ⟨false, 129166420249657339⟩), (true, ⟨false, 107638683541381116⟩), (true, ⟨false, 96874815187243004⟩), (true, ⟨false, 91492881010173948⟩), (true, ⟨false, 90820139238040316⟩), (true, ⟨false, 90483768351973500⟩), (true, ⟨false, 90399675630456796⟩)], [(false, ⟨false, 122015361723952861⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 15581686], [0, 0, 0, 15132125], [0, 0, 0, 14682563], [0, 0, 0, 14233001], [0, 0, 0, 13783439]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 146027738384113323⟩), (false, ⟨false, 125153058420406295⟩), (false, ⟨false, 122543723424942916⟩), (false, ⟨false, 121239055927211227⟩), (false, ⟨false, 120586722178345382⟩), (false, ⟨false, 120423638741128921⟩), (false, ⟨false, 120342097022520690⟩), (false, ⟨false, 120301326163216575⟩), (true, ⟨false, 125248079782242165⟩), (true, ⟨false, 104373399818535137⟩), (true, ⟨false, 93936059836681623⟩), (true, ⟨false, 88717389845754866⟩), (true, ⟨false, 87412722348023177⟩), (true, ⟨false, 86760388599157332⟩), (true, ⟨false, 86597305161940871⟩), (true, ⟨false, 86556534302636755⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15656477], [0, 0, 0, 15206915], [0, 0, 0, 14757353], [0, 0, 0, 14307792], [0, 0, 0, 13858230]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p35_84 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨878598, 8000000⟩, lamU := ⟨1025031, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_84 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_85 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16816425], [0, 0, 0, 15907986], [0, 0, 0, 14999547], [0, 0, 0, 14091108], [0, 0, 0, 13182669]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16707629], [0, 0, 0, 15808506], [0, 0, 0, 14909382], [0, 0, 0, 14010259], [0, 0, 0, 13111136]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward))

private theorem ok_bn_p35_85 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1025031, 8000000⟩, lamU := ⟨1171464, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_85 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_86 : SlimCountTreeJ := .split 1 t_bn_p35_84 t_bn_p35_85

private theorem ok_bn_p35_86 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_86 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨878598, 8000000⟩, lamU := ⟨1025031, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨1025031, 8000000⟩, lamU := ⟨1171464, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_84 ok_bn_p35_85

private def t_bn_p35_87 : SlimCountTreeJ := .split 3 t_bn_p35_83 t_bn_p35_86

private theorem ok_bn_p35_87 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_87 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_83 ok_bn_p35_86

private def t_bn_p35_88 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_88 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_88 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_89 : SlimCountTreeJ := .split 2 t_bn_p35_87 t_bn_p35_88

private theorem ok_bn_p35_89 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_89 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_87 ok_bn_p35_88

private def t_bn_p35_90 : SlimCountTreeJ := .split 0 t_bn_p35_78 t_bn_p35_89

private theorem ok_bn_p35_90 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_90 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_12_eq pc_bn_p35_13_eq ok_bn_p35_78 ok_bn_p35_89

private def t_bn_p35_91 : SlimCountTreeJ := .split 1 t_bn_p35_71 t_bn_p35_90

private theorem ok_bn_p35_91 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_91 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_71 ok_bn_p35_90

private def t_bn_p35_92 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 17853332], [0, 0, 0, 16540969], [0, 0, 0, 15228606], [0, 0, 0, 13916243], [0, 0, 0, 12603880]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 17770835], [0, 0, 0, 16471234], [0, 0, 0, 15171632], [0, 0, 0, 13872030], [0, 0, 0, 12572428]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 146182634323057705⟩), (false, ⟨false, 124443119144680277⟩), (false, ⟨false, 123084399446031687⟩), (false, ⟨false, 122914559483700613⟩), (true, ⟨false, 137307949166996954⟩), (true, ⟨false, 114423290972497461⟩), (true, ⟨false, 102980961875247715⟩), (true, ⟨false, 97259797326622842⟩), (true, ⟨false, 96544651758044732⟩), (true, ⟨false, 96365865365900204⟩), (true, ⟨false, 96276472169827940⟩), (true, ⟨false, 96231775571791808⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 19704154], [0, 0, 0, 18391791], [0, 0, 0, 17079428], [0, 0, 0, 15767065], [0, 0, 0, 14454702]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 148114661067467633⟩), (false, ⟨false, 126071271893700797⟩), (false, ⟨false, 124693560070340369⟩), (false, ⟨false, 124349132114500262⟩), (false, ⟨false, 124176918136580208⟩), (false, ⟨false, 124090811147620181⟩), (true, ⟨false, 137226362087941844⟩), (true, ⟨false, 114355301739951536⟩), (true, ⟨false, 102919771565956382⟩), (true, ⟨false, 100060889022457593⟩), (true, ⟨false, 98631447750708199⟩), (true, ⟨false, 97916727114833502⟩), (true, ⟨false, 97559366796896153⟩), (true, ⟨false, 97380686637927479⟩), (true, ⟨false, 97291346558443142⟩), (true, ⟨false, 97246676518700973⟩)], [(false, ⟨false, 124064386224494508⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 19583655], [0, 0, 0, 18284053], [0, 0, 0, 16984451], [0, 0, 0, 15684849], [0, 0, 0, 14385248]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_92 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_92 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_93 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18453340], [0, 0, 0, 16531910], [0, 0, 0, 14610479], [0, 0, 0, 12689049], [0, 0, 0, 10767618]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [982235, 0, 0, 0], [3062859, 0, 0, 0], [5143483, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18407292], [0, 0, 0, 16504545], [0, 0, 0, 14601798], [0, 0, 0, 12699051], [0, 0, 0, 10796304]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12873011], [0, 0, 0, 11560648], [0, 0, 0, 10248286], [0, 0, 0, 8935923], [0, 0, 0, 7623560]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [1063532, 0, 0, 0], [2484626, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12839203], [0, 0, 0, 11539601], [0, 0, 0, 10239999], [0, 0, 0, 8940398], [0, 0, 0, 7640796]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [1005536, 0, 0, 0], [2428310, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_93 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_93 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_94 : SlimCountTreeJ := .split 3 t_bn_p35_92 t_bn_p35_93

private theorem ok_bn_p35_94 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_94 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_92 ok_bn_p35_93

private def t_bn_p35_95 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 149798937314785734⟩), (false, ⟨false, 138386302333798574⟩), (false, ⟨false, 132679984843304994⟩), (false, ⟨false, 129826826098058204⟩), (false, ⟨false, 128400246725434809⟩), (true, ⟨false, 145004473698017798⟩), (true, ⟨false, 120837061415014831⟩), (true, ⟨false, 108753355273513348⟩), (true, ⟨false, 107242892005825662⟩), (true, ⟨false, 106487660371981819⟩), (true, ⟨false, 106110044555059898⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 28169807], [0, 0, 0, 26286068], [0, 0, 0, 24402329], [0, 0, 0, 22518590], [0, 0, 0, 20634851]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 151735087530892010⟩), (false, ⟨false, 140168679067074021⟩), (false, ⟨false, 134385474835165027⟩), (false, ⟨false, 131493872719210530⟩), (false, ⟨false, 130048071661233281⟩), (false, ⟨false, 129686621396738969⟩), (false, ⟨false, 129505896264491813⟩), (true, ⟨false, 144936322381415549⟩), (true, ⟨false, 120780268651179624⟩), (true, ⟨false, 108702241786061661⟩), (true, ⟨false, 107192488427921915⟩), (true, ⟨false, 107098128843038180⟩)], [(false, ⟨false, 129477437350844494⟩)], (.normalized 10 (.active ⟨[0, 0, 0, 27981808], [0, 0, 0, 26117385], [0, 0, 0, 24252963], [0, 0, 0, 22388541], [0, 0, 0, 20524119]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 150051892626774254⟩), (false, ⟨false, 127704090422000470⟩), (false, ⟨false, 126307352784202108⟩), (false, ⟨false, 125608983965302927⟩), (false, ⟨false, 125259799555853337⟩), (false, ⟨false, 125172503453490939⟩), (true, ⟨false, 137143297057993144⟩), (true, ⟨false, 114286080881660953⟩), (true, ⟨false, 102857472793494858⟩), (true, ⟨false, 100000320771453334⟩), (true, ⟨false, 98571744760432572⟩), (true, ⟨false, 98214600757677381⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 19458558], [0, 0, 0, 18171939], [0, 0, 0, 16885320], [0, 0, 0, 15598701], [0, 0, 0, 14312082]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 151994316555309508⟩), (false, ⟨false, 129341570613850545⟩), (false, ⟨false, 126509977371168174⟩), (false, ⟨false, 126333002793500525⟩), (false, ⟨false, 126244515504666701⟩), (true, ⟨false, 137058725926675009⟩), (true, ⟨false, 114215604938895841⟩), (true, ⟨false, 102794044445006257⟩), (true, ⟨false, 99938654321533861⟩), (true, ⟨false, 99224806790665762⟩), (true, ⟨false, 99135575849307249⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 19328987], [0, 0, 0, 18055562], [0, 0, 0, 16782136], [0, 0, 0, 15508711], [0, 0, 0, 14235286]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_95 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_95 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_96 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12536365], [0, 0, 0, 11249746], [0, 0, 0, 9963127], [0, 0, 0, 8676508], [0, 0, 0, 7389889]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12495773], [0, 0, 0, 11222347], [0, 0, 0, 9948922], [0, 0, 0, 8675496], [0, 0, 0, 7402071]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12800742], [0, 0, 0, 11514123], [0, 0, 0, 10227504], [0, 0, 0, 8940885], [0, 0, 0, 7654266]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12757713], [0, 0, 0, 11484287], [0, 0, 0, 10210862], [0, 0, 0, 8937436], [0, 0, 0, 7664011]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p35_96 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_96 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_97 : SlimCountTreeJ := .split 3 t_bn_p35_95 t_bn_p35_96

private theorem ok_bn_p35_97 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_97 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_95 ok_bn_p35_96

private def t_bn_p35_98 : SlimCountTreeJ := .split 0 t_bn_p35_94 t_bn_p35_97

private theorem ok_bn_p35_98 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_98 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_12_eq pc_bn_p35_13_eq ok_bn_p35_94 ok_bn_p35_97

private def t_bn_p35_99 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 146416145759395860⟩), (false, ⟨false, 125144338943869916⟩), (false, ⟨false, 119826387239988430⟩), (false, ⟨false, 119660201249242133⟩), (true, ⟨false, 129505272708280809⟩), (true, ⟨false, 107921060590234007⟩), (true, ⟨false, 97128954531210606⟩), (true, ⟨false, 91732901501698906⟩), (true, ⟨false, 89034874986943056⟩), (true, ⟨false, 88697621672598574⟩), (true, ⟨false, 88613308344012453⟩)], [(false, ⟨false, 119635573588992376⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 14066025], [0, 0, 0, 13139409], [0, 0, 0, 12212793], [0, 0, 0, 11286177], [0, 0, 0, 10359561]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 148322982500465956⟩), (false, ⟨false, 126754972845391628⟩), (false, ⟨false, 121362970431623046⟩), (false, ⟨false, 121025970280762509⟩), (false, ⟨false, 120857470205332241⟩), (false, ⟨false, 120773220167617107⟩), (true, ⟨false, 129408057930445968⟩), (true, ⟨false, 107840048275371640⟩), (true, ⟨false, 97056043447834476⟩), (true, ⟨false, 91664041034065894⟩), (true, ⟨false, 90316040430623748⟩), (true, ⟨false, 89642040128902675⟩), (true, ⟨false, 89557790091187541⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13980263], [0, 0, 0, 13062657], [0, 0, 0, 12145052], [0, 0, 0, 11227446], [0, 0, 0, 10309841]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9283558], [0, 0, 0, 8362699], [0, 0, 0, 7441839], [0, 0, 0, 6520979], [0, 0, 0, 5600120]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [794111, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 143504114219605510⟩), (false, ⟨false, 123208573923188193⟩), (false, ⟨false, 120671631386136028⟩), (false, ⟨false, 119403160117609946⟩), (false, ⟨false, 118768924483346905⟩), (false, ⟨false, 118451806666215384⟩), (false, ⟨false, 118293247757649624⟩), (false, ⟨false, 118253608030508184⟩), (true, ⟨false, 121773241778503899⟩), (true, ⟨false, 101477701482086582⟩), (true, ⟨false, 91329931333877924⟩), (true, ⟨false, 86256046259773595⟩), (true, ⟨false, 83719103722721430⟩), (true, ⟨false, 83084868088458389⟩), (true, ⟨false, 83005588634175508⟩)], [(false, ⟨false, 118230042909514676⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 7612471], [0, 0, 0, 6943904], [0, 0, 0, 6275337], [0, 0, 0, 5606770], [0, 0, 0, 4938203]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [421544, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) .leafJointInward)

private theorem ok_bn_p35_99 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_99 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_100 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 148355972001786572⟩), (false, ⟨false, 126804457097372552⟩), (false, ⟨false, 124110517734320799⟩), (false, ⟨false, 122763548052794923⟩), (false, ⟨false, 122090063212031985⟩), (false, ⟨false, 121921692001841250⟩), (false, ⟨false, 121879599199293566⟩), (true, ⟨false, 129309089426484118⟩), (true, ⟨false, 107757574522070098⟩), (true, ⟨false, 96981817069863088⟩), (true, ⟨false, 91593938343759583⟩), (true, ⟨false, 90920453502996645⟩), (true, ⟨false, 90583711082615176⟩), (true, ⟨false, 90499525477519808⟩)], [(false, ⟨false, 121854493555586536⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 13890658], [0, 0, 0, 12982219], [0, 0, 0, 12073780], [0, 0, 0, 11165341], [0, 0, 0, 10256902]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12762474], [0, 0, 0, 12312913], [0, 0, 0, 11863351], [0, 0, 0, 11413789], [0, 0, 0, 10964228]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 146027738384113323⟩), (false, ⟨false, 125153058420406295⟩), (false, ⟨false, 122543723424942916⟩), (false, ⟨false, 121239055927211227⟩), (false, ⟨false, 120586722178345382⟩), (false, ⟨false, 120423638741128921⟩), (false, ⟨false, 120342097022520690⟩), (false, ⟨false, 120301326163216575⟩), (true, ⟨false, 125248079782242165⟩), (true, ⟨false, 104373399818535137⟩), (true, ⟨false, 93936059836681623⟩), (true, ⟨false, 88717389845754866⟩), (true, ⟨false, 87412722348023177⟩), (true, ⟨false, 86760388599157332⟩), (true, ⟨false, 86597305161940871⟩), (true, ⟨false, 86556534302636755⟩)], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 148389557189161995⟩), (false, ⟨false, 126854834878435686⟩), (false, ⟨false, 124162994589594897⟩), (false, ⟨false, 123490034517384700⟩), (false, ⟨false, 123153554481279601⟩), (false, ⟨false, 122985314463227052⟩), (false, ⟨false, 122901194454200777⟩), (true, ⟨false, 129208333864357851⟩), (true, ⟨false, 107673611553631542⟩), (true, ⟨false, 96906250398268388⟩), (true, ⟨false, 91522569820586811⟩), (true, ⟨false, 91354329802534261⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12000117], [0, 0, 0, 11550555], [0, 0, 0, 11100994], [0, 0, 0, 10651432], [0, 0, 0, 10201870]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 148343237428164074⟩), (false, ⟨false, 126785355236938805⟩), (false, ⟨false, 124090619963035646⟩), (false, ⟨false, 123753778053797751⟩), (true, ⟨false, 129347293147351613⟩), (true, ⟨false, 107789410956126344⟩), (true, ⟨false, 97010469860513709⟩), (true, ⟨false, 94315734586610550⟩), (true, ⟨false, 92968366949658971⟩), (true, ⟨false, 92294683131183181⟩), (true, ⟨false, 92252577892528444⟩)], [(false, ⟨false, 123728202410786768⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 10226294], [0, 0, 0, 9324027], [0, 0, 0, 8421759], [0, 0, 0, 7519492], [0, 0, 0, 6617225]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 143594775229115841⟩), (false, ⟨false, 123344565437453689⟩), (false, ⟨false, 120813289213495920⟩), (false, ⟨false, 119547651101517035⟩), (false, ⟨false, 118914832045527593⟩), (false, ⟨false, 118598422517532872⟩), (false, ⟨false, 118440217753535511⟩), (true, ⟨false, 121501258749972909⟩), (true, ⟨false, 101251048958310757⟩), (true, ⟨false, 91125944062479681⟩), (true, ⟨false, 86063391614564143⟩), (true, ⟨false, 83532115390606374⟩), (true, ⟨false, 83215705862611653⟩), (true, ⟨false, 83057501098614292⟩), (true, ⟨false, 82978398716615612⟩)], [(false, ⟨false, 118416695609669692⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 7554944], [0, 0, 0, 6895395], [0, 0, 0, 6235846], [0, 0, 0, 5576296], [0, 0, 0, 4916747]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [401249, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 143633678625918600⟩), (false, ⟨false, 123402920532657828⟩), (false, ⟨false, 120874075771000231⟩), (false, ⟨false, 119609653390171433⟩), (false, ⟨false, 119451600592567833⟩), (true, ⟨false, 121384548559564631⟩), (true, ⟨false, 101153790466303859⟩), (true, ⟨false, 91038411419673473⟩), (true, ⟨false, 85980721896358280⟩), (true, ⟨false, 84716299515529481⟩), (true, ⟨false, 84084088325115082⟩), (true, ⟨false, 83926035527511482⟩), (true, ⟨false, 83847009128709682⟩), (true, ⟨false, 83807495929308782⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 7514057], [0, 0, 0, 6861271], [0, 0, 0, 6208485], [0, 0, 0, 5555699], [0, 0, 0, 4902913]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [392203, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))) .leafJointInward)

private theorem ok_bn_p35_100 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_100 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_101 : SlimCountTreeJ := .split 0 t_bn_p35_99 t_bn_p35_100

private theorem ok_bn_p35_101 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_101 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_12_eq pc_bn_p35_13_eq ok_bn_p35_99 ok_bn_p35_100

private def t_bn_p35_102 : SlimCountTreeJ := .split 1 t_bn_p35_98 t_bn_p35_101

private theorem ok_bn_p35_102 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_102 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_98 ok_bn_p35_101

private def t_bn_p35_103 : SlimCountTreeJ := .split 3 t_bn_p35_91 t_bn_p35_102

private theorem ok_bn_p35_103 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_103 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_91 ok_bn_p35_102

private def t_bn_p35_104 : SlimCountTreeJ := .split 1 t_bn_p35_62 t_bn_p35_103

private theorem ok_bn_p35_104 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_104 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_62 ok_bn_p35_103

private def t_bn_p35_105 : SlimCountTreeJ := .split 3 t_bn_p35_19 t_bn_p35_104

private theorem ok_bn_p35_105 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_105 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_19 ok_bn_p35_104

private def t_bn_p35_106 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 .leafJointInward .leafJointInward))) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p35_106 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_106 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_107 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_107 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_107 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_108 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p35_108 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_108 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_109 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 107195003794858065⟩), (false, ⟨false, 98502955792432113⟩), (false, ⟨false, 94156931791219137⟩), (false, ⟨false, 91983919790612649⟩), (false, ⟨false, 91440666790461027⟩), (false, ⟨false, 91169040290385216⟩), (true, ⟨false, 69536384019407611⟩), (true, ⟨false, 52152288014555708⟩), (true, ⟨false, 43460240012129756⟩), (true, ⟨false, 41287228011523268⟩), (true, ⟨false, 40200722011220024⟩), (true, ⟨false, 39929095511144213⟩), (true, ⟨false, 39793282261106307⟩), (true, ⟨false, 39759328948596830⟩)], [(false, ⟨false, 91142912155368158⟩)], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 107327444215982594⟩), (false, ⟨false, 98651951266197208⟩), (false, ⟨false, 94314204791304515⟩), (false, ⟨false, 92145331553858169⟩), (false, ⟨false, 92077554265187970⟩), (true, ⟨false, 69403943598283082⟩), (true, ⟨false, 52052957698712311⟩), (true, ⟨false, 43377464748926926⟩), (true, ⟨false, 41208591511480579⟩), (true, ⟨false, 40666373202118992⟩), (true, ⟨false, 40395264047438199⟩), (true, ⟨false, 40361375403103099⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18390976], [0, 0, 0, 17738189], [0, 0, 0, 17085403], [0, 0, 0, 16432617], [0, 0, 0, 15779831]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p35_109 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_109 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_110 : SlimCountTreeJ := .split 3 t_bn_p35_108 t_bn_p35_109

private theorem ok_bn_p35_110 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_110 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_108 ok_bn_p35_109

private def t_bn_p35_111 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_111 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_111 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_112 : SlimCountTreeJ := .split 2 t_bn_p35_110 t_bn_p35_111

private theorem ok_bn_p35_112 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_112 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_110 ok_bn_p35_111

private def t_bn_p35_113 : SlimCountTreeJ := .split 0 t_bn_p35_107 t_bn_p35_112

private theorem ok_bn_p35_113 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_113 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_12_eq pc_bn_p35_13_eq ok_bn_p35_107 ok_bn_p35_112

private def t_bn_p35_114 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_114 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨732165, 4000000⟩, lamU := ⟨878598, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_114 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_115 : SlimCountTreeJ := .split 1 t_bn_p35_113 t_bn_p35_114

private theorem ok_bn_p35_115 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_115 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨732165, 4000000⟩, lamU := ⟨878598, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_113 ok_bn_p35_114

private def t_bn_p35_116 : SlimCountTreeJ := .split 3 t_bn_p35_106 t_bn_p35_115

private theorem ok_bn_p35_116 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_116 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_106 ok_bn_p35_115

private def t_bn_p35_117 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_117 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 2000000⟩, lamU := ⟨585732, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_117 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_118 : SlimCountTreeJ := .split 1 t_bn_p35_116 t_bn_p35_117

private theorem ok_bn_p35_118 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_118 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 2000000⟩, lamU := ⟨585732, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_116 ok_bn_p35_117

private def t_bn_p35_119 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_119 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_119 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_120 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 107195003794858065⟩), (false, ⟨false, 98502955792432113⟩), (false, ⟨false, 94156931791219137⟩), (false, ⟨false, 91983919790612649⟩), (false, ⟨false, 91440666790461027⟩), (false, ⟨false, 91169040290385216⟩), (true, ⟨false, 69536384019407611⟩), (true, ⟨false, 52152288014555708⟩), (true, ⟨false, 43460240012129756⟩), (true, ⟨false, 41287228011523268⟩), (true, ⟨false, 40200722011220024⟩), (true, ⟨false, 39929095511144213⟩), (true, ⟨false, 39793282261106307⟩), (true, ⟨false, 39759328948596830⟩)], [(false, ⟨false, 91142912155368158⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 107327444215982594⟩), (false, ⟨false, 98651951266197208⟩), (false, ⟨false, 94314204791304515⟩), (false, ⟨false, 92145331553858169⟩), (false, ⟨false, 92077554265187970⟩), (true, ⟨false, 69403943598283082⟩), (true, ⟨false, 52052957698712311⟩), (true, ⟨false, 43377464748926926⟩), (true, ⟨false, 41208591511480579⟩), (true, ⟨false, 40666373202118992⟩), (true, ⟨false, 40395264047438199⟩), (true, ⟨false, 40361375403103099⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12357115], [0, 0, 0, 11697566], [0, 0, 0, 11038017], [0, 0, 0, 10378467], [0, 0, 0, 9718918]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 107327444215982594⟩), (false, ⟨false, 98651951266197208⟩), (false, ⟨false, 94314204791304515⟩), (false, ⟨false, 92145331553858169⟩), (false, ⟨false, 92077554265187970⟩), (true, ⟨false, 69403943598283082⟩), (true, ⟨false, 52052957698712311⟩), (true, ⟨false, 43377464748926926⟩), (true, ⟨false, 41208591511480579⟩), (true, ⟨false, 40666373202118992⟩), (true, ⟨false, 40395264047438199⟩), (true, ⟨false, 40361375403103099⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)))

private theorem ok_bn_p35_120 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_120 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_121 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_121 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_121 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_122 : SlimCountTreeJ := .split 2 t_bn_p35_120 t_bn_p35_121

private theorem ok_bn_p35_122 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_122 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_120 ok_bn_p35_121

private def t_bn_p35_123 : SlimCountTreeJ := .split 0 t_bn_p35_119 t_bn_p35_122

private theorem ok_bn_p35_123 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_123 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_12_eq pc_bn_p35_13_eq ok_bn_p35_119 ok_bn_p35_122

private def t_bn_p35_124 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_124 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨732165, 4000000⟩, lamU := ⟨878598, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_124 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_125 : SlimCountTreeJ := .split 1 t_bn_p35_123 t_bn_p35_124

private theorem ok_bn_p35_125 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_125 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨732165, 4000000⟩, lamU := ⟨878598, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_123 ok_bn_p35_124

private def t_bn_p35_126 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_126 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_126 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_127 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13386478], [0, 0, 0, 12478039], [0, 0, 0, 11569600], [0, 0, 0, 10661161], [0, 0, 0, 9752722]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13313169], [0, 0, 0, 12414046], [0, 0, 0, 11514923], [0, 0, 0, 10615799], [0, 0, 0, 9716676]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9752722], [0, 0, 0, 8844283], [0, 0, 0, 7935844], [0, 0, 0, 7027405], [0, 0, 0, 6118966]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [105302, 0, 0, 0], [1110759, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9716676], [0, 0, 0, 8817553], [0, 0, 0, 7918429], [0, 0, 0, 7019306], [0, 0, 0, 6120183]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [100302, 0, 0, 0], [1106339, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)))

private theorem ok_bn_p35_127 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_127 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_128 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_128 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_128 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_129 : SlimCountTreeJ := .split 2 t_bn_p35_127 t_bn_p35_128

private theorem ok_bn_p35_129 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_129 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_127 ok_bn_p35_128

private def t_bn_p35_130 : SlimCountTreeJ := .split 0 t_bn_p35_126 t_bn_p35_129

private theorem ok_bn_p35_130 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_130 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_12_eq pc_bn_p35_13_eq ok_bn_p35_126 ok_bn_p35_129

private def t_bn_p35_131 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_131 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨732165, 4000000⟩, lamU := ⟨878598, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_131 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_132 : SlimCountTreeJ := .split 1 t_bn_p35_130 t_bn_p35_131

private theorem ok_bn_p35_132 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_132 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨732165, 4000000⟩, lamU := ⟨878598, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_130 ok_bn_p35_131

private def t_bn_p35_133 : SlimCountTreeJ := .split 3 t_bn_p35_125 t_bn_p35_132

private theorem ok_bn_p35_133 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_133 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_125 ok_bn_p35_132

private def t_bn_p35_134 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_134 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 2000000⟩, lamU := ⟨585732, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_134 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_135 : SlimCountTreeJ := .split 1 t_bn_p35_133 t_bn_p35_134

private theorem ok_bn_p35_135 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_135 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 2000000⟩, lamU := ⟨585732, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_133 ok_bn_p35_134

private def t_bn_p35_136 : SlimCountTreeJ := .split 3 t_bn_p35_118 t_bn_p35_135

private theorem ok_bn_p35_136 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_136 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_118 ok_bn_p35_135

private def t_bn_p35_137 : SlimCountTreeJ := .split 1 t_bn_p35_105 t_bn_p35_136

private theorem ok_bn_p35_137 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_137 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_105 ok_bn_p35_136

private def t_bn_p35_138 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 147066116124780906⟩), (false, ⟨false, 140938361286248368⟩), (false, ⟨false, 140172391931431800⟩), (false, ⟨false, 139789407254023516⟩), (false, ⟨false, 139597914915319374⟩), (false, ⟨false, 139502168745967303⟩), (false, ⟨false, 139454295661291268⟩), (true, ⟨false, 176731382849746063⟩), (true, ⟨false, 147276152374788386⟩), (true, ⟨false, 139912344756048966⟩), (true, ⟨false, 139452106779877752⟩)], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4612511], [0, 0, 0, 5033135], [0, 0, 0, 6035769], [0, 0, 0, 7038404], [0, 0, 0, 8041039]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 148710326762243783⟩), (false, ⟨false, 142514063147150292⟩), (false, ⟨false, 140964997243376919⟩), (false, ⟨false, 140190464291490232⟩), (true, ⟨false, 176731382849746063⟩), (true, ⟨false, 147276152374788386⟩), (true, ⟨false, 143594248565418676⟩), (true, ⟨false, 141753296660733821⟩), (true, ⟨false, 140832820708391393⟩), (true, ⟨false, 140372582732220179⟩), (true, ⟨false, 140257523238177375⟩), (true, ⟨false, 140199993491155973⟩)], [(true, ⟨false, 140165764977120046⟩)], .fast⟩, [], [8], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4642735], [0, 0, 0, 4927279], [0, 0, 0, 5931359], [0, 0, 0, 6935438], [0, 0, 0, 7939517]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_bn_p35_138 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_138 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_139 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 6745131], [0, 0, 0, 7199890], [0, 0, 0, 8619918], [0, 0, 0, 10039946], [0, 0, 0, 11459974]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3566476], [0, 0, 0, 3727344], [0, 0, 0, 4455282], [0, 0, 0, 5183220], [0, 0, 0, 5911158]⟩) (.active ⟨[0, 0, 0, 28422], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4789541], [0, 0, 0, 4977665], [0, 0, 0, 5981744], [0, 0, 0, 6985824], [0, 0, 0, 7989903]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 2921386], [0, 0, 0, 2928715], [0, 0, 0, 2273647], [0, 0, 0, 1618578], [0, 0, 0, 963510]⟩) (.active ⟨[0, 0, 0, 641071], [0, 0, 0, 633741], [0, 0, 0, 1288810], [0, 0, 0, 1943878], [0, 0, 0, 2598947]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p35_139 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_139 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_140 : SlimCountTreeJ := .split 1 t_bn_p35_138 t_bn_p35_139

private theorem ok_bn_p35_140 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_140 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨146433, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 4000000⟩, lamU := ⟨292866, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_138 ok_bn_p35_139

private def t_bn_p35_141 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p35_141 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_141 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_142 : SlimCountTreeJ := .split 3 t_bn_p35_140 t_bn_p35_141

private theorem ok_bn_p35_142 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_142 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_140 ok_bn_p35_141

private def t_bn_p35_143 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 169092134917597993⟩), (false, ⟨false, 157014125280626708⟩), (false, ⟨false, 150975120462141065⟩), (false, ⟨false, 147955618052898244⟩), (false, ⟨false, 147200742450587538⟩), (false, ⟨false, 146823304649432185⟩), (false, ⟨false, 146634585748854509⟩), (false, ⟨false, 146540226298565671⟩), (false, ⟨false, 146493046573421252⟩), (true, ⟨false, 154639961855222660⟩), (true, ⟨false, 148196630111255049⟩), (true, ⟨false, 146585797175263146⟩), (true, ⟨false, 146485120116763652⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 4229042], [0, 0, 0, 4236075], [0, 0, 0, 4964013], [0, 0, 0, 5691951], [0, 0, 0, 6419889]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 0 (.slim (.leaf ⟨⟨[(false, ⟨false, 166026446181235125⟩), (false, ⟨false, 154208836931946407⟩), (false, ⟨false, 148300032307302048⟩), (false, ⟨false, 146822831151140958⟩), (false, ⟨false, 146084230573060413⟩), (false, ⟨false, 145714930284020141⟩), (false, ⟨false, 145622605211760073⟩), (true, ⟨false, 148682169088197001⟩), (true, ⟨false, 145584623898859563⟩), (true, ⟨false, 144810237601525203⟩), (true, ⟨false, 144616641027191613⟩), (true, ⟨false, 144519842740024818⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 3173103], [0, 0, 0, 3169594], [0, 0, 0, 3711197], [0, 0, 0, 4252801], [0, 0, 0, 4794405]⟩) (.active ⟨[0, 0, 0, 369239], [0, 0, 0, 372748], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5394912], [0, 0, 0, 5208742], [0, 0, 0, 6213316], [0, 0, 0, 7217890], [0, 0, 0, 8222464]⟩) (.active ⟨[678129, 0, 0, 0], [951268, 0, 0, 0], [33662, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3386979], [0, 0, 0, 3797966], [0, 0, 0, 4208954], [0, 0, 0, 4619941], [0, 0, 0, 5030929]⟩) (.active ⟨[0, 0, 0, 155363], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 168176259488126141⟩), (false, ⟨false, 156163669524688559⟩), (false, ⟨false, 150157374542969768⟩), (false, ⟨false, 148655800797540070⟩), (false, ⟨false, 147905013924825221⟩), (false, ⟨false, 147717317206646509⟩), (true, ⟨false, 149117106606591809⟩), (true, ⟨false, 148340455009682476⟩), (true, ⟨false, 147952129211227810⟩), (true, ⟨false, 147757966312000477⟩), (true, ⟨false, 147709425587193643⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 890262], [0, 0, 0, 514411], [0, 0, 0, 138559], [0, 0, 0, 0], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 2635776], [0, 0, 0, 3011627], [0, 0, 0, 3387478], [0, 0, 0, 3763330], [0, 0, 0, 4139181]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p35_143 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_143 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_144 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 (.slim (.leaf ⟨⟨[(false, ⟨false, 171018292583892577⟩), (false, ⟨false, 158802700256471678⟩), (false, ⟨false, 152694904092761229⟩), (false, ⟨false, 149641006010906004⟩), (false, ⟨false, 148114056969978392⟩), (false, ⟨false, 147350582449514586⟩), (false, ⟨false, 147255148134456610⟩), (false, ⟨false, 147207430976927622⟩), (true, ⟨false, 154639961855222660⟩), (true, ⟨false, 148196630111255049⟩), (true, ⟨false, 147391213643259097⟩), (true, ⟨false, 147189859526260109⟩)], [(false, ⟨false, 147171491662724270⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 4210630], [0, 0, 0, 3551081], [0, 0, 0, 2891532], [0, 0, 0, 2231982], [0, 0, 0, 1572433]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 652497], [0, 0, 0, 1312047], [0, 0, 0, 1971596]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5404423], [0, 0, 0, 5156515], [0, 0, 0, 6161972], [0, 0, 0, 7167429], [0, 0, 0, 8172886]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5411303], [0, 0, 0, 5102209], [0, 0, 0, 6108246], [0, 0, 0, 7114282], [0, 0, 0, 8120319]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 170404059906781593⟩), (false, ⟨false, 158232341342011479⟩), (false, ⟨false, 152146482059626422⟩), (false, ⟨false, 149103552418433893⟩), (false, ⟨false, 149008460867146626⟩), (false, ⟨false, 148960915091502993⟩), (true, ⟨false, 149117106606591809⟩), (true, ⟨false, 149020025156978142⟩), (true, ⟨false, 148971484432171308⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 900250], [0, 0, 0, 528153], [0, 0, 0, 156057], [0, 0, 0, 0], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 2609884], [0, 0, 0, 2981980], [0, 0, 0, 3354077], [0, 0, 0, 3726173], [0, 0, 0, 4098270]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 172637332383449003⟩), (false, ⟨false, 160306094356059788⟩), (false, ⟨false, 154140475342365181⟩), (false, ⟨false, 151057665835517877⟩), (false, ⟨false, 150286963458806051⟩), (false, ⟨false, 150190625661717072⟩), (true, ⟨false, 173969957707690444⟩), (true, ⟨false, 161543532157141126⟩), (true, ⟨false, 155330319381866467⟩), (true, ⟨false, 152223712994229138⟩), (true, ⟨false, 150670409800410473⟩), (true, ⟨false, 150282084001955807⟩), (true, ⟨false, 150185002552342140⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 909758], [0, 0, 0, 541477], [0, 0, 0, 173196], [0, 0, 0, 0], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 2584864], [0, 0, 0, 2953145], [0, 0, 0, 3321426], [0, 0, 0, 3689707], [0, 0, 0, 4057988]⟩))⟩, [], [4, 6], 5, true⟩)))))

private theorem ok_bn_p35_144 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_144 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_145 : SlimCountTreeJ := .split 0 t_bn_p35_143 t_bn_p35_144

private theorem ok_bn_p35_145 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_145 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_12_eq pc_bn_p35_13_eq ok_bn_p35_143 ok_bn_p35_144

private def t_bn_p35_146 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4065827], [0, 0, 0, 3840073], [0, 0, 0, 4568011], [0, 0, 0, 5295948], [0, 0, 0, 6023886]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5909455], [0, 0, 0, 5401884], [0, 0, 0, 6406458], [0, 0, 0, 7411033], [0, 0, 0, 8415607]⟩) (.active ⟨[937962, 0, 0, 0], [1942536, 0, 0, 0], [2947110, 0, 0, 0], [3951684, 0, 0, 0], [4956258, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3398483], [0, 0, 0, 3809163], [0, 0, 0, 4219842], [0, 0, 0, 4630521], [0, 0, 0, 5041200]⟩) (.active ⟨[0, 0, 0, 93944], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupled 14 ⟨[1311316, 0, 0], [1467849, 0, 0], [1624381, 0, 0], [1780914, 0, 0], [1937446, 0, 0]⟩)⟩, [], [6], 4, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p35_146 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_146 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_147 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3029688], [0, 0, 0, 2835883], [0, 0, 0, 3377861], [0, 0, 0, 3919838], [0, 0, 0, 4461815]⟩) (.active ⟨[0, 0, 0, 431820], [0, 0, 0, 625624], [0, 0, 0, 83647], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4294552], [0, 0, 0, 3909815], [0, 0, 0, 4639802], [0, 0, 0, 5369788], [0, 0, 0, 6099775]⟩) (.active ⟨[0, 0, 0, 0], [465873, 0, 0, 0], [1195860, 0, 0, 0], [1925846, 0, 0, 0], [2655833, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4296724], [0, 0, 0, 3896269], [0, 0, 0, 4626677], [0, 0, 0, 5357084], [0, 0, 0, 6087492]⟩) (.active ⟨[0, 0, 0, 0], [215025, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 148343237428164074⟩), (false, ⟨false, 126785355236938805⟩), (false, ⟨false, 124090619963035646⟩), (false, ⟨false, 123753778053797751⟩), (true, ⟨false, 129347293147351613⟩), (true, ⟨false, 107789410956126344⟩), (true, ⟨false, 97010469860513709⟩), (true, ⟨false, 94315734586610550⟩), (true, ⟨false, 92968366949658971⟩), (true, ⟨false, 92294683131183181⟩), (true, ⟨false, 92252577892528444⟩)], [(false, ⟨false, 123728202410786768⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 3772355], [0, 0, 0, 4183626], [0, 0, 0, 4594897], [0, 0, 0, 5006168], [0, 0, 0, 5417439]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6099775], [0, 0, 0, 6829762], [0, 0, 0, 7559748], [0, 0, 0, 8289735], [0, 0, 0, 9019722]⟩) (.active ⟨[2655833, 0, 0, 0], [3385820, 0, 0, 0], [4115807, 0, 0, 0], [4845793, 0, 0, 0], [5575780, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6087492], [0, 0, 0, 6817900], [0, 0, 0, 7548308], [0, 0, 0, 8278716], [0, 0, 0, 9009123]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p35_147 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_147 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_148 : SlimCountTreeJ := .split 0 t_bn_p35_146 t_bn_p35_147

private theorem ok_bn_p35_148 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_148 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_12_eq pc_bn_p35_13_eq ok_bn_p35_146 ok_bn_p35_147

private def t_bn_p35_149 : SlimCountTreeJ := .split 1 t_bn_p35_145 t_bn_p35_148

private theorem ok_bn_p35_149 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_149 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 4000000⟩, lamU := ⟨439299, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 4000000⟩, lamU := ⟨585732, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_145 ok_bn_p35_148

private def t_bn_p35_150 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6643345], [0, 0, 0, 7184543], [0, 0, 0, 7725740], [0, 0, 0, 8266937], [0, 0, 0, 8808134]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 3939259], [0, 0, 0, 4256499], [0, 0, 0, 4573739], [0, 0, 0, 4890979], [0, 0, 0, 5208219]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5030863], [0, 0, 0, 5442134], [0, 0, 0, 5853405], [0, 0, 0, 6264676], [0, 0, 0, 6675946]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 143580134651363624⟩), (false, ⟨false, 123322604570825364⟩), (false, ⟨false, 120790413310758081⟩), (false, ⟨false, 120473889403249670⟩), (false, ⟨false, 120315627449495465⟩), (true, ⟨false, 121545180483229559⟩), (true, ⟨false, 101287650402691299⟩), (true, ⟨false, 91158885362422169⟩), (true, ⟨false, 86094502842287604⟩), (true, ⟨false, 84828407212253962⟩), (true, ⟨false, 84749276235376859⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4212501], [0, 0, 0, 4530198], [0, 0, 0, 4847895], [0, 0, 0, 5165592], [0, 0, 0, 5483289]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)))

private theorem ok_bn_p35_150 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_150 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_151 : SlimCountTreeJ := .split 3 t_bn_p35_149 t_bn_p35_150

private theorem ok_bn_p35_151 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_151 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_149 ok_bn_p35_150

private def t_bn_p35_152 : SlimCountTreeJ := .split 1 t_bn_p35_142 t_bn_p35_151

private theorem ok_bn_p35_152 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_152 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_142 ok_bn_p35_151

private def t_bn_p35_153 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p35_153 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_153 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_154 : SlimCountTreeJ := .split 3 t_bn_p35_152 t_bn_p35_153

private theorem ok_bn_p35_154 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_154 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_152 ok_bn_p35_153

private def t_bn_p35_155 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_155 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_12 spec_bn_p35 4
      { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_155 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_156 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3302866], [0, 0, 0, 2983789], [0, 0, 0, 3526509], [0, 0, 0, 4069230], [0, 0, 0, 4611950]⟩) (.active ⟨[0, 0, 0, 108755], [0, 0, 0, 427832], [114888, 0, 0, 0], [657608, 0, 0, 0], [1200329, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 107327444215982594⟩), (false, ⟨false, 98651951266197208⟩), (false, ⟨false, 94314204791304515⟩), (false, ⟨false, 92145331553858169⟩), (false, ⟨false, 92077554265187970⟩), (true, ⟨false, 69403943598283082⟩), (true, ⟨false, 52052957698712311⟩), (true, ⟨false, 43377464748926926⟩), (true, ⟨false, 41208591511480579⟩), (true, ⟨false, 40666373202118992⟩), (true, ⟨false, 40395264047438199⟩), (true, ⟨false, 40361375403103099⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 3966582], [0, 0, 0, 3611691], [0, 0, 0, 4154725], [0, 0, 0, 4697758], [0, 0, 0, 5240792]⟩) (.active ⟨[0, 0, 0, 0], [214863, 0, 0, 0], [757897, 0, 0, 0], [1300930, 0, 0, 0], [1843964, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4611950], [0, 0, 0, 5154671], [0, 0, 0, 5697391], [0, 0, 0, 6240112], [0, 0, 0, 6782832]⟩) (.active ⟨[1200329, 0, 0, 0], [1743049, 0, 0, 0], [2285770, 0, 0, 0], [2828490, 0, 0, 0], [3371211, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4602832], [0, 0, 0, 5145865], [0, 0, 0, 5688899], [0, 0, 0, 6231932], [0, 0, 0, 6774966]⟩) (.active ⟨[1206004, 0, 0, 0], [1749037, 0, 0, 0], [2292071, 0, 0, 0], [2835104, 0, 0, 0], [3378138, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)))

private theorem ok_bn_p35_156 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_156 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_157 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_157 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_157 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_158 : SlimCountTreeJ := .split 2 t_bn_p35_156 t_bn_p35_157

private theorem ok_bn_p35_158 :
    checkJointSubtreeFast sqN_bn_p35 pc_bn_p35_13 spec_bn_p35 4
      { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_158 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_156 ok_bn_p35_157

private def t_bn_p35_159 : SlimCountTreeJ := .split 0 t_bn_p35_155 t_bn_p35_158

private theorem ok_bn_p35_159 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_159 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨70, 200⟩, pU := ⟨71, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨71, 200⟩, pU := ⟨72, 200⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p35_12_eq pc_bn_p35_13_eq ok_bn_p35_155 ok_bn_p35_158

private def t_bn_p35_160 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_160 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨732165, 4000000⟩, lamU := ⟨878598, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_160 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_161 : SlimCountTreeJ := .split 1 t_bn_p35_159 t_bn_p35_160

private theorem ok_bn_p35_161 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_161 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨585732, 4000000⟩, lamU := ⟨732165, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨732165, 4000000⟩, lamU := ⟨878598, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_159 ok_bn_p35_160

private def t_bn_p35_162 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 2 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupled 16 ⟨[1147764, 0, 0], [1239601, 0, 0], [1331438, 0, 0], [1423275, 0, 0], [1515112, 0, 0]⟩)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6774966], [0, 0, 0, 7317999], [0, 0, 0, 7861033], [0, 0, 0, 8404066], [0, 0, 0, 8947100]⟩) (.active ⟨[3378138, 0, 0, 0], [3921171, 0, 0, 0], [4464205, 0, 0, 0], [5007238, 0, 0, 0], [5550272, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 0 .leafJointInward .leafJointInward))) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p35_162 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_162 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_163 : SlimCountTreeJ := .split 3 t_bn_p35_161 t_bn_p35_162

private theorem ok_bn_p35_163 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_163 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_161 ok_bn_p35_162

private def t_bn_p35_164 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_164 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 2000000⟩, lamU := ⟨585732, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_164 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_165 : SlimCountTreeJ := .split 1 t_bn_p35_163 t_bn_p35_164

private theorem ok_bn_p35_165 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_165 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 2000000⟩, lamU := ⟨585732, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_163 ok_bn_p35_164

private def t_bn_p35_166 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p35_166 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_166 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_167 : SlimCountTreeJ := .split 3 t_bn_p35_165 t_bn_p35_166

private theorem ok_bn_p35_167 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_167 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_165 ok_bn_p35_166

private def t_bn_p35_168 : SlimCountTreeJ := .split 1 t_bn_p35_154 t_bn_p35_167

private theorem ok_bn_p35_168 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_168 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_154 ok_bn_p35_167

private def t_bn_p35_169 : SlimCountTreeJ := .split 3 t_bn_p35_137 t_bn_p35_168

private theorem ok_bn_p35_169 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_169 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_137 ok_bn_p35_168

private def t_bn_p35_170 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_170 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 500000⟩, lamU := ⟨292866, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_170 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_171 : SlimCountTreeJ := .split 1 t_bn_p35_169 t_bn_p35_170

private theorem ok_bn_p35_171 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 4
      spec_bn_p35.rootBoxShift t_bn_p35_171 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 500000⟩, lamU := ⟨292866, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_169 ok_bn_p35_170

private def t_bn_p35_172 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p35_172 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_172 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_173 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward))) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward))))

private theorem ok_bn_p35_173 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_173 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_174 : SlimCountTreeJ := .split 1 t_bn_p35_172 t_bn_p35_173

private theorem ok_bn_p35_174 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_174 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_172 ok_bn_p35_173

private def t_bn_p35_175 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 149806955527776188⟩), (false, ⟨false, 148246466407695186⟩), (false, ⟨false, 147466221847654685⟩), (false, ⟨false, 147271160707644559⟩), (false, ⟨false, 147173630137639496⟩), (true, ⟨false, 165685672352484362⟩), (true, ⟨false, 151878532989777331⟩), (true, ⟨false, 148426748149100573⟩), (true, ⟨false, 147563801938931383⟩), (true, ⟨false, 147348065386389085⟩), (true, ⟨false, 147240197110117936⟩), (true, ⟨false, 147186262971982362⟩)], [(false, ⟨false, 147137699075594173⟩), (true, ⟨false, 147150328825748967⟩)], (.coupledZero 13)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 5, true⟩)))

private theorem ok_bn_p35_175 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_175 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_176 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p35_176 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_176 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_177 : SlimCountTreeJ := .split 1 t_bn_p35_175 t_bn_p35_176

private theorem ok_bn_p35_177 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_177 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨146433, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 2000000⟩, lamU := ⟨292866, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_175 ok_bn_p35_176

private def t_bn_p35_178 : SlimCountTreeJ := .split 3 t_bn_p35_174 t_bn_p35_177

private theorem ok_bn_p35_178 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_178 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_174 ok_bn_p35_177

private def t_bn_p35_179 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 .leafJointInward .leafJointInward))) .leafJointInward)) .leafJointInward))

private theorem ok_bn_p35_179 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_179 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_180 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_180 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 2000000⟩, lamU := ⟨585732, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_180 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_181 : SlimCountTreeJ := .split 1 t_bn_p35_179 t_bn_p35_180

private theorem ok_bn_p35_181 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_181 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨292866, 2000000⟩, lamU := ⟨439299, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨439299, 2000000⟩, lamU := ⟨585732, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_179 ok_bn_p35_180

private def t_bn_p35_182 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 138773245694257684⟩), (false, ⟨false, 119794174634253688⟩), (false, ⟨false, 118607982693003438⟩), (true, ⟨false, 113874426360023976⟩), (true, ⟨false, 94895355300019980⟩), (true, ⟨false, 85405819770017982⟩), (true, ⟨false, 80661052005016983⟩), (true, ⟨false, 79474860063766733⟩), (true, ⟨false, 79400723067438592⟩)], [], (.coupledZero 15)⟩, [], [4, 6], 4, true⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩))) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p35_182 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_182 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_183 : SlimCountTreeJ := .split 3 t_bn_p35_181 t_bn_p35_182

private theorem ok_bn_p35_183 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_183 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_181 ok_bn_p35_182

private def t_bn_p35_184 : SlimCountTreeJ := .split 1 t_bn_p35_178 t_bn_p35_183

private theorem ok_bn_p35_184 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_184 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨146433, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 1000000⟩, lamU := ⟨292866, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_178 ok_bn_p35_183

private def t_bn_p35_185 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 3 (.split 1 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))

private theorem ok_bn_p35_185 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_185 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_186 : SlimCountTreeJ := .split 3 t_bn_p35_184 t_bn_p35_185

private theorem ok_bn_p35_186 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_186 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_184 ok_bn_p35_185

private def t_bn_p35_187 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p35_187 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 500000⟩, lamU := ⟨292866, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ } t_bn_p35_187 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_188 : SlimCountTreeJ := .split 1 t_bn_p35_186 t_bn_p35_187

private theorem ok_bn_p35_188 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 5
      spec_bn_p35.rootBoxShift t_bn_p35_188 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨146433, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ }) (rBox := { pL := ⟨35, 100⟩, pU := ⟨36, 100⟩, lamL := ⟨146433, 500000⟩, lamU := ⟨292866, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨204387, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p35_186 ok_bn_p35_187

private def t_bn_p35_189 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_189 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 6
      spec_bn_p35.rootBoxShift t_bn_p35_189 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_190 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_190 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 7
      spec_bn_p35.rootBoxShift t_bn_p35_190 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_191 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_191 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 8
      spec_bn_p35.rootBoxShift t_bn_p35_191 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_192 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_192 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 9
      spec_bn_p35.rootBoxShift t_bn_p35_192 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_193 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_193 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 10
      spec_bn_p35.rootBoxShift t_bn_p35_193 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_194 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_194 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 11
      spec_bn_p35.rootBoxShift t_bn_p35_194 = true := by
  prawitz_kernel_rfl

private def t_bn_p35_195 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p35_195 :
    checkJointSubtreeFast sqN_bn_p35 rc0_bn_p35 spec_bn_p35 12
      spec_bn_p35.rootBoxShift t_bn_p35_195 = true := by
  prawitz_kernel_rfl

private def roots_bn_p35 : List SlimCountTreeJ :=
  [t_bn_p35_1, t_bn_p35_2, t_bn_p35_3, t_bn_p35_8, t_bn_p35_171, t_bn_p35_188, t_bn_p35_189, t_bn_p35_190, t_bn_p35_191, t_bn_p35_192, t_bn_p35_193, t_bn_p35_194, t_bn_p35_195]

private theorem roots_bn_p35_ok :
    checkJointCountForestFast spec_bn_p35 roots_bn_p35 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p35_eq rc0_bn_p35_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p35_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p35_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p35_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p35_8
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p35_171
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p35_188
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p35_189
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p35_190
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p35_191
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p35_192
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p35_193
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p35_194
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p35_195
    (by decide))))))))))))))

theorem bn_p35_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p35 P H) :
    Real.sqrt (spec_bn_p35.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p35.n H - gaussianCDF (H / Real.sqrt (spec_bn_p35.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p35_ok

end BerryEsseen.Data.Finite12To14.N12

end
