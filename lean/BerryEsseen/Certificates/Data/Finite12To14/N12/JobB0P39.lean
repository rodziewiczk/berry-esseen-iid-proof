module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p39 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨39, 100⟩, pU := ⟨40, 100⟩,
    lamMax := ⟨192179, 500000⟩, d0 := ⟨4517, 31250⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨212151, 500000⟩, outer1 := ⟨103933, 200000⟩,
    hMinus := ⟨1726051, 1000000⟩, hPlus := ⟨400873, 250000⟩,
    dCap := ⟨139423, 125000⟩,
    bCharge := ⟨3991, 500000⟩, gCharge := ⟨7661377, 1000000⟩, hCharge := ⟨720293, 250000⟩,
    gapA := ⟨96883, 200000⟩, gapB := ⟨27927, 31250⟩,
    quads := [
    { a := ⟨false, 821107, 1000000⟩, fPlus := ⟨false, 7671, 20000⟩, fMinus := ⟨false, 137657, 200000⟩, qBudget := ⟨413203, 1000000⟩ },
    { a := ⟨false, 216213, 250000⟩, fPlus := ⟨false, 7671, 20000⟩, fMinus := ⟨false, 137657, 200000⟩, qBudget := ⟨118443, 250000⟩ },
    { a := ⟨false, 821419, 1000000⟩, fPlus := ⟨false, 383479, 1000000⟩, fMinus := ⟨false, 688531, 1000000⟩, qBudget := ⟨82691, 200000⟩ },
    { a := ⟨false, 86519, 100000⟩, fPlus := ⟨false, 383479, 1000000⟩, fMinus := ⟨false, 688531, 1000000⟩, qBudget := ⟨118509, 250000⟩ },
    { a := ⟨false, 179769, 250000⟩, fPlus := ⟨false, 380833, 1000000⟩, fMinus := ⟨false, 697841, 1000000⟩, qBudget := ⟨211483, 500000⟩ },
    { a := ⟨false, 151671, 200000⟩, fPlus := ⟨false, 380833, 1000000⟩, fMinus := ⟨false, 697841, 1000000⟩, qBudget := ⟨242001, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 111891, 1000000⟩, ⟨false, 253257, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p39 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_b0_p39_eq :
    sqN_b0_p39 = sqrtCheckedF (DInterval.ofNat spec_b0_p39.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p39 : ProbSlabCache :=
  { n := 12, pL := ⟨39, 100⟩, pU := ⟨40, 100⟩,
    massTbl := [(⟨false, 2509659166022726⟩, ⟨false, 3060256013198815⟩), (⟨false, 20077273328181804⟩, ⟨false, 23478685478312220⟩), (⟨false, 73616668869999948⟩, ⟨false, 82560295657343790⟩), (⟨false, 163592597488888700⟩, ⟨false, 175948171073027760⟩), (⟨false, 245388896233332885⟩, ⟨false, 253105770682921365⟩), (⟨false, 258914755583839872⟩, ⟨false, 261748155982222800⟩), (⟨false, 193124940640404696⟩, ⟨false, 203581899097284708⟩), (⟨false, 105834276603875160⟩, ⟨false, 116332513769876976⟩), (⟨false, 42290335938023910⟩, ⟨false, 48471880737449070⟩), (⟨false, 12016926058892040⟩, ⟨false, 14362038737022020⟩), (⟨false, 2304885817853058⟩, ⟨false, 2872407747404448⟩), (⟨false, 267930095070840⟩, ⟨false, 348170636049024⟩), (⟨false, 14274964081643⟩, ⟨false, 19342813113835⟩)],
    cumHiTbl := [⟨false, 3060256013198815⟩, ⟨false, 26538941491511035⟩, ⟨false, 109099237148854825⟩, ⟨false, 285047408221882585⟩, ⟨false, 538153178904803950⟩, ⟨false, 797067934488644614⟩, ⟨false, 990192875129051158⟩, ⟨false, 1096027151732927110⟩, ⟨false, 1138317487670951515⟩, ⟨false, 1150334413729843775⟩, ⟨false, 1152639299547696899⟩, ⟨false, 1152907229642767763⟩, ⟨false, 1152921504606849407⟩],
    cdfMidTbl := [⟨⟨false, 2772453275529134⟩, ⟨false, 2772453275529135⟩⟩, ⟨⟨false, 24493822740005318⟩, ⟨false, 24493822740005343⟩⟩, ⟨⟨false, 102493285816987952⟩, ⟨false, 102493285816988109⟩⟩, ⟨⟨false, 272244183422542492⟩, ⟨false, 272244183422542869⟩⟩, ⟨⟨false, 521609654905082212⟩, ⟨false, 521609654905083084⟩⟩, ⟨⟨false, 782103833379404356⟩, ⟨false, 782103833379406020⟩⟩, ⟨⟨false, 980524330206263740⟩, ⟨false, 980524330206266328⟩⟩, ⟨⟨false, 1091564844369110668⟩, ⟨false, 1091564844369114048⟩⟩, ⟨⟨false, 1136875797978949783⟩, ⟨false, 1136875797978954153⟩⟩, ⟨⟨false, 1150023880018168503⟩, ⟨false, 1150023880018173093⟩⟩, ⟨⟨false, 1152599165508494799⟩, ⟨false, 1152599165508499455⟩⟩, ⟨⟨false, 1152904871825152611⟩, ⟨false, 1152904871825157291⟩⟩, ⟨⟨false, 1152921504606844048⟩, ⟨false, 1152921504606848729⟩⟩] }

private theorem rc0_b0_p39_eq :
    rc0_b0_p39 = buildProbSlabCache spec_b0_p39.n
      spec_b0_p39.rootBoxShift.pL spec_b0_p39.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p39_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_1 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 0
      spec_b0_p39.rootBoxShift t_b0_p39_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_2 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 1
      spec_b0_p39.rootBoxShift t_b0_p39_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_3 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 2
      spec_b0_p39.rootBoxShift t_b0_p39_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_4 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 3
      spec_b0_p39.rootBoxShift t_b0_p39_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_5 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_6 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_b0_p39_6 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_6 = true := by
  prawitz_kernel_rfl

private def pc_b0_p39_7 : ProbSlabCache :=
  { n := 12, pL := ⟨78, 200⟩, pU := ⟨79, 200⟩,
    massTbl := [(⟨false, 2772453275529134⟩, ⟨false, 3060256013198815⟩), (⟨false, 21721369464476184⟩, ⟨false, 23478685478312220⟩), (⟨false, 77999463076982634⟩, ⟨false, 82560295657343790⟩), (⟨false, 169750897605554540⟩, ⟨false, 175948171073027760⟩), (⟨false, 249365471482539720⟩, ⟨false, 253105770682921365⟩), (⟨false, 258914755583839872⟩, ⟨false, 260494178474322936⟩), (⟨false, 193124940640404696⟩, ⟨false, 198420496826860308⟩), (⟨false, 105834276603875160⟩, ⟨false, 111040514162847720⟩), (⟨false, 42290335938023910⟩, ⟨false, 45310953609840105⟩), (⟨false, 12016926058892040⟩, ⟨false, 13148082039218940⟩), (⟨false, 2304885817853058⟩, ⟨false, 2575285490326362⟩), (⟨false, 267930095070840⟩, ⟨false, 305706316657836⟩), (⟨false, 14274964081643⟩, ⟨false, 16632781691438⟩)],
    cumHiTbl := [⟨false, 3060256013198815⟩, ⟨false, 26538941491511035⟩, ⟨false, 109099237148854825⟩, ⟨false, 285047408221882585⟩, ⟨false, 538153178904803950⟩, ⟨false, 797067934488644614⟩, ⟨false, 990192875129051158⟩, ⟨false, 1096027151732927110⟩, ⟨false, 1138317487670951515⟩, ⟨false, 1150334413729843775⟩, ⟨false, 1152639299547696899⟩, ⟨false, 1152907229642767763⟩, ⟨false, 1152921504606849407⟩],
    cdfMidTbl := [⟨⟨false, 2913098214905813⟩, ⟨false, 2913098214905815⟩⟩, ⟨⟨false, 25498600424299025⟩, ⟨false, 25498600424299051⟩⟩, ⟨⟨false, 105756136053151013⟩, ⟨false, 105756136053151171⟩⟩, ⟨⟨false, 278601583155068273⟩, ⟨false, 278601583155068651⟩⟩, ⟨⟨false, 529867649775447743⟩, ⟨false, 529867649775448616⟩⟩, ⟨⟨false, 789612653623346015⟩, ⟨false, 789612653623347680⟩⟩, ⟨⟨false, 985401240200054063⟩, ⟨false, 985401240200056652⟩⟩, ⟨⟨false, 1093827371037948647⟩, ⟨false, 1093827371037952028⟩⟩, ⟨⟨false, 1137610556587201247⟩, ⟨false, 1137610556587205123⟩⟩, ⟨⟨false, 1150182957375921107⟩, ⟨false, 1150182957375925423⟩⟩, ⟨⟨false, 1152619830121388993⟩, ⟨false, 1152619830121393441⟩⟩, ⟨⟨false, 1152906092015170097⟩, ⟨false, 1152906092015174581⟩⟩, ⟨⟨false, 1152921504606844869⟩, ⟨false, 1152921504606849354⟩⟩] }

private theorem pc_b0_p39_7_eq :
    pc_b0_p39_7 = buildProbSlabCache spec_b0_p39.n ⟨78, 200⟩ ⟨79, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p39_8 : ProbSlabCache :=
  { n := 12, pL := ⟨79, 200⟩, pU := ⟨80, 200⟩,
    massTbl := [(⟨false, 2509659166022726⟩, ⟨false, 2772453275529135⟩), (⟨false, 20077273328181804⟩, ⟨false, 21721369464476208⟩), (⟨false, 73616668869999948⟩, ⟨false, 77999463076982766⟩), (⟨false, 163592597488888700⟩, ⟨false, 169750897605554760⟩), (⟨false, 245388896233332885⟩, ⟨false, 249365471482540215⟩), (⟨false, 260494178474322144⟩, ⟨false, 261748155982222800⟩), (⟨false, 198420496826859384⟩, ⟨false, 203581899097284708⟩), (⟨false, 111040514162846928⟩, ⟨false, 116332513769876976⟩), (⟨false, 45310953609839115⟩, ⟨false, 48471880737449070⟩), (⟨false, 13148082039218720⟩, ⟨false, 14362038737022020⟩), (⟨false, 2575285490326296⟩, ⟨false, 2872407747404448⟩), (⟨false, 305706316657812⟩, ⟨false, 348170636049024⟩), (⟨false, 16632781691437⟩, ⟨false, 19342813113835⟩)],
    cumHiTbl := [⟨false, 2772453275529135⟩, ⟨false, 24493822740005343⟩, ⟨false, 102493285816988109⟩, ⟨false, 272244183422542869⟩, ⟨false, 521609654905083084⟩, ⟨false, 782103833379406020⟩, ⟨false, 980524330206266328⟩, ⟨false, 1091564844369114048⟩, ⟨false, 1136875797978954153⟩, ⟨false, 1150023880018173093⟩, ⟨false, 1152599165508499455⟩, ⟨false, 1152904871825157291⟩, ⟨false, 1152921504606848729⟩],
    cdfMidTbl := [⟨⟨false, 2638058091992737⟩, ⟨false, 2638058091992738⟩⟩, ⟨⟨false, 23523596845196641⟩, ⟨false, 23523596845196666⟩⟩, ⟨⟨false, 99309504063772591⟩, ⟨false, 99309504063772748⟩⟩, ⟨⟨false, 265975607075578571⟩, ⟨false, 265975607075579168⟩⟩, ⟨⟨false, 513381409368000311⟩, ⟨false, 513381409368001403⟩⟩, ⟨⟨false, 774543384899917463⟩, ⟨false, 774543384899919347⟩⟩, ⟨⟨false, 975562249884028175⟩, ⟨false, 975562249884030983⟩⟩, ⟨⟨false, 1089238596768936983⟩, ⟨false, 1089238596768940583⟩⟩, ⟨⟨false, 1136112401630711918⟩, ⟨false, 1136112401630716013⟩⟩, ⟨⟨false, 1149856864467082998⟩, ⟨false, 1149856864467087313⟩⟩, ⟨⟨false, 1152577241551294158⟩, ⟨false, 1152577241551298605⟩⟩, ⟨⟨false, 1152903563660980746⟩, ⟨false, 1152903563660985217⟩⟩, ⟨⟨false, 1152921504606845258⟩, ⟨false, 1152921504606849730⟩⟩] }

private theorem pc_b0_p39_8_eq :
    pc_b0_p39_8 = buildProbSlabCache spec_b0_p39.n ⟨79, 200⟩ ⟨80, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p39_9 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7820325], [0, 0, 0, 7276624], [0, 0, 0, 6732923], [0, 0, 0, 6189222], [0, 0, 0, 5645521]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14806187], [0, 0, 0, 13214121], [0, 0, 0, 11622056], [0, 0, 0, 10029990], [0, 0, 0, 8437925]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11383767], [0, 0, 0, 10598771], [0, 0, 0, 9813776], [0, 0, 0, 9028780], [0, 0, 0, 8243784]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩)))))

private theorem ok_b0_p39_9 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨192179, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_10 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21346647], [0, 0, 0, 19754582], [0, 0, 0, 18162516], [0, 0, 0, 16570451], [0, 0, 0, 14978385]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 14697580], [0, 0, 0, 13610178], [0, 0, 0, 12522776], [0, 0, 0, 11435374], [0, 0, 0, 10347972]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21170409], [0, 0, 0, 19600418], [0, 0, 0, 18030427], [0, 0, 0, 16460436], [0, 0, 0, 14890444]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21331939], [0, 0, 0, 19761948], [0, 0, 0, 18191957], [0, 0, 0, 16621966], [0, 0, 0, 15051975]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14978385], [0, 0, 0, 13386320], [0, 0, 0, 11794254], [0, 0, 0, 10202189], [0, 0, 0, 8610123]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15150465], [0, 0, 0, 13558400], [0, 0, 0, 11966334], [0, 0, 0, 10374269], [0, 0, 0, 8782203]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)))))

private theorem ok_b0_p39_10 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨192179, 8000000⟩, lamU := ⟨384358, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_11 : SlimCountTreeJ := .split 1 t_b0_p39_9 t_b0_p39_10

private theorem ok_b0_p39_11 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨192179, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨192179, 8000000⟩, lamU := ⟨384358, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_9 ok_b0_p39_10

private def t_b0_p39_12 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14409445], [0, 0, 0, 12861619], [0, 0, 0, 11313794], [0, 0, 0, 9765968], [0, 0, 0, 8218142]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))))

private theorem ok_b0_p39_12 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨192179, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_13 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩))))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 136702844710929827⟩), (false, ⟨false, 126938355803006268⟩), (false, ⟨false, 122056111349044488⟩), (false, ⟨false, 119614989122063598⟩), (false, ⟨false, 119462418982877292⟩), (false, ⟨false, 119386133913284139⟩), (true, ⟨false, 136702844710929827⟩), (true, ⟨false, 126938355803006268⟩), (true, ⟨false, 122056111349044488⟩), (true, ⟨false, 119614989122063598⟩), (true, ⟨false, 119462418982877292⟩), (true, ⟨false, 119386133913284139⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 10556262], [0, 0, 0, 9514269], [0, 0, 0, 8472275], [0, 0, 0, 7430282], [0, 0, 0, 6397409]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_b0_p39_13 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨192179, 8000000⟩, lamU := ⟨384358, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_14 : SlimCountTreeJ := .split 1 t_b0_p39_12 t_b0_p39_13

private theorem ok_b0_p39_14 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨192179, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨192179, 8000000⟩, lamU := ⟨384358, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_12 ok_b0_p39_13

private def t_b0_p39_15 : SlimCountTreeJ := .split 0 t_b0_p39_11 t_b0_p39_14

private theorem ok_b0_p39_15 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_15 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_7_eq pc_b0_p39_8_eq ok_b0_p39_11 ok_b0_p39_14

private def t_b0_p39_16 : SlimCountTreeJ := .split 3 t_b0_p39_6 t_b0_p39_15

private theorem ok_b0_p39_16 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_6 ok_b0_p39_15

private def t_b0_p39_17 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_17 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_18 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 111078034503904119⟩), (false, ⟨false, 110086816949512759⟩), (false, ⟨false, 109839012560914919⟩), (false, ⟨false, 109715110366615999⟩), (false, ⟨false, 109684134818041269⟩), (true, ⟨false, 27754091522958075⟩), (true, ⟨false, 25771656414175355⟩), (true, ⟨false, 24780438859783995⟩), (true, ⟨false, 24284830082588315⟩), (true, ⟨false, 24222878985438855⟩), (true, ⟨false, 24207391211151490⟩), (true, ⟨false, 24199647324007807⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 19339250], [0, 0, 0, 19204782], [0, 0, 0, 19070315], [0, 0, 0, 18935847], [0, 0, 0, 18801380]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p39_18 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_19 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))

private theorem ok_b0_p39_19 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_20 : SlimCountTreeJ :=
  (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p39_20 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 8000000⟩, lamU := ⟨576537, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_21 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 115266622817175324⟩), (false, ⟨false, 113935677823999104⟩), (false, ⟨false, 113602941575705049⟩), (false, ⟨false, 113519757513631535⟩), (true, ⟨false, 31942679836229280⟩), (true, ⟨false, 29280789849876840⟩), (true, ⟨false, 27949844856700620⟩), (true, ⟨false, 27783476732553592⟩), (true, ⟨false, 27741884701516835⟩), (true, ⟨false, 27721088685998456⟩), (true, ⟨false, 27710690678239267⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 17635053], [0, 0, 0, 17500585], [0, 0, 0, 17366118], [0, 0, 0, 17231650], [0, 0, 0, 17097183]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_b0_p39_21 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨576537, 8000000⟩, lamU := ⟨768716, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_22 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 116738061477121981⟩), (false, ⟨false, 115345806539781317⟩), (false, ⟨false, 115171774672613734⟩), (false, ⟨false, 115128266705821838⟩), (true, ⟨false, 33414118496175937⟩), (true, ⟨false, 30629608621494609⟩), (true, ⟨false, 29237353684153945⟩), (true, ⟨false, 29193845717362049⟩), (true, ⟨false, 29172091733966101⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 17075366], [0, 0, 0, 16940898], [0, 0, 0, 16806431], [0, 0, 0, 16671963], [0, 0, 0, 16537495]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p39_22 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨576537, 8000000⟩, lamU := ⟨768716, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_23 : SlimCountTreeJ := .split 3 t_b0_p39_21 t_b0_p39_22

private theorem ok_b0_p39_23 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨576537, 8000000⟩, lamU := ⟨768716, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨576537, 8000000⟩, lamU := ⟨768716, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨576537, 8000000⟩, lamU := ⟨768716, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_21 ok_b0_p39_22

private def t_b0_p39_24 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_24 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨576537, 8000000⟩, lamU := ⟨768716, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_25 : SlimCountTreeJ := .split 0 t_b0_p39_23 t_b0_p39_24

private theorem ok_b0_p39_25 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨576537, 8000000⟩, lamU := ⟨768716, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_25 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨576537, 8000000⟩, lamU := ⟨768716, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨576537, 8000000⟩, lamU := ⟨768716, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_7_eq pc_b0_p39_8_eq ok_b0_p39_23 ok_b0_p39_24

private def t_b0_p39_26 : SlimCountTreeJ := .split 1 t_b0_p39_20 t_b0_p39_25

private theorem ok_b0_p39_26 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 8000000⟩, lamU := ⟨576537, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨576537, 8000000⟩, lamU := ⟨768716, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_20 ok_b0_p39_25

private def t_b0_p39_27 : SlimCountTreeJ := .split 3 t_b0_p39_19 t_b0_p39_26

private theorem ok_b0_p39_27 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_19 ok_b0_p39_26

private def t_b0_p39_28 : SlimCountTreeJ := .split 3 t_b0_p39_18 t_b0_p39_27

private theorem ok_b0_p39_28 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_18 ok_b0_p39_27

private def t_b0_p39_29 : SlimCountTreeJ := .split 3 t_b0_p39_17 t_b0_p39_28

private theorem ok_b0_p39_29 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_17 ok_b0_p39_28

private def t_b0_p39_30 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21747474], [0, 0, 0, 20155409], [0, 0, 0, 18563343], [0, 0, 0, 16971278], [0, 0, 0, 15379212]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21541443], [0, 0, 0, 19971451], [0, 0, 0, 18401460], [0, 0, 0, 16831469], [0, 0, 0, 15261478]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))))) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 15198910], [0, 0, 0, 14123170], [0, 0, 0, 13047429], [0, 0, 0, 11971689], [0, 0, 0, 10895949]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 10895949], [0, 0, 0, 9820209], [0, 0, 0, 8744469], [0, 0, 0, 7668729], [0, 0, 0, 6592989]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) .leafJointInward))

private theorem ok_b0_p39_30 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_31 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 106258414638724470⟩), (false, ⟨false, 106021230677477317⟩), (false, ⟨false, 105902638696853740⟩), (false, ⟨false, 105843342706541952⟩), (false, ⟨false, 105813694711386058⟩), (true, ⟨false, 106258414638724470⟩), (true, ⟨false, 106021230677477317⟩), (true, ⟨false, 105902638696853740⟩), (true, ⟨false, 105843342706541952⟩), (true, ⟨false, 105813694711386058⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10251516], [0, 0, 0, 10159262], [0, 0, 0, 10067008], [0, 0, 0, 9974754], [0, 0, 0, 9882501]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9700535], [0, 0, 0, 9608281], [0, 0, 0, 9516028], [0, 0, 0, 9423774], [0, 0, 0, 9331520]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13185679], [0, 0, 0, 13055020], [0, 0, 0, 12924362], [0, 0, 0, 12793703], [0, 0, 0, 12663044]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))))

private theorem ok_b0_p39_31 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨384358, 8000000⟩, lamU := ⟨576537, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨12, 32⟩, uShiftU := ⟨13, 32⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_32 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18340477], [0, 0, 0, 18149180], [0, 0, 0, 17957882], [0, 0, 0, 17766585], [0, 0, 0, 17575287]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12633084], [0, 0, 0, 12502425], [0, 0, 0, 12371766], [0, 0, 0, 12241108], [0, 0, 0, 12110449]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17531980], [0, 0, 0, 17340683], [0, 0, 0, 17149385], [0, 0, 0, 16958088], [0, 0, 0, 16766790]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12081050], [0, 0, 0, 11950391], [0, 0, 0, 11819733], [0, 0, 0, 11689074], [0, 0, 0, 11558415]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16724308], [0, 0, 0, 16533011], [0, 0, 0, 16341713], [0, 0, 0, 16150416], [0, 0, 0, 15959118]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11529578], [0, 0, 0, 11398919], [0, 0, 0, 11268260], [0, 0, 0, 11137602], [0, 0, 0, 11006943]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15917462], [0, 0, 0, 15726164], [0, 0, 0, 15534867], [0, 0, 0, 15343569], [0, 0, 0, 15152272]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 10978667], [0, 0, 0, 10848009], [0, 0, 0, 10717350], [0, 0, 0, 10586691], [0, 0, 0, 10456032]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p39_32 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨384358, 8000000⟩, lamU := ⟨576537, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨13, 32⟩, uShiftU := ⟨14, 32⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_32 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_33 : SlimCountTreeJ := .split 3 t_b0_p39_31 t_b0_p39_32

private theorem ok_b0_p39_33 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨384358, 8000000⟩, lamU := ⟨576537, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_33 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨384358, 8000000⟩, lamU := ⟨576537, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨12, 32⟩, uShiftU := ⟨13, 32⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨384358, 8000000⟩, lamU := ⟨576537, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨13, 32⟩, uShiftU := ⟨14, 32⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_31 ok_b0_p39_32

private def t_b0_p39_34 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 127589326052839619⟩), (false, ⟨false, 123032564408095347⟩), (false, ⟨false, 121893373996909279⟩), (false, ⟨false, 121323778791316245⟩), (false, ⟨false, 121181379989917986⟩), (false, ⟨false, 121110180589218857⟩), (false, ⟨false, 121074580888869292⟩), (true, ⟨false, 127589326052839619⟩), (true, ⟨false, 123032564408095347⟩), (true, ⟨false, 121893373996909279⟩), (true, ⟨false, 121323778791316245⟩), (true, ⟨false, 121181379989917986⟩), (true, ⟨false, 121110180589218857⟩), (true, ⟨false, 121074580888869292⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 7488555], [0, 0, 0, 6752838], [0, 0, 0, 6017122], [0, 0, 0, 5281405], [0, 0, 0, 4545688]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))

private theorem ok_b0_p39_34 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨384358, 8000000⟩, lamU := ⟨576537, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_34 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_35 : SlimCountTreeJ := .split 3 t_b0_p39_33 t_b0_p39_34

private theorem ok_b0_p39_35 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨384358, 8000000⟩, lamU := ⟨576537, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨384358, 8000000⟩, lamU := ⟨576537, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨384358, 8000000⟩, lamU := ⟨576537, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_33 ok_b0_p39_34

private def t_b0_p39_36 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21934798], [0, 0, 0, 20404418], [0, 0, 0, 18874039], [0, 0, 0, 17343659], [0, 0, 0, 15813279]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15683786], [0, 0, 0, 14153407], [0, 0, 0, 12623027], [0, 0, 0, 11092647], [0, 0, 0, 9562267]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 14686730], [0, 0, 0, 12596190], [0, 0, 0, 10505650], [0, 0, 0, 8415110], [0, 0, 0, 6609542]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))

private theorem ok_b0_p39_36 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨576537, 8000000⟩, lamU := ⟨768716, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_36 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_37 : SlimCountTreeJ := .split 1 t_b0_p39_35 t_b0_p39_36

private theorem ok_b0_p39_37 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨384358, 8000000⟩, lamU := ⟨576537, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨576537, 8000000⟩, lamU := ⟨768716, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_35 ok_b0_p39_36

private def t_b0_p39_38 : SlimCountTreeJ := .split 0 t_b0_p39_30 t_b0_p39_37

private theorem ok_b0_p39_38 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_38 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_7_eq pc_b0_p39_8_eq ok_b0_p39_30 ok_b0_p39_37

private def t_b0_p39_39 : SlimCountTreeJ := .split 3 t_b0_p39_29 t_b0_p39_38

private theorem ok_b0_p39_39 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_29 ok_b0_p39_38

private def t_b0_p39_40 : SlimCountTreeJ := .split 1 t_b0_p39_16 t_b0_p39_39

private theorem ok_b0_p39_40 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_40 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_16 ok_b0_p39_39

private def t_b0_p39_41 : SlimCountTreeJ := .split 3 t_b0_p39_5 t_b0_p39_40

private theorem ok_b0_p39_41 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_5 ok_b0_p39_40

private def t_b0_p39_42 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_42 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_42 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_43 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_43 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_44 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 21153627], [0, 0, 0, 21019160], [0, 0, 0, 20884692], [0, 0, 0, 20750225], [0, 0, 0, 20615757]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_b0_p39_44 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_45 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_45 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_46 : SlimCountTreeJ := .split 0 t_b0_p39_44 t_b0_p39_45

private theorem ok_b0_p39_46 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_46 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_7_eq pc_b0_p39_8_eq ok_b0_p39_44 ok_b0_p39_45

private def t_b0_p39_47 : SlimCountTreeJ :=
  (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p39_47 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨960895, 8000000⟩, lamU := ⟨1153074, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_47 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_48 : SlimCountTreeJ := .split 1 t_b0_p39_46 t_b0_p39_47

private theorem ok_b0_p39_48 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_48 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨960895, 8000000⟩, lamU := ⟨1153074, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_46 ok_b0_p39_47

private def t_b0_p39_49 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p39_49 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨42, 128⟩, uShiftU := ⟨43, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_49 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_50 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4, 6], 6, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p39_50 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨43, 128⟩, uShiftU := ⟨44, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_50 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_51 : SlimCountTreeJ := .split 3 t_b0_p39_49 t_b0_p39_50

private theorem ok_b0_p39_51 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨42, 128⟩, uShiftU := ⟨43, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨43, 128⟩, uShiftU := ⟨44, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_49 ok_b0_p39_50

private def t_b0_p39_52 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_52 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_52 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_53 : SlimCountTreeJ := .split 0 t_b0_p39_51 t_b0_p39_52

private theorem ok_b0_p39_53 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_53 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_7_eq pc_b0_p39_8_eq ok_b0_p39_51 ok_b0_p39_52

private def t_b0_p39_54 : SlimCountTreeJ :=
  (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p39_54 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨960895, 8000000⟩, lamU := ⟨1153074, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_55 : SlimCountTreeJ := .split 1 t_b0_p39_53 t_b0_p39_54

private theorem ok_b0_p39_55 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_55 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨960895, 8000000⟩, lamU := ⟨1153074, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_53 ok_b0_p39_54

private def t_b0_p39_56 : SlimCountTreeJ := .split 3 t_b0_p39_48 t_b0_p39_55

private theorem ok_b0_p39_56 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_48 ok_b0_p39_55

private def t_b0_p39_57 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupled 12 ⟨[3594019, 0, 0], [3566611, 0, 0], [3539203, 0, 0], [3511795, 0, 0], [3484388, 0, 0]⟩)⟩, [], [4], 7, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p39_57 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨44, 128⟩, uShiftU := ⟨45, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_57 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_58 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupled 12 ⟨[3478295, 0, 0], [3450887, 0, 0], [3423479, 0, 0], [3396072, 0, 0], [3368664, 0, 0]⟩)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p39_58 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨45, 128⟩, uShiftU := ⟨46, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_58 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_59 : SlimCountTreeJ := .split 3 t_b0_p39_57 t_b0_p39_58

private theorem ok_b0_p39_59 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨44, 128⟩, uShiftU := ⟨45, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨45, 128⟩, uShiftU := ⟨46, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_57 ok_b0_p39_58

private def t_b0_p39_60 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_60 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_60 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_61 : SlimCountTreeJ := .split 0 t_b0_p39_59 t_b0_p39_60

private theorem ok_b0_p39_61 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_61 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_7_eq pc_b0_p39_8_eq ok_b0_p39_59 ok_b0_p39_60

private def t_b0_p39_62 : SlimCountTreeJ :=
  (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p39_62 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨960895, 8000000⟩, lamU := ⟨1153074, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_63 : SlimCountTreeJ := .split 1 t_b0_p39_61 t_b0_p39_62

private theorem ok_b0_p39_63 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_63 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨960895, 8000000⟩, lamU := ⟨1153074, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_61 ok_b0_p39_62

private def t_b0_p39_64 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupled 12 ⟨[3362687, 0, 0], [3335279, 0, 0], [3307872, 0, 0], [3280464, 0, 0], [3253056, 0, 0]⟩)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)))))

private theorem ok_b0_p39_64 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_64 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_65 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupled 12 ⟨[3247196, 0, 0], [3219788, 0, 0], [3192380, 0, 0], [3164973, 0, 0], [3137565, 0, 0]⟩)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)))))

private theorem ok_b0_p39_65 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_65 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_66 : SlimCountTreeJ := .split 3 t_b0_p39_64 t_b0_p39_65

private theorem ok_b0_p39_66 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_66 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_64 ok_b0_p39_65

private def t_b0_p39_67 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_67 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_67 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_68 : SlimCountTreeJ := .split 0 t_b0_p39_66 t_b0_p39_67

private theorem ok_b0_p39_68 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_68 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_7_eq pc_b0_p39_8_eq ok_b0_p39_66 ok_b0_p39_67

private def t_b0_p39_69 : SlimCountTreeJ :=
  (.split 0 .leafJointInward (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_b0_p39_69 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨960895, 8000000⟩, lamU := ⟨1153074, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_69 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_70 : SlimCountTreeJ := .split 1 t_b0_p39_68 t_b0_p39_69

private theorem ok_b0_p39_70 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_70 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨768716, 8000000⟩, lamU := ⟨960895, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨960895, 8000000⟩, lamU := ⟨1153074, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_68 ok_b0_p39_69

private def t_b0_p39_71 : SlimCountTreeJ := .split 3 t_b0_p39_63 t_b0_p39_70

private theorem ok_b0_p39_71 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_71 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_63 ok_b0_p39_70

private def t_b0_p39_72 : SlimCountTreeJ := .split 3 t_b0_p39_56 t_b0_p39_71

private theorem ok_b0_p39_72 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_56 ok_b0_p39_71

private def t_b0_p39_73 : SlimCountTreeJ := .split 3 t_b0_p39_43 t_b0_p39_72

private theorem ok_b0_p39_73 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_73 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_43 ok_b0_p39_72

private def t_b0_p39_74 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 15498023], [0, 0, 0, 14422283], [0, 0, 0, 13346543], [0, 0, 0, 12270802], [0, 0, 0, 11195062]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11195062], [0, 0, 0, 10119322], [0, 0, 0, 9043582], [0, 0, 0, 7967842], [0, 0, 0, 6892102]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩))) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 15261985], [0, 0, 0, 14216715], [0, 0, 0, 13171445], [0, 0, 0, 12126175], [0, 0, 0, 11080905]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11003806], [0, 0, 0, 9958536], [0, 0, 0, 8913266], [0, 0, 0, 7867996], [0, 0, 0, 6822726]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 10973056], [0, 0, 0, 10235026], [0, 0, 0, 9496995], [0, 0, 0, 8758965], [0, 0, 0, 8020935]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5789576], [0, 0, 0, 5253748], [0, 0, 0, 4717919], [0, 0, 0, 4182091], [0, 0, 0, 3646262]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)))) .leafJointInward))

private theorem ok_b0_p39_74 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_74 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_75 : SlimCountTreeJ := .split 3 t_b0_p39_73 t_b0_p39_74

private theorem ok_b0_p39_75 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_75 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_73 ok_b0_p39_74

private def t_b0_p39_76 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p39_76 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨576537, 4000000⟩, lamU := ⟨768716, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_76 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_77 : SlimCountTreeJ := .split 1 t_b0_p39_75 t_b0_p39_76

private theorem ok_b0_p39_77 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_77 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨576537, 4000000⟩, lamU := ⟨768716, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_75 ok_b0_p39_76

private def t_b0_p39_78 : SlimCountTreeJ := .split 3 t_b0_p39_42 t_b0_p39_77

private theorem ok_b0_p39_78 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_78 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_42 ok_b0_p39_77

private def t_b0_p39_79 : SlimCountTreeJ := .split 1 t_b0_p39_41 t_b0_p39_78

private theorem ok_b0_p39_79 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨192179, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_41 ok_b0_p39_78

private def t_b0_p39_80 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4179727], [0, 0, 0, 6095730], [0, 0, 0, 8058667], [0, 0, 0, 10021605], [0, 0, 0, 11984542]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 5873893], [0, 0, 0, 8492524], [0, 0, 0, 11250995], [0, 0, 0, 14009467], [0, 0, 0, 16767939]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p39_80 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_80 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_81 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 1 (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3154984], [0, 0, 0, 3864590], [0, 0, 0, 4581117], [0, 0, 0, 5297645], [0, 0, 0, 6014172]⟩) (.active ⟨[0, 0, 0, 235149], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3143617], [0, 0, 0, 3832427], [0, 0, 0, 4546467], [0, 0, 0, 5260507], [0, 0, 0, 5974547]⟩) (.active ⟨[0, 0, 0, 235494], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2512702], [0, 0, 0, 3498327], [0, 0, 0, 4557871], [0, 0, 0, 5617416], [0, 0, 0, 6676961]⟩) (.active ⟨[0, 0, 0, 825410], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)) (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3126679], [0, 0, 0, 3785226], [0, 0, 0, 4492253], [0, 0, 0, 5199280], [0, 0, 0, 5906306]⟩) (.active ⟨[0, 0, 0, 231336], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2489137], [0, 0, 0, 3442919], [0, 0, 0, 4494220], [0, 0, 0, 5545521], [0, 0, 0, 6596823]⟩) (.active ⟨[0, 0, 0, 828302], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2519011], [0, 0, 0, 3570312], [0, 0, 0, 4621613], [0, 0, 0, 5672914], [0, 0, 0, 6724215]⟩) (.active ⟨[0, 0, 0, 798428], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))))) (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))

private theorem ok_b0_p39_81 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_81 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_82 : SlimCountTreeJ := .split 1 t_b0_p39_80 t_b0_p39_81

private theorem ok_b0_p39_82 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_82 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_80 ok_b0_p39_81

private def t_b0_p39_83 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p39_83 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_83 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_84 : SlimCountTreeJ := .split 3 t_b0_p39_82 t_b0_p39_83

private theorem ok_b0_p39_84 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_84 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_82 ok_b0_p39_83

private def t_b0_p39_85 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2626699], [0, 0, 0, 3072389], [0, 0, 0, 3602162], [0, 0, 0, 4131934], [0, 0, 0, 4661706]⟩) (.active ⟨[0, 0, 0, 671236], [0, 0, 0, 225546], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 2743522], [0, 0, 0, 3055790], [0, 0, 0, 3368057], [0, 0, 0, 3680324], [0, 0, 0, 3992591]⟩) (.active ⟨[0, 0, 0, 564996], [0, 0, 0, 252728], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3528644], [0, 0, 0, 3931483], [0, 0, 0, 4334321], [0, 0, 0, 4737160], [0, 0, 0, 5139998]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩)))) .leafJointInward) .leafJointInward)

private theorem ok_b0_p39_85 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 4
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_85 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_86 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3497481], [0, 0, 0, 4062376], [0, 0, 0, 4769403], [0, 0, 0, 5476430], [0, 0, 0, 6183457]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3504695], [0, 0, 0, 3906023], [0, 0, 0, 4307351], [0, 0, 0, 4708678], [0, 0, 0, 5110006]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3479772], [0, 0, 0, 3879483], [0, 0, 0, 4279194], [0, 0, 0, 4678905], [0, 0, 0, 5078617]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) (.split 3 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3724111], [0, 0, 0, 4181126], [0, 0, 0, 4889623], [0, 0, 0, 5598120], [0, 0, 0, 6306617]⟩) (.active ⟨[233932, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6306617], [0, 0, 0, 7015113], [0, 0, 0, 7723610], [0, 0, 0, 8432107], [0, 0, 0, 9140603]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_b0_p39_86 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 4
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_86 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_87 : SlimCountTreeJ := .split 0 t_b0_p39_85 t_b0_p39_86

private theorem ok_b0_p39_87 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_87 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_7_eq pc_b0_p39_8_eq ok_b0_p39_85 ok_b0_p39_86

private def t_b0_p39_88 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5145502], [0, 0, 0, 5949522], [0, 0, 0, 6753541], [0, 0, 0, 7557560], [0, 0, 0, 8361579]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6699794], [0, 0, 0, 7751095], [0, 0, 0, 8802396], [0, 0, 0, 9853697], [0, 0, 0, 10904998]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 103169180546875248⟩), (false, ⟨false, 97468759346844876⟩), (false, ⟨false, 94618548746829690⟩), (false, ⟨false, 93193443446822097⟩), (false, ⟨false, 92480890796818300⟩), (false, ⟨false, 92436356256193062⟩), (true, ⟨false, 68405054400364466⟩), (true, ⟨false, 62704633200334093⟩), (true, ⟨false, 61279527900326500⟩), (true, ⟨false, 60566975250322703⟩), (true, ⟨false, 60210698925320805⟩), (true, ⟨false, 60166164384695567⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4082239], [0, 0, 0, 4698493], [0, 0, 0, 5314746], [0, 0, 0, 5931000], [0, 0, 0, 6547253]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))) .leafJointInward))

private theorem ok_b0_p39_88 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_88 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_89 : SlimCountTreeJ := .split 3 t_b0_p39_87 t_b0_p39_88

private theorem ok_b0_p39_89 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_89 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_87 ok_b0_p39_88

private def t_b0_p39_90 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p39_90 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨576537, 4000000⟩, lamU := ⟨768716, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_90 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_91 : SlimCountTreeJ := .split 1 t_b0_p39_89 t_b0_p39_90

private theorem ok_b0_p39_91 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_91 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨576537, 4000000⟩, lamU := ⟨768716, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_89 ok_b0_p39_90

private def t_b0_p39_92 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [6], 5, true⟩))) .leafJointInward)

private theorem ok_b0_p39_92 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_92 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_93 : SlimCountTreeJ := .split 3 t_b0_p39_91 t_b0_p39_92

private theorem ok_b0_p39_93 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_93 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_91 ok_b0_p39_92

private def t_b0_p39_94 : SlimCountTreeJ := .split 1 t_b0_p39_84 t_b0_p39_93

private theorem ok_b0_p39_94 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨192179, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_94 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_84 ok_b0_p39_93

private def t_b0_p39_95 : SlimCountTreeJ := .split 3 t_b0_p39_79 t_b0_p39_94

private theorem ok_b0_p39_95 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨192179, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_95 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨192179, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨192179, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_79 ok_b0_p39_94

private def t_b0_p39_96 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p39_96 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 1000000⟩, lamU := ⟨384358, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_96 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_97 : SlimCountTreeJ := .split 1 t_b0_p39_95 t_b0_p39_96

private theorem ok_b0_p39_97 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      spec_b0_p39.rootBoxShift t_b0_p39_97 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨192179, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 1000000⟩, lamU := ⟨384358, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_95 ok_b0_p39_96

private def t_b0_p39_98 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))))

private theorem ok_b0_p39_98 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_98 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_99 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_b0_p39_99 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_99 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_100 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9154790], [0, 0, 0, 8169002], [0, 0, 0, 7183214], [0, 0, 0, 6197425], [0, 0, 0, 5211637]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13295239], [0, 0, 0, 12306302], [0, 0, 0, 11317364], [0, 0, 0, 10328426], [0, 0, 0, 9339489]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 136702844710929827⟩), (false, ⟨false, 126938355803006268⟩), (false, ⟨false, 122056111349044488⟩), (false, ⟨false, 119614989122063598⟩), (false, ⟨false, 119004708565318375⟩), (false, ⟨false, 118699568286945764⟩), (false, ⟨false, 118546998147759458⟩), (false, ⟨false, 118508855612962881⟩), (true, ⟨false, 136702844710929827⟩), (true, ⟨false, 126938355803006268⟩), (true, ⟨false, 122056111349044488⟩), (true, ⟨false, 119614989122063598⟩), (true, ⟨false, 119004708565318375⟩), (true, ⟨false, 118699568286945764⟩), (true, ⟨false, 118546998147759458⟩), (true, ⟨false, 118508855612962881⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13827412], [0, 0, 0, 12841602], [0, 0, 0, 11855792], [0, 0, 0, 10869983], [0, 0, 0, 9884173]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p39_100 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_100 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_101 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13342402], [0, 0, 0, 11955386], [0, 0, 0, 10568369], [0, 0, 0, 9181353], [0, 0, 0, 7794337]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p39_101 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_101 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_102 : SlimCountTreeJ := .split 0 t_b0_p39_100 t_b0_p39_101

private theorem ok_b0_p39_102 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_102 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_7_eq pc_b0_p39_8_eq ok_b0_p39_100 ok_b0_p39_101

private def t_b0_p39_103 : SlimCountTreeJ := .split 3 t_b0_p39_99 t_b0_p39_102

private theorem ok_b0_p39_103 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_103 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_99 ok_b0_p39_102

private def t_b0_p39_104 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 30895525], [0, 0, 0, 28103188], [0, 0, 0, 25310851], [0, 0, 0, 22518514], [0, 0, 0, 19726177]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) .leafJointInward))

private theorem ok_b0_p39_104 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_104 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_105 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17464645], [0, 0, 0, 16482230], [0, 0, 0, 15499814], [0, 0, 0, 14517399], [0, 0, 0, 13534983]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100551836280006465⟩), (false, ⟨false, 92172516590005926⟩), (false, ⟨false, 91910662849693409⟩), (false, ⟨false, 91779735979537150⟩), (false, ⟨false, 91714272544459021⟩), (true, ⟨false, 112299093871814552⟩), (true, ⟨false, 108109434026814282⟩), (true, ⟨false, 107585726546189248⟩), (true, ⟨false, 107454799676032989⟩)], [(true, ⟨false, 107431433576891332⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 17977765], [0, 0, 0, 16999006], [0, 0, 0, 16020248], [0, 0, 0, 15041489], [0, 0, 0, 14062730]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21788340], [0, 0, 0, 19829687], [0, 0, 0, 17871035], [0, 0, 0, 15912383], [0, 0, 0, 13953730]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 88453174910221293⟩), (false, ⟨false, 81082077001036185⟩), (false, ⟨false, 80160689762388046⟩), (false, ⟨false, 79930342952726011⟩), (false, ⟨false, 79872756250310502⟩), (false, ⟨false, 79843962899102748⟩), (true, ⟨false, 105916531100116038⟩), (true, ⟨false, 104073756622819761⟩), (true, ⟨false, 103152369384171622⟩), (true, ⟨false, 102691675764847553⟩), (true, ⟨false, 102461328955185518⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13159319], [0, 0, 0, 12448303], [0, 0, 0, 11737288], [0, 0, 0, 11026273], [0, 0, 0, 10315258]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p39_105 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_105 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_106 : SlimCountTreeJ := .split 0 t_b0_p39_104 t_b0_p39_105

private theorem ok_b0_p39_106 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_106 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_7_eq pc_b0_p39_8_eq ok_b0_p39_104 ok_b0_p39_105

private def t_b0_p39_107 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13508801], [0, 0, 0, 12519864], [0, 0, 0, 11530926], [0, 0, 0, 10541988], [0, 0, 0, 9553051]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward))

private theorem ok_b0_p39_107 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_7 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_107 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_108 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13641615], [0, 0, 0, 12254598], [0, 0, 0, 10867582], [0, 0, 0, 9480566], [0, 0, 0, 8093549]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p39_108 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_108 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_109 : SlimCountTreeJ := .split 0 t_b0_p39_107 t_b0_p39_108

private theorem ok_b0_p39_109 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_109 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_7_eq pc_b0_p39_8_eq ok_b0_p39_107 ok_b0_p39_108

private def t_b0_p39_110 : SlimCountTreeJ := .split 3 t_b0_p39_106 t_b0_p39_109

private theorem ok_b0_p39_110 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_110 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_106 ok_b0_p39_109

private def t_b0_p39_111 : SlimCountTreeJ := .split 1 t_b0_p39_103 t_b0_p39_110

private theorem ok_b0_p39_111 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_111 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨192179, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 4000000⟩, lamU := ⟨384358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_103 ok_b0_p39_110

private def t_b0_p39_112 : SlimCountTreeJ := .split 3 t_b0_p39_98 t_b0_p39_111

private theorem ok_b0_p39_112 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_112 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_98 ok_b0_p39_111

private def t_b0_p39_113 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) .leafJointInward))

private theorem ok_b0_p39_113 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_113 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_114 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)))) .leafJointInward))

private theorem ok_b0_p39_114 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_114 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_115 : SlimCountTreeJ := .split 3 t_b0_p39_113 t_b0_p39_114

private theorem ok_b0_p39_115 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_115 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_113 ok_b0_p39_114

private def t_b0_p39_116 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p39_116 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨576537, 4000000⟩, lamU := ⟨768716, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_116 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_117 : SlimCountTreeJ := .split 1 t_b0_p39_115 t_b0_p39_116

private theorem ok_b0_p39_117 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_117 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨576537, 4000000⟩, lamU := ⟨768716, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_115 ok_b0_p39_116

private def t_b0_p39_118 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 98371624656980231⟩), (false, ⟨false, 97539941901201606⟩), (false, ⟨false, 97435981556729277⟩), (false, ⟨false, 97409991470611195⟩), (true, ⟨false, 79841544554747999⟩), (true, ⟨false, 73188082508518999⟩), (true, ⟨false, 71524716996961749⟩), (true, ⟨false, 70693034241183124⟩), (true, ⟨false, 70589073896710795⟩), (true, ⟨false, 70537093724474631⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 22579787], [0, 0, 0, 20608211], [0, 0, 0, 18636635], [0, 0, 0, 16665058], [0, 0, 0, 14693482]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.split 3 (.split 0 (.slim (.leaf ⟨⟨[(false, ⟨false, 98458082045628722⟩), (false, ⟨false, 97629101083245362⟩), (false, ⟨false, 97214610602053682⟩), (false, ⟨false, 97188704946979202⟩), (true, ⟨false, 79582172388802526⟩), (true, ⟨false, 72950324689735648⟩), (true, ⟨false, 71292362764968928⟩), (true, ⟨false, 70463381802585568⟩), (true, ⟨false, 70256136561989728⟩), (true, ⟨false, 70152513941691808⟩), (true, ⟨false, 70100702631542848⟩), (true, ⟨false, 70074796976468368⟩)], [(false, ⟨false, 97169585612191566⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 22566101], [0, 0, 0, 21583685], [0, 0, 0, 20601270], [0, 0, 0, 19618854], [0, 0, 0, 18636439]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18144209], [0, 0, 0, 17164883], [0, 0, 0, 16185557], [0, 0, 0, 15206231], [0, 0, 0, 14226905]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[(false, ⟨false, 103169180546875248⟩), (false, ⟨false, 97468759346844876⟩), (false, ⟨false, 94618548746829690⟩), (false, ⟨false, 93193443446822097⟩), (false, ⟨false, 92480890796818300⟩), (false, ⟨false, 92436356256193062⟩), (true, ⟨false, 68405054400364466⟩), (true, ⟨false, 62704633200334093⟩), (true, ⟨false, 61279527900326500⟩), (true, ⟨false, 60566975250322703⟩), (true, ⟨false, 60210698925320805⟩), (true, ⟨false, 60166164384695567⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13676862], [0, 0, 0, 12965847], [0, 0, 0, 12254831], [0, 0, 0, 11543816], [0, 0, 0, 10832801]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward))

private theorem ok_b0_p39_118 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_118 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_119 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) .leafJointInward))

private theorem ok_b0_p39_119 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_119 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_120 : SlimCountTreeJ := .split 3 t_b0_p39_118 t_b0_p39_119

private theorem ok_b0_p39_120 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_120 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_118 ok_b0_p39_119

private def t_b0_p39_121 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p39_121 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨576537, 4000000⟩, lamU := ⟨768716, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_121 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_122 : SlimCountTreeJ := .split 1 t_b0_p39_120 t_b0_p39_121

private theorem ok_b0_p39_122 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_122 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨384358, 4000000⟩, lamU := ⟨576537, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨576537, 4000000⟩, lamU := ⟨768716, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_120 ok_b0_p39_121

private def t_b0_p39_123 : SlimCountTreeJ := .split 3 t_b0_p39_117 t_b0_p39_122

private theorem ok_b0_p39_123 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_123 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_117 ok_b0_p39_122

private def t_b0_p39_124 : SlimCountTreeJ := .split 1 t_b0_p39_112 t_b0_p39_123

private theorem ok_b0_p39_124 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨192179, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_124 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_112 ok_b0_p39_123

private def t_b0_p39_125 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2337820], [0, 0, 0, 2358979], [0, 0, 0, 3089437], [0, 0, 0, 3819894], [0, 0, 0, 4550352]⟩) (.active ⟨[0, 0, 0, 1000292], [0, 0, 0, 979133], [0, 0, 0, 248675], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 127589326052839619⟩), (false, ⟨false, 125310945230467483⟩), (false, ⟨false, 124171754819281415⟩), (false, ⟨false, 123602159613688381⟩), (false, ⟨false, 123317362010891864⟩), (false, ⟨false, 123174963209493605⟩), (false, ⟨false, 123103763808794476⟩), (false, ⟨false, 123068164108444911⟩), (true, ⟨false, 127589326052839619⟩), (true, ⟨false, 125310945230467483⟩), (true, ⟨false, 124171754819281415⟩), (true, ⟨false, 123602159613688381⟩), (true, ⟨false, 123317362010891864⟩), (true, ⟨false, 123174963209493605⟩), (true, ⟨false, 123103763808794476⟩), (true, ⟨false, 123068164108444911⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 2495767], [0, 0, 0, 2490163], [0, 0, 0, 3231175], [0, 0, 0, 3972188], [0, 0, 0, 4713200]⟩) (.active ⟨[0, 0, 0, 821672], [0, 0, 0, 827276], [0, 0, 0, 86264], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p39_125 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_125 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_126 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3445540], [0, 0, 0, 3297257], [0, 0, 0, 4259862], [0, 0, 0, 5222466], [0, 0, 0, 6185071]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3486494], [0, 0, 0, 3318614], [0, 0, 0, 4295128], [0, 0, 0, 5271642], [0, 0, 0, 6248155]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward))

private theorem ok_b0_p39_126 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_126 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_127 : SlimCountTreeJ := .split 1 t_b0_p39_125 t_b0_p39_126

private theorem ok_b0_p39_127 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨192179, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_127 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨192179, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 2000000⟩, lamU := ⟨384358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_125 ok_b0_p39_126

private def t_b0_p39_128 : SlimCountTreeJ := .split 3 t_b0_p39_124 t_b0_p39_127

private theorem ok_b0_p39_128 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨192179, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_128 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨192179, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨192179, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_124 ok_b0_p39_127

private def t_b0_p39_129 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p39_129 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 1000000⟩, lamU := ⟨384358, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ } t_b0_p39_129 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_130 : SlimCountTreeJ := .split 1 t_b0_p39_128 t_b0_p39_129

private theorem ok_b0_p39_130 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      spec_b0_p39.rootBoxShift t_b0_p39_130 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨192179, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨192179, 1000000⟩, lamU := ⟨384358, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4517, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_128 ok_b0_p39_129

private def t_b0_p39_131 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_b0_p39_131 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      spec_b0_p39.rootBoxShift t_b0_p39_131 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_132 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_132 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 7
      spec_b0_p39.rootBoxShift t_b0_p39_132 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_133 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_133 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 8
      spec_b0_p39.rootBoxShift t_b0_p39_133 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_134 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_134 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 9
      spec_b0_p39.rootBoxShift t_b0_p39_134 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_135 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_135 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 10
      spec_b0_p39.rootBoxShift t_b0_p39_135 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_136 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_136 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 11
      spec_b0_p39.rootBoxShift t_b0_p39_136 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_137 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_137 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 12
      spec_b0_p39.rootBoxShift t_b0_p39_137 = true := by
  prawitz_kernel_rfl

private def roots_b0_p39 : List SlimCountTreeJ :=
  [t_b0_p39_1, t_b0_p39_2, t_b0_p39_3, t_b0_p39_4, t_b0_p39_97, t_b0_p39_130, t_b0_p39_131, t_b0_p39_132, t_b0_p39_133, t_b0_p39_134, t_b0_p39_135, t_b0_p39_136, t_b0_p39_137]

private theorem roots_b0_p39_ok :
    checkJointCountForestFast spec_b0_p39 roots_b0_p39 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p39_eq rc0_b0_p39_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p39_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p39_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p39_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p39_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p39_97
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p39_130
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p39_131
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p39_132
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p39_133
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p39_134
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p39_135
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p39_136
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p39_137
    (by decide))))))))))))))

theorem b0_p39_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p39 P H) :
    Real.sqrt (spec_b0_p39.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p39.n H - gaussianCDF (H / Real.sqrt (spec_b0_p39.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p39_ok

end BerryEsseen.Data.Finite12To14.N12

end
