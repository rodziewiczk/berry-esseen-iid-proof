module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p39 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨39, 100⟩, pU := ⟨40, 100⟩,
    lamMax := ⟨421739, 1000000⟩, d0 := ⟨23879, 200000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨23, 10⟩,
    outer0 := ⟨422031, 1000000⟩, outer1 := ⟨113459, 200000⟩,
    hMinus := ⟨1839769, 1000000⟩, hPlus := ⟨678371, 500000⟩,
    dCap := ⟨233267, 200000⟩,
    bCharge := ⟨8049, 1000000⟩, gCharge := ⟨9701359, 1000000⟩, hCharge := ⟨54929, 20000⟩,
    gapA := ⟨21429, 40000⟩, gapB := ⟨947153, 1000000⟩,
    quads := [
    { a := ⟨false, 889973, 1000000⟩, fPlus := ⟨false, 183597, 1000000⟩, fMinus := ⟨false, 325461, 500000⟩, qBudget := ⟨614281, 1000000⟩ },
    { a := ⟨false, 469817, 500000⟩, fPlus := ⟨false, 183597, 1000000⟩, fMinus := ⟨false, 325461, 500000⟩, qBudget := ⟨642901, 1000000⟩ },
    { a := ⟨false, 890029, 1000000⟩, fPlus := ⟨false, 5737, 31250⟩, fMinus := ⟨false, 325481, 500000⟩, qBudget := ⟨24573, 40000⟩ },
    { a := ⟨false, 58731, 62500⟩, fPlus := ⟨false, 5737, 31250⟩, fMinus := ⟨false, 325481, 500000⟩, qBudget := ⟨642947, 1000000⟩ },
    { a := ⟨false, 813643, 1000000⟩, fPlus := ⟨false, 90891, 500000⟩, fMinus := ⟨false, 131271, 200000⟩, qBudget := ⟨620331, 1000000⟩ },
    { a := ⟨false, 860149, 1000000⟩, fPlus := ⟨false, 90891, 500000⟩, fMinus := ⟨false, 131271, 200000⟩, qBudget := ⟨324613, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 116753, 1000000⟩, ⟨false, 68647, 250000⟩)),
    useAlloc := false }

private def sqN_bn_p39 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_bn_p39_eq :
    sqN_bn_p39 = sqrtCheckedF (DInterval.ofNat spec_bn_p39.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p39 : ProbSlabCache :=
  { n := 14, pL := ⟨39, 100⟩, pU := ⟨40, 100⟩,
    massTbl := [(⟨false, 903477299768181⟩, ⟨false, 1138721262511280⟩), (⟨false, 8432454797836342⟩, ⟨false, 10192488677559986⟩), (⟨false, 36540637457290876⟩, ⟨false, 42357309504286140⟩), (⟨false, 97441699886108760⟩, ⟨false, 108323611191289312⟩), (⟨false, 178643116457866060⟩, ⟨false, 190454218037144061⟩), (⟨false, 238190821943820746⟩, ⟨false, 243531623063889160⟩), (⟨false, 233550818839956618⟩, ⟨false, 238190821943822748⟩), (⟨false, 170650715405306136⟩, ⟨false, 181478721481007808⟩), (⟨false, 95466486282066900⟩, ⟨false, 105862587530588889⟩), (⟨false, 40690633497273760⟩, ⟨false, 47050038902484618⟩), (⟨false, 13007661527816956⟩, ⟨false, 15683346300828206⟩), (⟨false, 3024135914067632⟩, ⟨false, 3802023345655444⟩), (⟨false, 483365986264889⟩, ⟨false, 633670557609271⟩), (⟨false, 47544195370308⟩, ⟨false, 64991852062508⟩), (⟨false, 2171222036817⟩, ⟨false, 3094850098214⟩)],
    cumHiTbl := [⟨false, 1138721262511280⟩, ⟨false, 11331209940071266⟩, ⟨false, 53688519444357406⟩, ⟨false, 162012130635646718⟩, ⟨false, 352466348672790779⟩, ⟨false, 595997971736679939⟩, ⟨false, 829548790576639560⟩, ⟨false, 1000199505981949128⟩, ⟨false, 1095665992264019031⟩, ⟨false, 1136356625761294793⟩, ⟨false, 1149364287289112750⟩, ⟨false, 1152388423203180746⟩, ⟨false, 1152871789189445726⟩, ⟨false, 1152919333384816062⟩, ⟨false, 1152921504606852881⟩],
    cdfMidTbl := [⟨⟨false, 1014787210175551⟩, ⟨false, 1014787210175552⟩⟩, ⟨⟨false, 10290445511449587⟩, ⟨false, 10290445511449616⟩⟩, ⟨⟨false, 49654499542062990⟩, ⟨false, 49654499542063110⟩⟩, ⟨⟨false, 152456491886474714⟩, ⟨false, 152456491886475198⟩⟩, ⟨⟨false, 337032796323031747⟩, ⟨false, 337032796323033232⟩⟩, ⟨⟨false, 578049788893081443⟩, ⟨false, 578049788893084930⟩⟩, ⟨⟨false, 814087091533996218⟩, ⟨false, 814087091534002708⟩⟩, ⟨⟨false, 990209376385304442⟩, ⟨false, 990209376385314364⟩⟩, ⟨⟨false, 1090824689941887267⟩, ⟨false, 1090824689941900192⟩⟩, ⟨⟨false, 1134618683170372767⟩, ⟨false, 1134618683170387694⟩⟩, ⟨⟨false, 1148915069389588868⟩, ⟨false, 1148915069389604796⟩⟩, ⟨⟨false, 1152309252744414040⟩, ⟨false, 1152309252744430332⟩⟩, ⟨⟨false, 1152863262011007368⟩, ⟨false, 1152863262011023751⟩⟩, ⟨⟨false, 1152918909477073308⟩, ⟨false, 1152918909477089719⟩⟩, ⟨⟨false, 1152921504606836714⟩, ⟨false, 1152921504606853126⟩⟩] }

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
      spec_bn_p39.rootBoxShift t_bn_p39_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_6 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))))))))

private theorem ok_bn_p39_6 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_7 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_bn_p39_7 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨421739, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_8 : SlimCountTreeJ :=
  (.split 0 (.leafRhoFloor ⟨25776585, 1000000000⟩ ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩) .leafRhoVarEmpty)

private theorem ok_bn_p39_8 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨421739, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_8 = true := by
  prawitz_kernel_rfl

private def pc_bn_p39_9 : ProbSlabCache :=
  { n := 14, pL := ⟨78, 200⟩, pU := ⟨79, 200⟩,
    massTbl := [(⟨false, 1014787210175551⟩, ⟨false, 1138721262511280⟩), (⟨false, 9275658301274036⟩, ⟨false, 10192488677559986⟩), (⟨false, 39364054030613403⟩, ⟨false, 42357309504286140⟩), (⟨false, 102801992344411724⟩, ⟨false, 108323611191289312⟩), (⟨false, 184576304436557033⟩, ⟨false, 190454218037144061⟩), (⟨false, 241016992570049696⟩, ⟨false, 243531623063889160⟩), (⟨false, 233550818839956618⟩, ⟨false, 236037302640917778⟩), (⟨false, 170650715405306136⟩, ⟨false, 176122284851311656⟩), (⟨false, 95466486282066900⟩, ⟨false, 100615313556585828⟩), (⟨false, 40690633497273760⟩, ⟨false, 43793993228487502⟩), (⟨false, 13007661527816956⟩, ⟨false, 14296386219217102⟩), (⟨false, 3024135914067632⟩, ⟨false, 3394183354825536⟩), (⟨false, 483365986264889⟩, ⟨false, 554009266593419⟩), (⟨false, 47544195370308⟩, ⟨false, 55647466065968⟩), (⟨false, 2171222036817⟩, ⟨false, 2595129763407⟩)],
    cumHiTbl := [⟨false, 1138721262511280⟩, ⟨false, 11331209940071266⟩, ⟨false, 53688519444357406⟩, ⟨false, 162012130635646718⟩, ⟨false, 352466348672790779⟩, ⟨false, 595997971736679939⟩, ⟨false, 829548790576639560⟩, ⟨false, 1000199505981949128⟩, ⟨false, 1095665992264019031⟩, ⟨false, 1136356625761294793⟩, ⟨false, 1149364287289112750⟩, ⟨false, 1152388423203180746⟩, ⟨false, 1152871789189445726⟩, ⟨false, 1152919333384816062⟩, ⟨false, 1152921504606852881⟩],
    cdfMidTbl := [⟨⟨false, 1075097103074833⟩, ⟨false, 1075097103074835⟩⟩, ⟨⟨false, 10799637977801091⟩, ⟨false, 10799637977801121⟩⟩, ⟨⟨false, 51638707782978644⟩, ⟨false, 51638707782978765⟩⟩, ⟨⟨false, 157181653616935548⟩, ⟨false, 157181653616936033⟩⟩, ⟨⟨false, 344704974044140310⟩, ⟨false, 344704974044141796⟩⟩, ⟨⟨false, 587019058876001352⟩, ⟨false, 587019058876004840⟩⟩, ⟨⟨false, 821854313929100052⟩, ⟨false, 821854313929106543⟩⟩, ⟨⟨false, 995254126008284028⟩, ⟨false, 995254126008293951⟩⟩, ⟨⟨false, 1093282106190908520⟩, ⟨false, 1093282106190921446⟩⟩, ⟨⟨false, 1135505406297003628⟩, ⟨false, 1135505406297018556⟩⟩, ⟨⟨false, 1149145443574075834⟩, ⟨false, 1149145443574091763⟩⟩, ⟨⟨false, 1152350061385523978⟩, ⟨false, 1152350061385540271⟩⟩, ⟨⟨false, 1152867679694574730⟩, ⟨false, 1152867679694591114⟩⟩, ⟨⟨false, 1152919130200760844⟩, ⟨false, 1152919130200777256⟩⟩, ⟨⟨false, 1152921504606837040⟩, ⟨false, 1152921504606853453⟩⟩] }

private theorem pc_bn_p39_9_eq :
    pc_bn_p39_9 = buildProbSlabCache spec_bn_p39.n ⟨78, 200⟩ ⟨79, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p39_10 : ProbSlabCache :=
  { n := 14, pL := ⟨79, 200⟩, pU := ⟨80, 200⟩,
    massTbl := [(⟨false, 903477299768181⟩, ⟨false, 1014787210175552⟩), (⟨false, 8432454797836342⟩, ⟨false, 9275658301274064⟩), (⟨false, 36540637457290876⟩, ⟨false, 39364054030613494⟩), (⟨false, 97441699886108760⟩, ⟨false, 102801992344412088⟩), (⟨false, 178643116457866060⟩, ⟨false, 184576304436558034⟩), (⟨false, 238190821943820746⟩, ⟨false, 241016992570051698⟩), (⟨false, 236037302640914775⟩, ⟨false, 238190821943822748⟩), (⟨false, 176122284851308224⟩, ⟨false, 181478721481007808⟩), (⟨false, 100615313556582825⟩, ⟨false, 105862587530588889⟩), (⟨false, 43793993228485500⟩, ⟨false, 47050038902484618⟩), (⟨false, 14296386219216101⟩, ⟨false, 15683346300828206⟩), (⟨false, 3394183354825172⟩, ⟨false, 3802023345655444⟩), (⟨false, 554009266593328⟩, ⟨false, 633670557609271⟩), (⟨false, 55647466065940⟩, ⟨false, 64991852062508⟩), (⟨false, 2595129763406⟩, ⟨false, 3094850098214⟩)],
    cumHiTbl := [⟨false, 1014787210175552⟩, ⟨false, 10290445511449616⟩, ⟨false, 49654499542063110⟩, ⟨false, 152456491886475198⟩, ⟨false, 337032796323033232⟩, ⟨false, 578049788893084930⟩, ⟨false, 814087091534002708⟩, ⟨false, 990209376385314364⟩, ⟨false, 1090824689941900192⟩, ⟨false, 1134618683170387694⟩, ⟨false, 1148915069389604796⟩, ⟨false, 1152309252744430332⟩, ⟨false, 1152863262011023751⟩, ⟨false, 1152918909477089719⟩, ⟨false, 1152921504606853126⟩],
    cdfMidTbl := [⟨⟨false, 957631575256438⟩, ⟨false, 957631575256439⟩⟩, ⟨⟨false, 9802809527625028⟩, ⟨false, 9802809527625043⟩⟩, ⟨⟨false, 47734309169836385⟩, ⟨false, 47734309169836491⟩⟩, ⟨⟨false, 147835694117746913⟩, ⟨false, 147835694117747383⟩⟩, ⟨⟨false, 329451173654982657⟩, ⟨false, 329451173654984128⟩⟩, ⟨⟨false, 569093175699966195⟩, ⟨false, 569093175699969668⟩⟩, ⟨⟨false, 806249264860663902⟩, ⟨false, 806249264860670378⟩⟩, ⟨⟨false, 985065237245017206⟩, ⟨false, 985065237245030546⟩⟩, ⟨⟨false, 1088292507610052022⟩, ⟨false, 1088292507610068365⟩⟩, ⟨⟨false, 1133695373413759434⟩, ⟨false, 1133695373413777779⟩⟩, ⟨⟨false, 1148672667319961061⟩, ⟨false, 1148672667319981408⟩⟩, ⟨⟨false, 1152265861934953225⟩, ⟨false, 1152265861934973936⟩⟩, ⟨⟨false, 1152858515403608564⟩, ⟨false, 1152858515403629366⟩⟩, ⟨⟨false, 1152918669825259496⟩, ⟨false, 1152918669825280326⟩⟩, ⟨⟨false, 1152921504606837000⟩, ⟨false, 1152921504606857831⟩⟩] }

private theorem pc_bn_p39_10_eq :
    pc_bn_p39_10 = buildProbSlabCache spec_bn_p39.n ⟨79, 200⟩ ⟨80, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p39_11 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p39_11 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨421739, 16000000⟩, lamU := ⟨843478, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_12 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p39_12 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨421739, 16000000⟩, lamU := ⟨843478, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_12 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_13 : SlimCountTreeJ := .split 0 t_bn_p39_11 t_bn_p39_12

private theorem ok_bn_p39_13 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 16000000⟩, lamU := ⟨843478, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_13 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨421739, 16000000⟩, lamU := ⟨843478, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨421739, 16000000⟩, lamU := ⟨843478, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_11 ok_bn_p39_12

private def t_bn_p39_14 : SlimCountTreeJ := .split 1 t_bn_p39_8 t_bn_p39_13

private theorem ok_bn_p39_14 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨421739, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨421739, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 16000000⟩, lamU := ⟨843478, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_8 ok_bn_p39_13

private def t_bn_p39_15 : SlimCountTreeJ := .split 3 t_bn_p39_7 t_bn_p39_14

private theorem ok_bn_p39_15 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨421739, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨421739, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨421739, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_7 ok_bn_p39_14

private def t_bn_p39_16 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p39_16 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_17 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_17 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 32000000⟩, lamU := ⟨2108695, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_17 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_18 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p39_18 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 32000000⟩, lamU := ⟨2530434, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_18 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_19 : SlimCountTreeJ := .split 1 t_bn_p39_17 t_bn_p39_18

private theorem ok_bn_p39_19 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 32000000⟩, lamU := ⟨2108695, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 32000000⟩, lamU := ⟨2530434, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_17 ok_bn_p39_18

private def t_bn_p39_20 : SlimCountTreeJ := .split 3 t_bn_p39_16 t_bn_p39_19

private theorem ok_bn_p39_20 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_16 ok_bn_p39_19

private def t_bn_p39_21 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))))

private theorem ok_bn_p39_21 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_22 : SlimCountTreeJ := .split 0 t_bn_p39_20 t_bn_p39_21

private theorem ok_bn_p39_22 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_22 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_20 ok_bn_p39_21

private def t_bn_p39_23 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_23 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_24 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_24 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_24 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_25 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p39_25 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_25 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_26 : SlimCountTreeJ := .split 3 t_bn_p39_24 t_bn_p39_25

private theorem ok_bn_p39_26 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_24 ok_bn_p39_25

private def t_bn_p39_27 : SlimCountTreeJ := .split 2 t_bn_p39_23 t_bn_p39_26

private theorem ok_bn_p39_27 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_23 ok_bn_p39_26

private def t_bn_p39_28 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_28 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_29 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_29 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_29 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_30 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p39_30 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_30 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_31 : SlimCountTreeJ := .split 3 t_bn_p39_29 t_bn_p39_30

private theorem ok_bn_p39_31 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_29 ok_bn_p39_30

private def t_bn_p39_32 : SlimCountTreeJ := .split 2 t_bn_p39_28 t_bn_p39_31

private theorem ok_bn_p39_32 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_28 ok_bn_p39_31

private def t_bn_p39_33 : SlimCountTreeJ := .split 0 t_bn_p39_27 t_bn_p39_32

private theorem ok_bn_p39_33 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_33 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_27 ok_bn_p39_32

private def t_bn_p39_34 : SlimCountTreeJ := .split 1 t_bn_p39_22 t_bn_p39_33

private theorem ok_bn_p39_34 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_22 ok_bn_p39_33

private def t_bn_p39_35 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p39_35 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_35 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_36 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 5, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p39_36 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_36 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_37 : SlimCountTreeJ := .split 3 t_bn_p39_35 t_bn_p39_36

private theorem ok_bn_p39_37 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_35 ok_bn_p39_36

private def t_bn_p39_38 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_38 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_38 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_39 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 7, true⟩)))))

private theorem ok_bn_p39_39 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_40 : SlimCountTreeJ := .split 3 t_bn_p39_38 t_bn_p39_39

private theorem ok_bn_p39_40 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_40 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_38 ok_bn_p39_39

private def t_bn_p39_41 : SlimCountTreeJ := .split 0 t_bn_p39_37 t_bn_p39_40

private theorem ok_bn_p39_41 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_41 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_37 ok_bn_p39_40

private def t_bn_p39_42 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p39_42 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_43 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p39_43 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_43 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_44 : SlimCountTreeJ := .split 2 t_bn_p39_42 t_bn_p39_43

private theorem ok_bn_p39_44 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_42 ok_bn_p39_43

private def t_bn_p39_45 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p39_45 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_45 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_46 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩))))

private theorem ok_bn_p39_46 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_46 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_47 : SlimCountTreeJ := .split 2 t_bn_p39_45 t_bn_p39_46

private theorem ok_bn_p39_47 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_45 ok_bn_p39_46

private def t_bn_p39_48 : SlimCountTreeJ := .split 0 t_bn_p39_44 t_bn_p39_47

private theorem ok_bn_p39_48 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_48 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_44 ok_bn_p39_47

private def t_bn_p39_49 : SlimCountTreeJ := .split 1 t_bn_p39_41 t_bn_p39_48

private theorem ok_bn_p39_49 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_49 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_41 ok_bn_p39_48

private def t_bn_p39_50 : SlimCountTreeJ := .split 3 t_bn_p39_34 t_bn_p39_49

private theorem ok_bn_p39_50 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_34 ok_bn_p39_49

private def t_bn_p39_51 : SlimCountTreeJ := .split 1 t_bn_p39_15 t_bn_p39_50

private theorem ok_bn_p39_51 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨421739, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_15 ok_bn_p39_50

private def t_bn_p39_52 : SlimCountTreeJ := .split 3 t_bn_p39_6 t_bn_p39_51

private theorem ok_bn_p39_52 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_6 ok_bn_p39_51

private def t_bn_p39_53 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_53 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_53 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_54 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_54 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_54 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_55 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_55 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨3373912, 32000000⟩, lamU := ⟨3795651, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_55 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_56 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p39_56 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨3795651, 32000000⟩, lamU := ⟨4217390, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_57 : SlimCountTreeJ := .split 1 t_bn_p39_55 t_bn_p39_56

private theorem ok_bn_p39_57 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_57 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨3373912, 32000000⟩, lamU := ⟨3795651, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨3795651, 32000000⟩, lamU := ⟨4217390, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_55 ok_bn_p39_56

private def t_bn_p39_58 : SlimCountTreeJ := .split 3 t_bn_p39_54 t_bn_p39_57

private theorem ok_bn_p39_58 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_58 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_54 ok_bn_p39_57

private def t_bn_p39_59 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p39_59 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_59 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_60 : SlimCountTreeJ := .split 2 t_bn_p39_58 t_bn_p39_59

private theorem ok_bn_p39_60 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_60 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_58 ok_bn_p39_59

private def t_bn_p39_61 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))))

private theorem ok_bn_p39_61 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_61 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_62 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p39_62 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_62 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_63 : SlimCountTreeJ := .split 2 t_bn_p39_61 t_bn_p39_62

private theorem ok_bn_p39_63 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_63 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_61 ok_bn_p39_62

private def t_bn_p39_64 : SlimCountTreeJ := .split 0 t_bn_p39_60 t_bn_p39_63

private theorem ok_bn_p39_64 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_64 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_60 ok_bn_p39_63

private def t_bn_p39_65 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_65 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_65 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_66 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p39_66 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_66 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_67 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p39_67 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_67 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_68 : SlimCountTreeJ := .split 1 t_bn_p39_66 t_bn_p39_67

private theorem ok_bn_p39_68 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_68 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_66 ok_bn_p39_67

private def t_bn_p39_69 : SlimCountTreeJ := .split 3 t_bn_p39_65 t_bn_p39_68

private theorem ok_bn_p39_69 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_69 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_65 ok_bn_p39_68

private def t_bn_p39_70 : SlimCountTreeJ :=
  (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 1 (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) .leafJointInward) (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_70 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_70 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_71 : SlimCountTreeJ := .split 2 t_bn_p39_69 t_bn_p39_70

private theorem ok_bn_p39_71 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_71 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_69 ok_bn_p39_70

private def t_bn_p39_72 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_72 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_72 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_73 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_73 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_73 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_74 : SlimCountTreeJ := .split 3 t_bn_p39_72 t_bn_p39_73

private theorem ok_bn_p39_74 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_72 ok_bn_p39_73

private def t_bn_p39_75 : SlimCountTreeJ :=
  (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)))) (.split 1 (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)))) (.split 0 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) .leafJointInward))))

private theorem ok_bn_p39_75 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_75 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_76 : SlimCountTreeJ := .split 2 t_bn_p39_74 t_bn_p39_75

private theorem ok_bn_p39_76 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_76 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_74 ok_bn_p39_75

private def t_bn_p39_77 : SlimCountTreeJ := .split 0 t_bn_p39_71 t_bn_p39_76

private theorem ok_bn_p39_77 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_77 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_71 ok_bn_p39_76

private def t_bn_p39_78 : SlimCountTreeJ := .split 1 t_bn_p39_64 t_bn_p39_77

private theorem ok_bn_p39_78 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_78 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_64 ok_bn_p39_77

private def t_bn_p39_79 : SlimCountTreeJ := .split 3 t_bn_p39_53 t_bn_p39_78

private theorem ok_bn_p39_79 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_53 ok_bn_p39_78

private def t_bn_p39_80 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_80 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_80 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_81 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_81 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_81 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_82 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) .leafJointInward))

private theorem ok_bn_p39_82 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_82 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_83 : SlimCountTreeJ := .split 1 t_bn_p39_81 t_bn_p39_82

private theorem ok_bn_p39_83 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_83 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_81 ok_bn_p39_82

private def t_bn_p39_84 : SlimCountTreeJ := .split 3 t_bn_p39_80 t_bn_p39_83

private theorem ok_bn_p39_84 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_84 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_80 ok_bn_p39_83

private def t_bn_p39_85 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_85 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_85 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_86 : SlimCountTreeJ := .split 2 t_bn_p39_84 t_bn_p39_85

private theorem ok_bn_p39_86 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_86 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_84 ok_bn_p39_85

private def t_bn_p39_87 : SlimCountTreeJ := .split 1 t_bn_p39_79 t_bn_p39_86

private theorem ok_bn_p39_87 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_87 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_79 ok_bn_p39_86

private def t_bn_p39_88 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.ownSingle 8)⟩, [], [4], 1, true⟩))))))

private theorem ok_bn_p39_88 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_88 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_89 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_89 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_89 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_90 : SlimCountTreeJ := .split 3 t_bn_p39_88 t_bn_p39_89

private theorem ok_bn_p39_90 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_90 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_88 ok_bn_p39_89

private def t_bn_p39_91 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_91 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨3373912, 32000000⟩, lamU := ⟨3795651, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_91 = true := by
  prawitz_kernel_rfl

private def pc_bn_p39_92 : ProbSlabCache :=
  { n := 14, pL := ⟨156, 400⟩, pU := ⟨157, 400⟩,
    massTbl := [(⟨false, 1075097103074833⟩, ⟨false, 1138721262511280⟩), (⟨false, 9724540874726258⟩, ⟨false, 10192488677559986⟩), (⟨false, 40839069805177553⟩, ⟨false, 42357309504286140⟩), (⟨false, 105542945833956904⟩, ⟨false, 108323611191289312⟩), (⟨false, 187523320427204762⟩, ⟨false, 190454218037144061⟩), (⟨false, 242314084831861042⟩, ⟨false, 243531623063889160⟩), (⟨false, 233550818839956618⟩, ⟨false, 234835255053101703⟩), (⟨false, 170650715405306136⟩, ⟨false, 173399812079187408⟩), (⟨false, 95466486282066900⟩, ⟨false, 98027980182627495⟩), (⟨false, 40690633497273760⟩, ⟨false, 42223300106097110⟩), (⟨false, 13007661527816956⟩, ⟨false, 13640037277073207⟩), (⟨false, 3024135914067632⟩, ⟨false, 3204617811448508⟩), (⟨false, 483365986264889⟩, ⟨false, 517618309050843⟩), (⟨false, 47544195370308⟩, ⟨false, 51450506186142⟩), (⟨false, 2171222036817⟩, ⟨false, 2374406076197⟩)],
    cumHiTbl := [⟨false, 1138721262511280⟩, ⟨false, 11331209940071266⟩, ⟨false, 53688519444357406⟩, ⟨false, 162012130635646718⟩, ⟨false, 352466348672790779⟩, ⟨false, 595997971736679939⟩, ⟨false, 829548790576639560⟩, ⟨false, 1000199505981949128⟩, ⟨false, 1095665992264019031⟩, ⟨false, 1136356625761294793⟩, ⟨false, 1149364287289112750⟩, ⟨false, 1152388423203180746⟩, ⟨false, 1152871789189445726⟩, ⟨false, 1152919333384816062⟩, ⟨false, 1152921504606852881⟩],
    cdfMidTbl := [⟨⟨false, 1106484613098445⟩, ⟨false, 1106484613098447⟩⟩, ⟨⟨false, 11062574088657749⟩, ⟨false, 11062574088657779⟩⟩, ⟨⟨false, 52655313386451251⟩, ⟨false, 52655313386451372⟩⟩, ⟨⟨false, 159583669856343299⟩, ⟨false, 159583669856343784⟩⟩, ⟨⟨false, 348574599695069314⟩, ⟨false, 348574599695070800⟩⟩, ⟨⟨false, 591507499241356264⟩, ⟨false, 591507499241359752⟩⟩, ⟨⟨false, 825710777140703020⟩, ⟨false, 825710777140709511⟩⟩, ⟨⟨false, 997739233538463268⟩, ⟨false, 997739233538473191⟩⟩, ⟨⟨false, 1094483162688230167⟩, ⟨false, 1094483162688243093⟩⟩, ⟨⟨false, 1135935386950895383⟩, ⟨false, 1135935386950910311⟩⟩, ⟨⟨false, 1149256276267337090⟩, ⟨false, 1149256276267353019⟩⟩, ⟨⟨false, 1152369539926882402⟩, ⟨false, 1152369539926898695⟩⟩, ⟨⟨false, 1152869771716121402⟩, ⟨false, 1152869771716137877⟩⟩, ⟨⟨false, 1152919233902200008⟩, ⟨false, 1152919233902216497⟩⟩, ⟨⟨false, 1152921504606841047⟩, ⟨false, 1152921504606857537⟩⟩] }

private theorem pc_bn_p39_92_eq :
    pc_bn_p39_92 = buildProbSlabCache spec_bn_p39.n ⟨156, 400⟩ ⟨157, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p39_93 : ProbSlabCache :=
  { n := 14, pL := ⟨157, 400⟩, pU := ⟨158, 400⟩,
    massTbl := [(⟨false, 1014787210175551⟩, ⟨false, 1075097103074834⟩), (⟨false, 9275658301274036⟩, ⟨false, 9724540874726286⟩), (⟨false, 39364054030613403⟩, ⟨false, 40839069805177644⟩), (⟨false, 102801992344411724⟩, ⟨false, 105542945833957268⟩), (⟨false, 184576304436557033⟩, ⟨false, 187523320427205763⟩), (⟨false, 241016992570049696⟩, ⟨false, 242314084831863044⟩), (⟨false, 234835255053098700⟩, ⟨false, 236037302640917778⟩), (⟨false, 173399812079183976⟩, ⟨false, 176122284851311656⟩), (⟨false, 98027980182624492⟩, ⟨false, 100615313556585828⟩), (⟨false, 42223300106095108⟩, ⟨false, 43793993228487502⟩), (⟨false, 13640037277072206⟩, ⟨false, 14296386219217102⟩), (⟨false, 3204617811448144⟩, ⟨false, 3394183354825536⟩), (⟨false, 517618309050752⟩, ⟨false, 554009266593419⟩), (⟨false, 51450506186114⟩, ⟨false, 55647466065968⟩), (⟨false, 2374406076196⟩, ⟨false, 2595129763407⟩)],
    cumHiTbl := [⟨false, 1075097103074834⟩, ⟨false, 10799637977801120⟩, ⟨false, 51638707782978764⟩, ⟨false, 157181653616936032⟩, ⟨false, 344704974044141795⟩, ⟨false, 587019058876004839⟩, ⟨false, 821854313929106542⟩, ⟨false, 995254126008293950⟩, ⟨false, 1093282106190921445⟩, ⟨false, 1135505406297018555⟩, ⟨false, 1149145443574091762⟩, ⟨false, 1152350061385540270⟩, ⟨false, 1152867679694591113⟩, ⟨false, 1152919130200777255⟩, ⟨false, 1152921504606853452⟩],
    cdfMidTbl := [⟨⟨false, 1044538043936971⟩, ⟨false, 1044538043936973⟩⟩, ⟨⟨false, 10542296340353557⟩, ⟨false, 10542296340353573⟩⟩, ⟨⟨false, 50638502756668879⟩, ⟨false, 50638502756669077⟩⟩, ⟨⟨false, 154805966848539695⟩, ⟨false, 154805966848540257⟩⟩, ⟨⟨false, 340857648847679652⟩, ⟨false, 340857648847681215⟩⟩, ⟨⟨false, 582533029588830008⟩, ⟨false, 582533029588833573⟩⟩, ⟨⟨false, 817979663403660446⟩, ⟨false, 817979663403670017⟩⟩, ⟨⟨false, 992744175101268278⟩, ⟨false, 992744175101281281⟩⟩, ⟨⟨false, 1092062666929418873⟩, ⟨false, 1092062666929434879⟩⟩, ⟨⟨false, 1135066549989030347⟩, ⟨false, 1135066549989048355⟩⟩, ⟨⟨false, 1149031728508388413⟩, ⟨false, 1149031728508407422⟩⟩, ⟨⟨false, 1152329971232735165⟩, ⟨false, 1152329971232754902⟩⟩, ⟨⟨false, 1152865510644162640⟩, ⟨false, 1152865510644182468⟩⟩, ⟨⟨false, 1152919022115883382⟩, ⟨false, 1152919022115903224⟩⟩, ⟨⟨false, 1152921504606839499⟩, ⟨false, 1152921504606859342⟩⟩] }

private theorem pc_bn_p39_93_eq :
    pc_bn_p39_93 = buildProbSlabCache spec_bn_p39.n ⟨157, 400⟩ ⟨158, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p39_94 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 0 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_94 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_92 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨3795651, 32000000⟩, lamU := ⟨4217390, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_94 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_95 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_95 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_93 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨3795651, 32000000⟩, lamU := ⟨4217390, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_95 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_96 : SlimCountTreeJ := .split 0 t_bn_p39_94 t_bn_p39_95

private theorem ok_bn_p39_96 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨3795651, 32000000⟩, lamU := ⟨4217390, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_96 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨3795651, 32000000⟩, lamU := ⟨4217390, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨3795651, 32000000⟩, lamU := ⟨4217390, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_92_eq pc_bn_p39_93_eq ok_bn_p39_94 ok_bn_p39_95

private def t_bn_p39_97 : SlimCountTreeJ := .split 1 t_bn_p39_91 t_bn_p39_96

private theorem ok_bn_p39_97 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_97 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨3373912, 32000000⟩, lamU := ⟨3795651, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨3795651, 32000000⟩, lamU := ⟨4217390, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_91 ok_bn_p39_96

private def t_bn_p39_98 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19834186], [0, 0, 0, 18834499], [0, 0, 0, 17834812], [0, 0, 0, 16835125], [0, 0, 0, 15835437]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p39_98 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_98 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_99 : SlimCountTreeJ := .split 3 t_bn_p39_97 t_bn_p39_98

private theorem ok_bn_p39_99 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_99 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_97 ok_bn_p39_98

private def t_bn_p39_100 : SlimCountTreeJ := .split 2 t_bn_p39_90 t_bn_p39_99

private theorem ok_bn_p39_100 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_100 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_90 ok_bn_p39_99

private def t_bn_p39_101 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.ownSingle 9)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.ownSingle 8)⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_101 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_101 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_102 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.ownSingle 8)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_102 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_102 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_103 : SlimCountTreeJ := .split 3 t_bn_p39_101 t_bn_p39_102

private theorem ok_bn_p39_103 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_103 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_101 ok_bn_p39_102

private def t_bn_p39_104 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_104 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨3373912, 32000000⟩, lamU := ⟨3795651, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_104 = true := by
  prawitz_kernel_rfl

private def pc_bn_p39_105 : ProbSlabCache :=
  { n := 14, pL := ⟨158, 400⟩, pU := ⟨159, 400⟩,
    massTbl := [(⟨false, 957631575256438⟩, ⟨false, 1014787210175552⟩), (⟨false, 8845177952368590⟩, ⟨false, 9275658301274064⟩), (⟨false, 37931499642211357⟩, ⟨false, 39364054030613494⟩), (⟨false, 100101384947910528⟩, ⟨false, 102801992344412088⟩), (⟨false, 181615479537235744⟩, ⟨false, 184576304436558034⟩), (⟨false, 239642002044983538⟩, ⟨false, 241016992570051698⟩), (⟨false, 236037302640914775⟩, ⟨false, 237156089160700710⟩), (⟨false, 176122284851308224⟩, ⟨false, 178815972384360168⟩), (⟨false, 100615313556582825⟩, ⟨false, 103227270365037819⟩), (⟨false, 43793993228485500⟩, ⟨false, 45402865803709414⟩), (⟨false, 14296386219216101⟩, ⟨false, 14977293906203629⟩), (⟨false, 3394183354825172⟩, ⟨false, 3593194614992528⟩), (⟨false, 554009266593328⟩, ⟨false, 592653468655430⟩), (⟨false, 55647466065940⟩, ⟨false, 60154421650960⟩), (⟨false, 2595129763406⟩, ⟨false, 2834781577505⟩)],
    cumHiTbl := [⟨false, 1014787210175552⟩, ⟨false, 10290445511449616⟩, ⟨false, 49654499542063110⟩, ⟨false, 152456491886475198⟩, ⟨false, 337032796323033232⟩, ⟨false, 578049788893084930⟩, ⟨false, 814087091534002708⟩, ⟨false, 990209376385314364⟩, ⟨false, 1090824689941900192⟩, ⟨false, 1134618683170387694⟩, ⟨false, 1148915069389604796⟩, ⟨false, 1152309252744430332⟩, ⟨false, 1152863262011023751⟩, ⟨false, 1152918909477089719⟩, ⟨false, 1152921504606853126⟩],
    cdfMidTbl := [⟨⟨false, 985824829836640⟩, ⟨false, 985824829836641⟩⟩, ⟨⟨false, 10043983411234160⟩, ⟨false, 10043983411234189⟩⟩, ⟨⟨false, 48686500506409335⟩, ⟨false, 48686500506409455⟩⟩, ⟨⟨false, 150133108532666283⟩, ⟨false, 150133108532666767⟩⟩, ⟨⟨false, 333230583785024950⟩, ⟨false, 333230583785026435⟩⟩, ⟨⟨false, 573569712791227176⟩, ⟨false, 573569712791230663⟩⟩, ⟨⟨false, 810176867744538318⟩, ⟨false, 810176867744544808⟩⟩, ⟨⟨false, 987649729312594086⟩, ⟨false, 987649729312604008⟩⟩, ⟨⟨false, 1089568021191350439⟩, ⟨false, 1089568021191363364⟩⟩, ⟨⟨false, 1134161669949895325⟩, ⟨false, 1134161669949910252⟩⟩, ⟨⟨false, 1148795403548713659⟩, ⟨false, 1148795403548729587⟩⟩, ⟨⟨false, 1152287888811898395⟩, ⟨false, 1152287888811914687⟩⟩, ⟨⟨false, 1152860931166157952⟩, ⟨false, 1152860931166174426⟩⟩, ⟨⟨false, 1152918792107804796⟩, ⟨false, 1152918792107821298⟩⟩, ⟨⟨false, 1152921504606843845⟩, ⟨false, 1152921504606860348⟩⟩] }

private theorem pc_bn_p39_105_eq :
    pc_bn_p39_105 = buildProbSlabCache spec_bn_p39.n ⟨158, 400⟩ ⟨159, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p39_106 : ProbSlabCache :=
  { n := 14, pL := ⟨159, 400⟩, pU := ⟨160, 400⟩,
    massTbl := [(⟨false, 903477299768181⟩, ⟨false, 957631575256439⟩), (⟨false, 8432454797836342⟩, ⟨false, 8845177952368604⟩), (⟨false, 36540637457290876⟩, ⟨false, 37931499642211448⟩), (⟨false, 97441699886108760⟩, ⟨false, 100101384947910892⟩), (⟨false, 178643116457866060⟩, ⟨false, 181615479537236745⟩), (⟨false, 238190821943820746⟩, ⟨false, 239642002044985540⟩), (⟨false, 237156089160697707⟩, ⟨false, 238190821943822748⟩), (⟨false, 178815972384353304⟩, ⟨false, 181478721481007808⟩), (⟨false, 103227270365034816⟩, ⟨false, 105862587530588889⟩), (⟨false, 45402865803707412⟩, ⟨false, 47050038902484618⟩), (⟨false, 14977293906201627⟩, ⟨false, 15683346300828206⟩), (⟨false, 3593194614992164⟩, ⟨false, 3802023345655444⟩), (⟨false, 592653468655339⟩, ⟨false, 633670557609271⟩), (⟨false, 60154421650932⟩, ⟨false, 64991852062508⟩), (⟨false, 2834781577504⟩, ⟨false, 3094850098214⟩)],
    cumHiTbl := [⟨false, 957631575256439⟩, ⟨false, 9802809527625043⟩, ⟨false, 47734309169836491⟩, ⟨false, 147835694117747383⟩, ⟨false, 329451173654984128⟩, ⟨false, 569093175699969668⟩, ⟨false, 806249264860670378⟩, ⟨false, 985065237245030546⟩, ⟨false, 1088292507610068365⟩, ⟨false, 1133695373413777779⟩, ⟨false, 1148672667319981408⟩, ⟨false, 1152265861934973936⟩, ⟨false, 1152858515403629366⟩, ⟨false, 1152918669825280326⟩, ⟨false, 1152921504606857831⟩],
    cdfMidTbl := [⟨⟨false, 930188553966722⟩, ⟨false, 930188553966723⟩⟩, ⟨⟨false, 9566824899113042⟩, ⟨false, 9566824899113057⟩⟩, ⟨⟨false, 46797730224811308⟩, ⟨false, 46797730224811414⟩⟩, ⟨⟨false, 145564123562838268⟩, ⟨false, 145564123562838738⟩⟩, ⟨⟨false, 325694723470913084⟩, ⟨false, 325694723470914555⟩⟩, ⟨⟨false, 564620550376010416⟩, ⟨false, 564620550376013889⟩⟩, ⟨⟨false, 802304559053950240⟩, ⟨false, 802304559053956716⟩⟩, ⟨⟨false, 982455907478689360⟩, ⟨false, 982455907478699268⟩⟩, ⟨⟨false, 1086997997144083741⟩, ⟨false, 1086997997144096652⟩⟩, ⟨⟨false, 1133219655637862509⟩, ⟨false, 1133219655637877422⟩⟩, ⟨⟨false, 1148546796032368449⟩, ⟨false, 1148546796032384363⟩⟩, ⟨⟨false, 1152243154214827209⟩, ⟨false, 1152243154214843487⟩⟩, ⟨⟨false, 1152856011938426148⟩, ⟨false, 1152856011938442517⟩⟩, ⟨⟨false, 1152918542440210262⟩, ⟨false, 1152918542440226659⟩⟩, ⟨⟨false, 1152921504606837695⟩, ⟨false, 1152921504606854093⟩⟩] }

private theorem pc_bn_p39_106_eq :
    pc_bn_p39_106 = buildProbSlabCache spec_bn_p39.n ⟨159, 400⟩ ⟨160, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p39_107 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_107 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_105 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨3795651, 32000000⟩, lamU := ⟨4217390, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_107 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_108 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_108 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_106 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨3795651, 32000000⟩, lamU := ⟨4217390, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_108 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_109 : SlimCountTreeJ := .split 0 t_bn_p39_107 t_bn_p39_108

private theorem ok_bn_p39_109 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨3795651, 32000000⟩, lamU := ⟨4217390, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_109 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨3795651, 32000000⟩, lamU := ⟨4217390, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨3795651, 32000000⟩, lamU := ⟨4217390, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_105_eq pc_bn_p39_106_eq ok_bn_p39_107 ok_bn_p39_108

private def t_bn_p39_110 : SlimCountTreeJ := .split 1 t_bn_p39_104 t_bn_p39_109

private theorem ok_bn_p39_110 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_110 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨3373912, 32000000⟩, lamU := ⟨3795651, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨3795651, 32000000⟩, lamU := ⟨4217390, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_104 ok_bn_p39_109

private def t_bn_p39_111 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.ownSingle 10)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p39_111 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_111 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_112 : SlimCountTreeJ := .split 3 t_bn_p39_110 t_bn_p39_111

private theorem ok_bn_p39_112 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_112 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_110 ok_bn_p39_111

private def t_bn_p39_113 : SlimCountTreeJ := .split 2 t_bn_p39_103 t_bn_p39_112

private theorem ok_bn_p39_113 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_113 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_103 ok_bn_p39_112

private def t_bn_p39_114 : SlimCountTreeJ := .split 0 t_bn_p39_100 t_bn_p39_113

private theorem ok_bn_p39_114 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_114 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_100 ok_bn_p39_113

private def t_bn_p39_115 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], (.ownSingle 8)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.ownSingle 8)⟩, [], [4], 2, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p39_115 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_115 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_116 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p39_116 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_116 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_117 : SlimCountTreeJ := .split 1 t_bn_p39_115 t_bn_p39_116

private theorem ok_bn_p39_117 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_117 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_115 ok_bn_p39_116

private def t_bn_p39_118 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.ownSingle 9)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p39_118 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_118 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_119 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p39_119 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_119 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_120 : SlimCountTreeJ := .split 1 t_bn_p39_118 t_bn_p39_119

private theorem ok_bn_p39_120 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_120 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_118 ok_bn_p39_119

private def t_bn_p39_121 : SlimCountTreeJ := .split 3 t_bn_p39_117 t_bn_p39_120

private theorem ok_bn_p39_121 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_121 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_117 ok_bn_p39_120

private def t_bn_p39_122 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p39_122 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_92 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_122 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_123 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_123 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_93 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_123 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_124 : SlimCountTreeJ := .split 0 t_bn_p39_122 t_bn_p39_123

private theorem ok_bn_p39_124 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_124 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_92_eq pc_bn_p39_93_eq ok_bn_p39_122 ok_bn_p39_123

private def t_bn_p39_125 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_125 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_125 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_126 : SlimCountTreeJ := .split 1 t_bn_p39_124 t_bn_p39_125

private theorem ok_bn_p39_126 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_126 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_124 ok_bn_p39_125

private def t_bn_p39_127 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) .leafJointInward) (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_127 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_127 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_128 : SlimCountTreeJ := .split 3 t_bn_p39_126 t_bn_p39_127

private theorem ok_bn_p39_128 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_128 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_126 ok_bn_p39_127

private def t_bn_p39_129 : SlimCountTreeJ := .split 2 t_bn_p39_121 t_bn_p39_128

private theorem ok_bn_p39_129 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_129 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_121 ok_bn_p39_128

private def t_bn_p39_130 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p39_130 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_130 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_131 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p39_131 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_131 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_132 : SlimCountTreeJ := .split 1 t_bn_p39_130 t_bn_p39_131

private theorem ok_bn_p39_132 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_132 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_130 ok_bn_p39_131

private def t_bn_p39_133 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 2 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_133 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_133 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_134 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p39_134 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_134 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_135 : SlimCountTreeJ := .split 1 t_bn_p39_133 t_bn_p39_134

private theorem ok_bn_p39_135 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_135 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_133 ok_bn_p39_134

private def t_bn_p39_136 : SlimCountTreeJ := .split 3 t_bn_p39_132 t_bn_p39_135

private theorem ok_bn_p39_136 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_136 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_132 ok_bn_p39_135

private def t_bn_p39_137 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_137 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_137 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_138 : SlimCountTreeJ :=
  (.split 0 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) .leafJointInward))

private theorem ok_bn_p39_138 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_138 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_139 : SlimCountTreeJ := .split 1 t_bn_p39_137 t_bn_p39_138

private theorem ok_bn_p39_139 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_139 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_137 ok_bn_p39_138

private def t_bn_p39_140 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 0 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p39_140 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_140 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_141 : SlimCountTreeJ := .split 3 t_bn_p39_139 t_bn_p39_140

private theorem ok_bn_p39_141 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_141 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_139 ok_bn_p39_140

private def t_bn_p39_142 : SlimCountTreeJ := .split 2 t_bn_p39_136 t_bn_p39_141

private theorem ok_bn_p39_142 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_142 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_136 ok_bn_p39_141

private def t_bn_p39_143 : SlimCountTreeJ := .split 0 t_bn_p39_129 t_bn_p39_142

private theorem ok_bn_p39_143 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_143 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_129 ok_bn_p39_142

private def t_bn_p39_144 : SlimCountTreeJ := .split 1 t_bn_p39_114 t_bn_p39_143

private theorem ok_bn_p39_144 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_144 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_114 ok_bn_p39_143

private def t_bn_p39_145 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4, 6], 5, true⟩)))))

private theorem ok_bn_p39_145 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_145 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_146 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_146 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_146 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_147 : SlimCountTreeJ := .split 3 t_bn_p39_145 t_bn_p39_146

private theorem ok_bn_p39_147 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_147 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_145 ok_bn_p39_146

private def t_bn_p39_148 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_148 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_148 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_149 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_149 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_149 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_150 : SlimCountTreeJ := .split 3 t_bn_p39_148 t_bn_p39_149

private theorem ok_bn_p39_150 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_150 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_148 ok_bn_p39_149

private def t_bn_p39_151 : SlimCountTreeJ := .split 2 t_bn_p39_147 t_bn_p39_150

private theorem ok_bn_p39_151 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_151 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_147 ok_bn_p39_150

private def t_bn_p39_152 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_152 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_152 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_153 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_153 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_153 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_154 : SlimCountTreeJ := .split 3 t_bn_p39_152 t_bn_p39_153

private theorem ok_bn_p39_154 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_154 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_152 ok_bn_p39_153

private def t_bn_p39_155 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_155 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_155 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_156 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_156 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_156 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_157 : SlimCountTreeJ := .split 3 t_bn_p39_155 t_bn_p39_156

private theorem ok_bn_p39_157 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_157 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_155 ok_bn_p39_156

private def t_bn_p39_158 : SlimCountTreeJ := .split 2 t_bn_p39_154 t_bn_p39_157

private theorem ok_bn_p39_158 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_158 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_154 ok_bn_p39_157

private def t_bn_p39_159 : SlimCountTreeJ := .split 0 t_bn_p39_151 t_bn_p39_158

private theorem ok_bn_p39_159 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_159 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_151 ok_bn_p39_158

private def t_bn_p39_160 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p39_160 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_160 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_161 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_161 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_92 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_161 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_162 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 4, true⟩)))))

private theorem ok_bn_p39_162 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_93 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_162 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_163 : SlimCountTreeJ := .split 0 t_bn_p39_161 t_bn_p39_162

private theorem ok_bn_p39_163 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_163 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_92_eq pc_bn_p39_93_eq ok_bn_p39_161 ok_bn_p39_162

private def t_bn_p39_164 : SlimCountTreeJ := .split 1 t_bn_p39_160 t_bn_p39_163

private theorem ok_bn_p39_164 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_164 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_160 ok_bn_p39_163

private def t_bn_p39_165 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)))) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p39_165 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_165 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_166 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_166 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_92 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_166 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_167 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_167 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_93 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_167 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_168 : SlimCountTreeJ := .split 0 t_bn_p39_166 t_bn_p39_167

private theorem ok_bn_p39_168 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_168 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_92_eq pc_bn_p39_93_eq ok_bn_p39_166 ok_bn_p39_167

private def t_bn_p39_169 : SlimCountTreeJ := .split 1 t_bn_p39_165 t_bn_p39_168

private theorem ok_bn_p39_169 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_169 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_165 ok_bn_p39_168

private def t_bn_p39_170 : SlimCountTreeJ := .split 3 t_bn_p39_164 t_bn_p39_169

private theorem ok_bn_p39_170 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_170 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_164 ok_bn_p39_169

private def t_bn_p39_171 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))) (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_171 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_171 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_172 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 8, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)))) (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8374167], [0, 0, 0, 7654553], [0, 0, 0, 6934939], [0, 0, 0, 6215326], [0, 0, 0, 5495712]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)))

private theorem ok_bn_p39_172 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_172 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_173 : SlimCountTreeJ := .split 3 t_bn_p39_171 t_bn_p39_172

private theorem ok_bn_p39_173 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_173 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_171 ok_bn_p39_172

private def t_bn_p39_174 : SlimCountTreeJ := .split 2 t_bn_p39_170 t_bn_p39_173

private theorem ok_bn_p39_174 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_174 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_170 ok_bn_p39_173

private def t_bn_p39_175 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p39_175 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_175 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_176 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_176 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_105 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_176 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_177 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_177 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_106 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_177 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_178 : SlimCountTreeJ := .split 0 t_bn_p39_176 t_bn_p39_177

private theorem ok_bn_p39_178 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_178 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_105_eq pc_bn_p39_106_eq ok_bn_p39_176 ok_bn_p39_177

private def t_bn_p39_179 : SlimCountTreeJ := .split 1 t_bn_p39_175 t_bn_p39_178

private theorem ok_bn_p39_179 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_179 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_175 ok_bn_p39_178

private def t_bn_p39_180 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_180 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_180 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_181 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_181 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_105 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_181 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_182 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_182 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_106 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_182 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_183 : SlimCountTreeJ := .split 0 t_bn_p39_181 t_bn_p39_182

private theorem ok_bn_p39_183 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_183 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_105_eq pc_bn_p39_106_eq ok_bn_p39_181 ok_bn_p39_182

private def t_bn_p39_184 : SlimCountTreeJ := .split 1 t_bn_p39_180 t_bn_p39_183

private theorem ok_bn_p39_184 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_184 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_180 ok_bn_p39_183

private def t_bn_p39_185 : SlimCountTreeJ := .split 3 t_bn_p39_179 t_bn_p39_184

private theorem ok_bn_p39_185 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_185 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_179 ok_bn_p39_184

private def t_bn_p39_186 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10891920080694072⟩), (false, ⟨false, 5445960040347036⟩), (false, ⟨false, 4084470030260277⟩), (false, ⟨false, 3403725025216897⟩), (false, ⟨false, 3233538773956052⟩), (false, ⟨false, 3148445648325629⟩), (false, ⟨false, 3105899085510418⟩), (false, ⟨false, 3095262444806615⟩), (true, ⟨false, 48318591889580573⟩), (true, ⟨false, 42872631849233537⟩), (true, ⟨false, 41511141839146778⟩), (true, ⟨false, 41340955587885933⟩), (true, ⟨false, 41319682306478327⟩), (true, ⟨false, 41309045665774524⟩), (true, ⟨false, 41303727345422622⟩)], [(true, ⟨false, 40819095403355606⟩), (true, ⟨false, 40697937417838852⟩), (true, ⟨false, 40637358425080475⟩), (true, ⟨false, 40607068928701286⟩), (true, ⟨false, 40591924180511692⟩), (true, ⟨false, 40584351806416895⟩), (true, ⟨false, 40580565619369496⟩), (true, ⟨false, 40578672525845797⟩), (true, ⟨false, 40577725979083947⟩), (false, ⟨false, 3046898969106511⟩), (false, ⟨false, 3022717231256459⟩), (false, ⟨false, 3021961551948644⟩), (true, ⟨false, 40565417173731613⟩), (true, ⟨false, 40559262771055446⟩), (true, ⟨false, 40556185569717362⟩), (true, ⟨false, 40554646969048320⟩), (true, ⟨false, 40553877668713799⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 0 (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p39_186 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_186 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_187 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)))) (.split 0 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 6, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p39_187 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_187 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_188 : SlimCountTreeJ := .split 3 t_bn_p39_186 t_bn_p39_187

private theorem ok_bn_p39_188 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_188 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_186 ok_bn_p39_187

private def t_bn_p39_189 : SlimCountTreeJ := .split 2 t_bn_p39_185 t_bn_p39_188

private theorem ok_bn_p39_189 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_189 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_185 ok_bn_p39_188

private def t_bn_p39_190 : SlimCountTreeJ := .split 0 t_bn_p39_174 t_bn_p39_189

private theorem ok_bn_p39_190 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_190 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_174 ok_bn_p39_189

private def t_bn_p39_191 : SlimCountTreeJ := .split 1 t_bn_p39_159 t_bn_p39_190

private theorem ok_bn_p39_191 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_191 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_159 ok_bn_p39_190

private def t_bn_p39_192 : SlimCountTreeJ := .split 3 t_bn_p39_144 t_bn_p39_191

private theorem ok_bn_p39_192 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_192 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_144 ok_bn_p39_191

private def t_bn_p39_193 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 2 (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_193 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_193 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_194 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 2 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_194 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_194 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_195 : SlimCountTreeJ := .split 0 t_bn_p39_193 t_bn_p39_194

private theorem ok_bn_p39_195 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_195 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_193 ok_bn_p39_194

private def t_bn_p39_196 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward))

private theorem ok_bn_p39_196 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_196 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_197 : SlimCountTreeJ := .split 1 t_bn_p39_195 t_bn_p39_196

private theorem ok_bn_p39_197 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_197 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_195 ok_bn_p39_196

private def t_bn_p39_198 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 37866940610262773⟩), (false, ⟨false, 31891072454057736⟩), (false, ⟨false, 28903138375955218⟩), (false, ⟨false, 28156154856429588⟩), (false, ⟨false, 28132811621444412⟩), (false, ⟨false, 28121140003951824⟩), (false, ⟨false, 28115304195205530⟩), (true, ⟨false, 26999722150333122⟩), (true, ⟨false, 21023853994128085⟩), (true, ⟨false, 18035919916025567⟩), (true, ⟨false, 17288936396499937⟩), (true, ⟨false, 16915444636737122⟩), (true, ⟨false, 16892101401751946⟩)], [(false, ⟨false, 27565279220867322⟩), (false, ⟨false, 27427772977282770⟩), (false, ⟨false, 27359019855490494⟩), (false, ⟨false, 27324643294594356⟩), (false, ⟨false, 27307455014146287⟩), (false, ⟨false, 27298860873922252⟩), (false, ⟨false, 27294563803810235⟩), (false, ⟨false, 27292415268754226⟩), (false, ⟨false, 27291341001226222⟩), (false, ⟨false, 27290803867462220⟩), (true, ⟨false, 16431072510794721⟩), (true, ⟨false, 16315815288055415⟩), (true, ⟨false, 16301408135213001⟩), (true, ⟨false, 16294204558791794⟩), (true, ⟨false, 16292403664686492⟩), (true, ⟨false, 16291503217633841⟩), (false, ⟨false, 27204828894361625⟩), (false, ⟨false, 27161841407811327⟩), (false, ⟨false, 27140347664536178⟩), (false, ⟨false, 27129600792898604⟩), (false, ⟨false, 27124227357079817⟩), (false, ⟨false, 27121540639170423⟩), (false, ⟨false, 27120197280215726⟩), (false, ⟨false, 27119525600738378⟩), (false, ⟨false, 27119189760999704⟩), (true, ⟨false, 16252643299517878⟩), (true, ⟨false, 16233213340459897⟩), (true, ⟨false, 16228355850695401⟩), (true, ⟨false, 16225927105813153⟩), (true, ⟨false, 16224712733372029⟩), (true, ⟨false, 16224105547151467⟩), (true, ⟨false, 16223801954041186⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_198 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_198 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_199 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 56172310283212797⟩), (false, ⟨false, 52619057969695255⟩), (false, ⟨false, 51730744891315869⟩), (false, ⟨false, 51286588352126176⟩), (false, ⟨false, 51064510082531330⟩), (false, ⟨false, 50953470947733907⟩), (false, ⟨false, 50925711164034551⟩), (false, ⟨false, 50911831272184873⟩), (true, ⟨false, 14213009254070166⟩), (true, ⟨false, 7106504627035083⟩), (true, ⟨false, 6662348087845390⟩), (true, ⟨false, 6440269818250543⟩), (true, ⟨false, 6329230683453120⟩), (true, ⟨false, 6273711116054408⟩), (true, ⟨false, 6266771170129569⟩)], [(false, ⟨false, 50352298131994732⟩), (false, ⟨false, 50072531561899662⟩), (false, ⟨false, 50002589919375894⟩), (false, ⟨false, 49967619098114010⟩), (false, ⟨false, 49950133687483068⟩), (false, ⟨false, 49941390982167597⟩), (false, ⟨false, 49937019629509862⟩), (false, ⟨false, 49934833953180994⟩), (false, ⟨false, 49919256740438731⟩), (false, ⟨false, 49915362437253165⟩), (false, ⟨false, 49913415285660382⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8699658], [0, 0, 0, 7980044], [0, 0, 0, 7260431], [0, 0, 0, 6540817], [0, 0, 0, 5821203]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41060084764839583⟩), (false, ⟨false, 34516476058800669⟩), (false, ⟨false, 32880573882290940⟩), (false, ⟨false, 32062622794036076⟩), (false, ⟨false, 32037061822528111⟩), (true, ⟨false, 29325234772443381⟩), (true, ⟨false, 22781626066404467⟩), (true, ⟨false, 21145723889894738⟩), (true, ⟨false, 20327772801639874⟩), (true, ⟨false, 19918797257512442⟩), (true, ⟨false, 19714309485448726⟩), (true, ⟨false, 19663187542432797⟩), (true, ⟨false, 19656797299555805⟩)], [(false, ⟨false, 31783049668167713⟩), (false, ⟨false, 31656043590987514⟩), (false, ⟨false, 31592540552397415⟩), (false, ⟨false, 31560789033102365⟩), (false, ⟨false, 31544913273454840⟩), (false, ⟨false, 31536975393631078⟩), (false, ⟨false, 31533006453719197⟩), (false, ⟨false, 31531021983763256⟩), (false, ⟨false, 31530029748785286⟩), (false, ⟨false, 31516134583175819⟩), (false, ⟨false, 31509187000371085⟩), (false, ⟨false, 31505713208968718⟩), (false, ⟨false, 31503976313267535⟩), (false, ⟨false, 31503107865416943⟩)], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_199 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_199 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_200 : SlimCountTreeJ := .split 3 t_bn_p39_198 t_bn_p39_199

private theorem ok_bn_p39_200 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_200 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_198 ok_bn_p39_199

private def t_bn_p39_201 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_201 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_201 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_202 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_202 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_202 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_203 : SlimCountTreeJ := .split 3 t_bn_p39_201 t_bn_p39_202

private theorem ok_bn_p39_203 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_203 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_201 ok_bn_p39_202

private def t_bn_p39_204 : SlimCountTreeJ := .split 0 t_bn_p39_200 t_bn_p39_203

private theorem ok_bn_p39_204 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_204 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_200 ok_bn_p39_203

private def t_bn_p39_205 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 55586855196077715⟩), (false, ⟨false, 50224461733494753⟩), (false, ⟨false, 47543265002203272⟩), (false, ⟨false, 46202666636557532⟩), (false, ⟨false, 45532367453734662⟩), (false, ⟨false, 45364792658028944⟩), (false, ⟨false, 45343845808565729⟩), (false, ⟨false, 45333372383834121⟩), (false, ⟨false, 45328135671468317⟩), (true, ⟨false, 10724786925165923⟩), (true, ⟨false, 5362393462582961⟩), (true, ⟨false, 2681196731291480⟩), (true, ⟨false, 1340598365645740⟩), (true, ⟨false, 670299182822870⟩), (true, ⟨false, 335149591411435⟩), (true, ⟨false, 314202741948220⟩), (true, ⟨false, 303729317216612⟩)], [(false, ⟨false, 45095101971190054⟩), (false, ⟨false, 44978585121050923⟩), (false, ⟨false, 44920326695981357⟩), (false, ⟨false, 44891197483446574⟩), (false, ⟨false, 44876632877179183⟩), (false, ⟨false, 44869350574045487⟩), (false, ⟨false, 44865709422478639⟩), (false, ⟨false, 44863888846695215⟩), (false, ⟨false, 44862978558803503⟩), (false, ⟨false, 44862523414857647⟩), (false, ⟨false, 44862295842884719⟩), (false, ⟨false, 44862182056898255⟩), (true, ⟨false, 151864658608306⟩), (true, ⟨false, 75932329304153⟩), (true, ⟨false, 37966164652076⟩), (true, ⟨false, 18983082326038⟩), (true, ⟨false, 9491541163019⟩), (true, ⟨false, 4745770581509⟩), (true, ⟨false, 2372885290754⟩), (true, ⟨false, 1186442645377⟩), (true, ⟨false, 593221322688⟩), (true, ⟨false, 296610661344⟩), (true, ⟨false, 148305330672⟩), (true, ⟨false, 74152665336⟩), (false, ⟨false, 44862125163905023⟩), (false, ⟨false, 44862096717408407⟩), (false, ⟨false, 44862082494160099⟩), (false, ⟨false, 44862075382535945⟩), (false, ⟨false, 44862071826723868⟩), (false, ⟨false, 44862070048817830⟩), (false, ⟨false, 44862069159864811⟩), (false, ⟨false, 44862068715388301⟩), (false, ⟨false, 44862068493150046⟩), (false, ⟨false, 44862068382030919⟩), (false, ⟨false, 44862068326471355⟩), (false, ⟨false, 44862068298691573⟩), (true, ⟨false, 37076332668⟩), (true, ⟨false, 18538166334⟩), (true, ⟨false, 9269083167⟩), (true, ⟨false, 4634541583⟩), (true, ⟨false, 2317270791⟩), (true, ⟨false, 1158635395⟩), (true, ⟨false, 579317697⟩), (true, ⟨false, 289658848⟩), (true, ⟨false, 144829424⟩), (true, ⟨false, 72414712⟩), (true, ⟨false, 36207356⟩), (true, ⟨false, 18103678⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))

private theorem ok_bn_p39_205 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_205 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_206 : SlimCountTreeJ := .split 1 t_bn_p39_204 t_bn_p39_205

private theorem ok_bn_p39_206 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_206 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_204 ok_bn_p39_205

private def t_bn_p39_207 : SlimCountTreeJ := .split 3 t_bn_p39_197 t_bn_p39_206

private theorem ok_bn_p39_207 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_207 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_197 ok_bn_p39_206

private def t_bn_p39_208 : SlimCountTreeJ :=
  (.split 4 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 23721259276805162⟩), (false, ⟨false, 18375256034890931⟩), (false, ⟨false, 17707005629651652⟩), (false, ⟨false, 17372880427032012⟩), (false, ⟨false, 17331114776704557⟩), (false, ⟨false, 17320673364122693⟩), (false, ⟨false, 17315452657831761⟩), (true, ⟨false, 40105277381223379⟩), (true, ⟨false, 34547419151909383⟩), (true, ⟨false, 33157954594580884⟩), (true, ⟨false, 33071113059747852⟩), (true, ⟨false, 33027692292331336⟩)], [(false, ⟨false, 17181508912055040⟩), (false, ⟨false, 17114537039166679⟩), (false, ⟨false, 17081051102722499⟩), (false, ⟨false, 17064308134500409⟩), (false, ⟨false, 17055936650389364⟩), (false, ⟨false, 17051750908333841⟩), (false, ⟨false, 17049658037306080⟩), (false, ⟨false, 17048611601792199⟩), (true, ⟨false, 33019805316999820⟩), (true, ⟨false, 33015861829334062⟩), (true, ⟨false, 33013890085501183⟩), (true, ⟨false, 33012904213584743⟩), (false, ⟨false, 17017210361098327⟩), (false, ⟨false, 17001509740751391⟩), (false, ⟨false, 16993659430577923⟩), (false, ⟨false, 16989734275491189⟩), (false, ⟨false, 16987771697947822⟩), (false, ⟨false, 16986790409176139⟩), (true, ⟨false, 33005046121219529⟩), (true, ⟨false, 33001117075036922⟩), (true, ⟨false, 32999152551945618⟩), (true, ⟨false, 32998170290399966⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_208 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_208 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_209 : SlimCountTreeJ := .split 2 t_bn_p39_207 t_bn_p39_208

private theorem ok_bn_p39_209 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_209 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_207 ok_bn_p39_208

private def t_bn_p39_210 : SlimCountTreeJ := .split 1 t_bn_p39_192 t_bn_p39_209

private theorem ok_bn_p39_210 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_210 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_192 ok_bn_p39_209

private def t_bn_p39_211 : SlimCountTreeJ := .split 3 t_bn_p39_87 t_bn_p39_210

private theorem ok_bn_p39_211 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_211 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_87 ok_bn_p39_210

private def t_bn_p39_212 : SlimCountTreeJ := .split 1 t_bn_p39_52 t_bn_p39_211

private theorem ok_bn_p39_212 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨421739, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_212 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_52 ok_bn_p39_211

private def t_bn_p39_213 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p39_213 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨421739, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_213 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_214 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p39_214 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_214 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_215 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_215 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_215 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_216 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p39_216 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_216 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_217 : SlimCountTreeJ := .split 2 t_bn_p39_215 t_bn_p39_216

private theorem ok_bn_p39_217 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_217 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_215 ok_bn_p39_216

private def t_bn_p39_218 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p39_218 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_218 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_219 : SlimCountTreeJ := .split 0 t_bn_p39_217 t_bn_p39_218

private theorem ok_bn_p39_219 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_219 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_217 ok_bn_p39_218

private def t_bn_p39_220 : SlimCountTreeJ := .split 1 t_bn_p39_214 t_bn_p39_219

private theorem ok_bn_p39_220 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_220 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_214 ok_bn_p39_219

private def t_bn_p39_221 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_bn_p39_221 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_221 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_222 : SlimCountTreeJ := .split 3 t_bn_p39_220 t_bn_p39_221

private theorem ok_bn_p39_222 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_222 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_220 ok_bn_p39_221

private def t_bn_p39_223 : SlimCountTreeJ := .split 1 t_bn_p39_213 t_bn_p39_222

private theorem ok_bn_p39_223 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_223 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨421739, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_213 ok_bn_p39_222

private def t_bn_p39_224 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p39_224 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_224 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_225 : SlimCountTreeJ := .split 3 t_bn_p39_223 t_bn_p39_224

private theorem ok_bn_p39_225 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_225 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_223 ok_bn_p39_224

private def t_bn_p39_226 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p39_226 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_226 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_227 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_227 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_227 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_228 : SlimCountTreeJ := .split 3 t_bn_p39_226 t_bn_p39_227

private theorem ok_bn_p39_228 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_228 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_226 ok_bn_p39_227

private def t_bn_p39_229 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p39_229 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_229 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_230 : SlimCountTreeJ := .split 2 t_bn_p39_228 t_bn_p39_229

private theorem ok_bn_p39_230 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_230 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_228 ok_bn_p39_229

private def t_bn_p39_231 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p39_231 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_231 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_232 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_232 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_232 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_233 : SlimCountTreeJ := .split 3 t_bn_p39_231 t_bn_p39_232

private theorem ok_bn_p39_233 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_233 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_231 ok_bn_p39_232

private def t_bn_p39_234 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p39_234 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_234 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_235 : SlimCountTreeJ := .split 2 t_bn_p39_233 t_bn_p39_234

private theorem ok_bn_p39_235 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_235 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_233 ok_bn_p39_234

private def t_bn_p39_236 : SlimCountTreeJ := .split 0 t_bn_p39_230 t_bn_p39_235

private theorem ok_bn_p39_236 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_236 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_230 ok_bn_p39_235

private def t_bn_p39_237 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p39_237 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_92 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_237 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_238 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_238 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_93 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_238 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_239 : SlimCountTreeJ := .split 0 t_bn_p39_237 t_bn_p39_238

private theorem ok_bn_p39_239 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_239 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_92_eq pc_bn_p39_93_eq ok_bn_p39_237 ok_bn_p39_238

private def t_bn_p39_240 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4564880], [0, 0, 0, 4984710], [0, 0, 0, 5404540], [0, 0, 0, 5824370], [0, 0, 0, 6244200]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p39_240 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_92 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_240 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_241 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_241 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_93 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_241 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_242 : SlimCountTreeJ := .split 0 t_bn_p39_240 t_bn_p39_241

private theorem ok_bn_p39_242 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_242 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_92_eq pc_bn_p39_93_eq ok_bn_p39_240 ok_bn_p39_241

private def t_bn_p39_243 : SlimCountTreeJ := .split 1 t_bn_p39_239 t_bn_p39_242

private theorem ok_bn_p39_243 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_243 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_239 ok_bn_p39_242

private def t_bn_p39_244 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p39_244 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_244 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_245 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8025260], [0, 0, 0, 8445090], [0, 0, 0, 8864921], [0, 0, 0, 9284751], [0, 0, 0, 9704581]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p39_245 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_92 spec_bn_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_245 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_246 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8025384], [0, 0, 0, 8444689], [0, 0, 0, 8863994], [0, 0, 0, 9283299], [0, 0, 0, 9702603]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_246 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_93 spec_bn_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_246 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_247 : SlimCountTreeJ := .split 0 t_bn_p39_245 t_bn_p39_246

private theorem ok_bn_p39_247 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_247 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_92_eq pc_bn_p39_93_eq ok_bn_p39_245 ok_bn_p39_246

private def t_bn_p39_248 : SlimCountTreeJ := .split 1 t_bn_p39_244 t_bn_p39_247

private theorem ok_bn_p39_248 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_248 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_244 ok_bn_p39_247

private def t_bn_p39_249 : SlimCountTreeJ := .split 3 t_bn_p39_243 t_bn_p39_248

private theorem ok_bn_p39_249 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_249 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_243 ok_bn_p39_248

private def t_bn_p39_250 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))) (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7470588], [0, 0, 0, 6479420], [0, 0, 0, 5488250], [0, 0, 0, 4497081], [0, 0, 0, 3505912]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p39_250 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_250 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_251 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)))) (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 6, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_251 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_251 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_252 : SlimCountTreeJ := .split 3 t_bn_p39_250 t_bn_p39_251

private theorem ok_bn_p39_252 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_252 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_250 ok_bn_p39_251

private def t_bn_p39_253 : SlimCountTreeJ := .split 2 t_bn_p39_249 t_bn_p39_252

private theorem ok_bn_p39_253 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_253 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_249 ok_bn_p39_252

private def t_bn_p39_254 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_254 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_254 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_255 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p39_255 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_105 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_255 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_256 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_256 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_106 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_256 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_257 : SlimCountTreeJ := .split 0 t_bn_p39_255 t_bn_p39_256

private theorem ok_bn_p39_257 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_257 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_105_eq pc_bn_p39_106_eq ok_bn_p39_255 ok_bn_p39_256

private def t_bn_p39_258 : SlimCountTreeJ := .split 1 t_bn_p39_254 t_bn_p39_257

private theorem ok_bn_p39_258 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_258 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_254 ok_bn_p39_257

private def t_bn_p39_259 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_259 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_259 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_260 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩))))

private theorem ok_bn_p39_260 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_105 spec_bn_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_260 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_261 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p39_261 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_106 spec_bn_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_261 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_262 : SlimCountTreeJ := .split 0 t_bn_p39_260 t_bn_p39_261

private theorem ok_bn_p39_262 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_262 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_105_eq pc_bn_p39_106_eq ok_bn_p39_260 ok_bn_p39_261

private def t_bn_p39_263 : SlimCountTreeJ := .split 1 t_bn_p39_259 t_bn_p39_262

private theorem ok_bn_p39_263 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_263 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_259 ok_bn_p39_262

private def t_bn_p39_264 : SlimCountTreeJ := .split 3 t_bn_p39_258 t_bn_p39_263

private theorem ok_bn_p39_264 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_264 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_258 ok_bn_p39_263

private def t_bn_p39_265 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))) (.split 0 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p39_265 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_265 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_266 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))) (.split 0 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩)) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) .leafJointInward)))

private theorem ok_bn_p39_266 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_266 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_267 : SlimCountTreeJ := .split 3 t_bn_p39_265 t_bn_p39_266

private theorem ok_bn_p39_267 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_267 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_265 ok_bn_p39_266

private def t_bn_p39_268 : SlimCountTreeJ := .split 2 t_bn_p39_264 t_bn_p39_267

private theorem ok_bn_p39_268 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_268 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_264 ok_bn_p39_267

private def t_bn_p39_269 : SlimCountTreeJ := .split 0 t_bn_p39_253 t_bn_p39_268

private theorem ok_bn_p39_269 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_269 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_253 ok_bn_p39_268

private def t_bn_p39_270 : SlimCountTreeJ := .split 1 t_bn_p39_236 t_bn_p39_269

private theorem ok_bn_p39_270 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_270 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_236 ok_bn_p39_269

private def t_bn_p39_271 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p39_271 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_271 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_272 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p39_272 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_272 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_273 : SlimCountTreeJ := .split 0 t_bn_p39_271 t_bn_p39_272

private theorem ok_bn_p39_273 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_273 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_271 ok_bn_p39_272

private def t_bn_p39_274 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_274 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_274 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_275 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_275 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_275 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_276 : SlimCountTreeJ := .split 3 t_bn_p39_274 t_bn_p39_275

private theorem ok_bn_p39_276 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_276 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_274 ok_bn_p39_275

private def t_bn_p39_277 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 5138666], [0, 0, 0, 5503386], [0, 0, 0, 5868105], [0, 0, 0, 6232825], [0, 0, 0, 6597544]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 8522635], [0, 0, 0, 9144830], [0, 0, 0, 9767025], [0, 0, 0, 10389220], [0, 0, 0, 11011415]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_277 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_277 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_278 : SlimCountTreeJ := .split 2 t_bn_p39_276 t_bn_p39_277

private theorem ok_bn_p39_278 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_278 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_276 ok_bn_p39_277

private def t_bn_p39_279 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_279 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_279 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_280 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 0 (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6623809], [0, 0, 0, 7096175], [0, 0, 0, 7568540], [0, 0, 0, 8040906], [0, 0, 0, 8513271]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [6], 3, true⟩))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p39_280 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_280 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_281 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p39_281 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_281 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_282 : SlimCountTreeJ := .split 3 t_bn_p39_280 t_bn_p39_281

private theorem ok_bn_p39_282 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_282 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_280 ok_bn_p39_281

private def t_bn_p39_283 : SlimCountTreeJ := .split 2 t_bn_p39_279 t_bn_p39_282

private theorem ok_bn_p39_283 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_283 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_279 ok_bn_p39_282

private def t_bn_p39_284 : SlimCountTreeJ := .split 0 t_bn_p39_278 t_bn_p39_283

private theorem ok_bn_p39_284 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_284 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_278 ok_bn_p39_283

private def t_bn_p39_285 : SlimCountTreeJ := .split 1 t_bn_p39_273 t_bn_p39_284

private theorem ok_bn_p39_285 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_285 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_273 ok_bn_p39_284

private def t_bn_p39_286 : SlimCountTreeJ := .split 3 t_bn_p39_270 t_bn_p39_285

private theorem ok_bn_p39_286 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_286 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_270 ok_bn_p39_285

private def t_bn_p39_287 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63563932967488497⟩), (false, ⟨false, 54504567833055279⟩), (false, ⟨false, 49974885265838670⟩), (false, ⟨false, 49408674944936594⟩), (false, ⟨false, 49125569784485556⟩), (false, ⟨false, 48984017204260037⟩), (false, ⟨false, 48966323131731847⟩), (true, ⟨false, 18118730268866435⟩), (true, ⟨false, 9059365134433217⟩), (true, ⟨false, 4529682567216608⟩), (true, ⟨false, 3397261925412456⟩), (true, ⟨false, 2831051604510380⟩), (true, ⟨false, 2547946444059342⟩), (true, ⟨false, 2406393863833823⟩), (true, ⟨false, 2371005718777443⟩), (true, ⟨false, 2353311646249253⟩)], [(false, ⟨false, 48526183077593123⟩), (false, ⟨false, 48306113050523761⟩), (false, ⟨false, 48196078036989080⟩), (false, ⟨false, 48141060530221740⟩), (false, ⟨false, 48113551776838070⟩), (false, ⟨false, 48099797400146235⟩), (false, ⟨false, 48092920211800317⟩), (false, ⟨false, 48089481617627358⟩), (false, ⟨false, 48087762320540879⟩), (false, ⟨false, 48086902671997639⟩), (false, ⟨false, 48076583531476640⟩), (false, ⟨false, 48071423961216141⟩), (false, ⟨false, 48068844176085891⟩), (false, ⟨false, 48067554283520766⟩), (false, ⟨false, 48066909337238204⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 56506005764304858⟩), (false, ⟨false, 47729518324419026⟩), (false, ⟨false, 43341274604476110⟩), (false, ⟨false, 41147152744504652⟩), (false, ⟨false, 40050091814518923⟩), (false, ⟨false, 39501561349526059⟩), (false, ⟨false, 39432995041401951⟩), (true, ⟨false, 25176657472050074⟩), (true, ⟨false, 16400170032164242⟩), (true, ⟨false, 12011926312221326⟩), (true, ⟨false, 9817804452249868⟩), (true, ⟨false, 8720743522264139⟩), (true, ⟨false, 8172213057271275⟩), (true, ⟨false, 8035080441023059⟩), (true, ⟨false, 8017938863992032⟩), (true, ⟨false, 8009368075476518⟩)], [(false, ⟨false, 39193012962967573⟩), (false, ⟨false, 39073021923750384⟩), (false, ⟨false, 39013026404141789⟩), (false, ⟨false, 38983028644337492⟩), (false, ⟨false, 38968029764435343⟩), (false, ⟨false, 38960530324484269⟩), (false, ⟨false, 38956780604508732⟩), (false, ⟨false, 38954905744520963⟩), (false, ⟨false, 38953968314527079⟩), (false, ⟨false, 38953499599530137⟩), (false, ⟨false, 38953265242031666⟩), (false, ⟨false, 38953148063282430⟩), (true, ⟨false, 7816525333877464⟩), (true, ⟨false, 7720103963077937⟩), (true, ⟨false, 7671893277678174⟩), (true, ⟨false, 7647787934978292⟩), (true, ⟨false, 7635735263628351⟩), (true, ⟨false, 7629708927953381⟩), (true, ⟨false, 7626695760115896⟩), (true, ⟨false, 7625189176197153⟩), (true, ⟨false, 7624435884237782⟩), (true, ⟨false, 7624059238258096⟩), (true, ⟨false, 7623870915268253⟩), (true, ⟨false, 7623776753773332⟩), (false, ⟨false, 38953089473907812⟩), (false, ⟨false, 38953060179220503⟩), (false, ⟨false, 38953045531876849⟩), (false, ⟨false, 38953038208205022⟩), (false, ⟨false, 38953034546369108⟩), (false, ⟨false, 38953032715451151⟩), (false, ⟨false, 38953031799992173⟩), (false, ⟨false, 38953031342262684⟩), (false, ⟨false, 38953031113397939⟩), (false, ⟨false, 38953030998965567⟩), (false, ⟨false, 38953030941749381⟩), (false, ⟨false, 38953030913141288⟩), (true, ⟨false, 7623729673025871⟩), (true, ⟨false, 7623706132652141⟩), (true, ⟨false, 7623694362465276⟩), (true, ⟨false, 7623688477371843⟩), (true, ⟨false, 7623685534825127⟩), (true, ⟨false, 7623684063551769⟩), (true, ⟨false, 7623683327915090⟩), (true, ⟨false, 7623682960096750⟩), (true, ⟨false, 7623682776187580⟩), (true, ⟨false, 7623682684232995⟩), (true, ⟨false, 7623682638255703⟩), (true, ⟨false, 7623682615267057⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p39_287 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨5060868, 32000000⟩, lamU := ⟨5482607, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_287 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_288 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 62109723898236093⟩), (false, ⟨false, 58751320086720516⟩), (false, ⟨false, 57072118180962727⟩), (false, ⟨false, 56232517228083833⟩), (false, ⟨false, 55812716751644386⟩), (false, ⟨false, 55602816513424662⟩), (false, ⟨false, 55550341453869731⟩), (false, ⟨false, 55537222688980998⟩), (true, ⟨false, 16148256705482393⟩), (true, ⟨false, 12111192529111794⟩), (true, ⟨false, 10092660440926495⟩), (true, ⟨false, 9840343929903332⟩), (true, ⟨false, 9777264802147541⟩)], [(false, ⟨false, 55325067663046023⟩), (false, ⟨false, 55218990150078536⟩), (false, ⟨false, 55165951393594792⟩), (false, ⟨false, 55139432015352920⟩), (false, ⟨false, 55126172326231984⟩), (false, ⟨false, 55119542481671516⟩), (false, ⟨false, 55116227559391282⟩), (false, ⟨false, 55064833315132498⟩), (false, ⟨false, 55039136193003106⟩), (false, ⟨false, 55032711912470758⟩), (false, ⟨false, 55029499772204584⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 3640679], [0, 0, 0, 3951776], [0, 0, 0, 4262873], [0, 0, 0, 4573971], [0, 0, 0, 4885068]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 62109723898236093⟩), (false, ⟨false, 58751320086720516⟩), (false, ⟨false, 57911719133841621⟩), (false, ⟨false, 57701818895621897⟩), (false, ⟨false, 57596868776512035⟩), (false, ⟨false, 57544393716957104⟩), (false, ⟨false, 57531274952068371⟩), (false, ⟨false, 57524715569624005⟩), (true, ⟨false, 16996625798176788⟩), (true, ⟨false, 12747469348632591⟩), (true, ⟨false, 11685180236246541⟩), (true, ⟨false, 11419607958150028⟩), (true, ⟨false, 11353214888625900⟩), (true, ⟨false, 11320018353863836⟩)], [(false, ⟨false, 57403110768526494⟩), (false, ⟨false, 57342308367977738⟩), (false, ⟨false, 57311907167703360⟩), (false, ⟨false, 57296706567566171⟩), (false, ⟨false, 57289106267497577⟩), (false, ⟨false, 57285306117463280⟩), (false, ⟨false, 57255372513775153⟩), (false, ⟨false, 57240405711931090⟩), (false, ⟨false, 57232922311009058⟩), (false, ⟨false, 57229180610548042⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 4866075], [0, 0, 0, 5021624], [0, 0, 0, 5177172], [0, 0, 0, 5332721], [0, 0, 0, 5488270]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5536704], [0, 0, 0, 5692253], [0, 0, 0, 5847802], [0, 0, 0, 6003350], [0, 0, 0, 6158899]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4088699], [0, 0, 0, 4206735], [0, 0, 0, 4324771], [0, 0, 0, 4442807], [0, 0, 0, 4560843]⟩) (.active ⟨[0, 0, 204878, 0], [0, 0, 233236, 0], [0, 0, 261595, 0], [0, 0, 289953, 0], [0, 0, 318312, 0]⟩))⟩, [], [6], 6, true⟩))))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_288 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨5482607, 32000000⟩, lamU := ⟨5904346, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_288 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_289 : SlimCountTreeJ := .split 1 t_bn_p39_287 t_bn_p39_288

private theorem ok_bn_p39_289 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_289 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨5060868, 32000000⟩, lamU := ⟨5482607, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨5482607, 32000000⟩, lamU := ⟨5904346, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_287 ok_bn_p39_288

private def t_bn_p39_290 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 3 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4298951], [0, 0, 0, 4031447], [0, 0, 0, 4175497], [0, 0, 0, 4486595], [0, 0, 0, 4797692]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56484526971098129⟩), (false, ⟨false, 51389639858890557⟩), (false, ⟨false, 48842196302786771⟩), (false, ⟨false, 47568474524734878⟩), (false, ⟨false, 47250044080221905⟩), (false, ⟨false, 47090828857965418⟩), (true, ⟨false, 35427534286753335⟩), (true, ⟨false, 34153812508701442⟩), (true, ⟨false, 33835382064188468⟩), (true, ⟨false, 33676166841931981⟩), (true, ⟨false, 33636363036367859⟩), (true, ⟨false, 33616461133585798⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4938673], [0, 0, 0, 5249770], [0, 0, 0, 5560868], [0, 0, 0, 5871965], [0, 0, 0, 6183063]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 4 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 32877717320569919⟩), (true, ⟨false, 28717792330518827⟩), (true, ⟨false, 26637829835493281⟩), (true, ⟨false, 26377834523615087⟩), (true, ⟨false, 26345335109630312⟩), (true, ⟨false, 26329085402637925⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 47705849022361257⟩), (false, ⟨false, 41059557391497440⟩), (false, ⟨false, 39397984483781485⟩), (false, ⟨false, 38982591256852496⟩), (false, ⟨false, 38774894643388002⟩), (false, ⟨false, 38671046336655755⟩), (true, ⟨false, 29745237305205124⟩), (true, ⟨false, 23098945674341307⟩), (true, ⟨false, 21437372766625352⟩), (true, ⟨false, 20606586312767375⟩), (true, ⟨false, 20502738006035127⟩), (true, ⟨false, 20450813852669003⟩), (true, ⟨false, 20437832814327472⟩), (true, ⟨false, 20431342295156706⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 46000092778346325⟩), (false, ⟨false, 40206679269489974⟩), (false, ⟨false, 37309972515061798⟩), (false, ⟨false, 35861619137847710⟩), (false, ⟨false, 35499530793544188⟩), (false, ⟨false, 35318486621392427⟩), (false, ⟨false, 35273225578354486⟩), (false, ⟨false, 35250595056835516⟩), (false, ⟨false, 35244937426455773⟩), (true, ⟨false, 27824844378078255⟩), (true, ⟨false, 22031430869221904⟩), (true, ⟨false, 19134724114793728⟩), (true, ⟨false, 17686370737579640⟩), (true, ⟨false, 17324282393276118⟩), (true, ⟨false, 17143238221124357⟩), (true, ⟨false, 17052716135048476⟩), (true, ⟨false, 17030085613529506⟩), (true, ⟨false, 17024427983149763⟩)], [(false, ⟨false, 34829101593544698⟩), (false, ⟨false, 34621183677089160⟩), (false, ⟨false, 34517224718861391⟩), (false, ⟨false, 34465245239747507⟩), (false, ⟨false, 34439255500190565⟩), (false, ⟨false, 34426260630412094⟩), (false, ⟨false, 34419763195522858⟩), (false, ⟨false, 34416514478078240⟩), (false, ⟨false, 34414890119355931⟩), (false, ⟨false, 34414077939994777⟩), (false, ⟨false, 34413671850314200⟩), (false, ⟨false, 34413468805473911⟩), (true, ⟨false, 16631222671757658⟩), (true, ⟨false, 16434620016061605⟩), (true, ⟨false, 16336318688213579⟩), (true, ⟨false, 16287168024289566⟩), (true, ⟨false, 16262592692327559⟩), (true, ⟨false, 16250305026346556⟩), (true, ⟨false, 16244161193356054⟩), (true, ⟨false, 16241089276860803⟩), (true, ⟨false, 16239553318613178⟩), (true, ⟨false, 16238785339489365⟩), (true, ⟨false, 16238401349927459⟩), (true, ⟨false, 16238209355146506⟩), (false, ⟨false, 34413367283053767⟩), (false, ⟨false, 34413316521843695⟩), (false, ⟨false, 34413291141238659⟩), (false, ⟨false, 34413278450936141⟩), (false, ⟨false, 34413272105784882⟩), (false, ⟨false, 34413268933209252⟩), (false, ⟨false, 34413267346921437⟩), (false, ⟨false, 34413266553777530⟩), (false, ⟨false, 34413266157205576⟩), (false, ⟨false, 34413265958919599⟩), (false, ⟨false, 34413265859776611⟩), (false, ⟨false, 34413265810205117⟩), (true, ⟨false, 16238113357756029⟩), (true, ⟨false, 16238065359060791⟩), (true, ⟨false, 16238041359713172⟩), (true, ⟨false, 16238029360039362⟩), (true, ⟨false, 16238023360202457⟩), (true, ⟨false, 16238020360284005⟩), (true, ⟨false, 16238018860324779⟩), (true, ⟨false, 16238018110345166⟩), (true, ⟨false, 16238017735355359⟩), (true, ⟨false, 16238017547860456⟩), (true, ⟨false, 16238017454113004⟩), (true, ⟨false, 16238017407239278⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_290 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_290 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_291 : SlimCountTreeJ := .split 2 t_bn_p39_289 t_bn_p39_290

private theorem ok_bn_p39_291 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_291 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_289 ok_bn_p39_290

private def t_bn_p39_292 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63590766214533847⟩), (false, ⟨false, 54703529464756810⟩), (false, ⟨false, 50259911089868291⟩), (false, ⟨false, 49149006496146161⟩), (false, ⟨false, 48871280347715628⟩), (false, ⟨false, 48836564579161811⟩), (false, ⟨false, 48819206694884903⟩), (false, ⟨false, 48810527752746449⟩), (true, ⟨false, 17774473499554074⟩), (true, ⟨false, 8887236749777037⟩), (true, ⟨false, 4443618374888518⟩), (true, ⟨false, 2221809187444259⟩), (true, ⟨false, 2082946113228992⟩), (true, ⟨false, 2013514576121359⟩), (true, ⟨false, 2004835633982904⟩)], [(false, ⟨false, 48436248373025614⟩), (false, ⟨false, 48249108683165197⟩), (false, ⟨false, 48155538838234988⟩), (false, ⟨false, 48108753915769884⟩), (false, ⟨false, 48085361454537332⟩), (false, ⟨false, 48073665223921056⟩), (false, ⟨false, 48067817108612918⟩), (false, ⟨false, 48064893050958849⟩), (false, ⟨false, 48063431022131814⟩), (false, ⟨false, 48062700007718297⟩), (false, ⟨false, 47922299551922139⟩), (false, ⟨false, 47887199437973099⟩), (false, ⟨false, 47869649380998579⟩), (false, ⟨false, 47860874352511319⟩), (false, ⟨false, 47856486838267689⟩), (false, ⟨false, 47854293081145874⟩), (false, ⟨false, 47853196202584967⟩), (false, ⟨false, 47852647763304513⟩), (true, ⟨false, 1942184520420938⟩), (true, ⟨false, 1934353131225692⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 56556177418268816⟩), (false, ⟨false, 47913642729840024⟩), (false, ⟨false, 43592375385625628⟩), (false, ⟨false, 41431741713518430⟩), (false, ⟨false, 40351424877464831⟩), (false, ⟨false, 39811266459438031⟩), (false, ⟨false, 39541187250424631⟩), (true, ⟨false, 24809062295819105⟩), (true, ⟨false, 16166527607390313⟩), (true, ⟨false, 11845260263175917⟩), (true, ⟨false, 9684626591068719⟩), (true, ⟨false, 8604309755015120⟩), (true, ⟨false, 8064151336988320⟩), (true, ⟨false, 7794072127974920⟩), (true, ⟨false, 7760312226848245⟩), (true, ⟨false, 7743432276284907⟩)], [(false, ⟨false, 39406147645917931⟩), (false, ⟨false, 39338627843664581⟩), (false, ⟨false, 39304867942537906⟩), (false, ⟨false, 39287987991974569⟩), (false, ⟨false, 39279548016692900⟩), (false, ⟨false, 39275328029052066⟩), (false, ⟨false, 39273218035231649⟩), (false, ⟨false, 39272163038321440⟩), (false, ⟨false, 39271635539866336⟩), (false, ⟨false, 39271371790638784⟩), (false, ⟨false, 39271239916025008⟩), (false, ⟨false, 39271173978718120⟩), (true, ⟨false, 7633712597623214⟩), (true, ⟨false, 7578852758292367⟩), (true, ⟨false, 7551422838626944⟩), (true, ⟨false, 7537707878794232⟩), (true, ⟨false, 7530850398877876⟩), (true, ⟨false, 7527421658919698⟩), (true, ⟨false, 7525707288940609⟩), (true, ⟨false, 7524850103951065⟩), (true, ⟨false, 7524421511456293⟩), (true, ⟨false, 7524207215208907⟩), (true, ⟨false, 7524100067085214⟩), (true, ⟨false, 7524046493023367⟩), (false, ⟨false, 39271141010064676⟩), (false, ⟨false, 39271124525737954⟩), (false, ⟨false, 39271116283574593⟩), (false, ⟨false, 39271112162492912⟩), (false, ⟨false, 39271110101952072⟩), (false, ⟨false, 39271109071681652⟩), (false, ⟨false, 39271108556546442⟩), (false, ⟨false, 39271108298978837⟩), (false, ⟨false, 39271108170195034⟩), (false, ⟨false, 39271108105803133⟩), (false, ⟨false, 39271108073607182⟩), (false, ⟨false, 39271108057509207⟩), (true, ⟨false, 7524019705992444⟩), (true, ⟨false, 7524006312476982⟩), (true, ⟨false, 7523999615719251⟩), (true, ⟨false, 7523996267340386⟩), (true, ⟨false, 7523994593150953⟩), (true, ⟨false, 7523993756056237⟩), (true, ⟨false, 7523993337508879⟩), (true, ⟨false, 7523993128235200⟩), (true, ⟨false, 7523993023598360⟩), (true, ⟨false, 7523992971279940⟩), (true, ⟨false, 7523992945120730⟩), (true, ⟨false, 7523992932041125⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_292 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨5060868, 32000000⟩, lamU := ⟨5482607, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_292 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_293 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4673586], [0, 0, 0, 4791621], [0, 0, 0, 4909657], [0, 0, 0, 5027693], [0, 0, 0, 5145729]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64524873301188044⟩), (false, ⟨false, 62374044191148442⟩), (false, ⟨false, 61298629636128641⟩), (false, ⟨false, 61029775997373691⟩), (false, ⟨false, 60962562587684953⟩), (false, ⟨false, 60928955882840584⟩), (false, ⟨false, 60912152530418400⟩), (false, ⟨false, 60903750854207308⟩), (false, ⟨false, 60899550016101762⟩), (true, ⟨false, 13624555911638241⟩), (true, ⟨false, 10218416933728680⟩), (true, ⟨false, 8515347444773900⟩), (true, ⟨false, 7663812700296510⟩), (true, ⟨false, 7238045328057815⟩), (true, ⟨false, 7184824406527978⟩), (true, ⟨false, 7171519176145518⟩), (true, ⟨false, 7164866560954288⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 4612783], [0, 0, 0, 4730818], [0, 0, 0, 4848854], [0, 0, 0, 4966890], [0, 0, 0, 5084926]⟩) (.active ⟨[0, 0, 330790, 0], [0, 0, 359149, 0], [0, 0, 387507, 0], [0, 0, 415866, 0], [0, 0, 444224, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 4 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5145729], [0, 0, 0, 5263765], [0, 0, 0, 5381800], [0, 0, 0, 5499836], [0, 0, 0, 5617872]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64524873301188044⟩), (false, ⟨false, 63449458746168243⟩), (false, ⟨false, 62911751468658342⟩), (false, ⟨false, 62642897829903392⟩), (false, ⟨false, 62508471010525917⟩), (false, ⟨false, 62441257600837179⟩), (false, ⟨false, 62424454248414994⟩), (true, ⟨false, 14234415738309200⟩), (true, ⟨false, 10675811803731900⟩), (true, ⟨false, 8896509836443250⟩), (true, ⟨false, 8451684344621087⟩), (true, ⟨false, 8340477971665546⟩), (true, ⟨false, 8284874785187776⟩), (true, ⟨false, 8277924386878054⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3920266], [0, 0, 0, 4011446], [0, 0, 0, 4102625], [0, 0, 0, 4193805], [0, 0, 0, 4284985]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4252581], [0, 0, 0, 4434941], [0, 0, 0, 4617300], [0, 0, 0, 4799660], [0, 0, 0, 4982020]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_293 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨5482607, 32000000⟩, lamU := ⟨5904346, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_293 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_294 : SlimCountTreeJ := .split 1 t_bn_p39_292 t_bn_p39_293

private theorem ok_bn_p39_294 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_294 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨5060868, 32000000⟩, lamU := ⟨5482607, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨5482607, 32000000⟩, lamU := ⟨5904346, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_292 ok_bn_p39_293

private def t_bn_p39_295 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5976747], [0, 0, 0, 6598942], [0, 0, 0, 7221137], [0, 0, 0, 7843332], [0, 0, 0, 8465527]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4582685], [0, 0, 0, 5054829], [0, 0, 0, 5526972], [0, 0, 0, 5999115], [0, 0, 0, 6471258]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))

private theorem ok_bn_p39_295 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_295 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_296 : SlimCountTreeJ := .split 2 t_bn_p39_294 t_bn_p39_295

private theorem ok_bn_p39_296 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_296 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_294 ok_bn_p39_295

private def t_bn_p39_297 : SlimCountTreeJ := .split 3 t_bn_p39_291 t_bn_p39_296

private theorem ok_bn_p39_297 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_297 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_291 ok_bn_p39_296

private def t_bn_p39_298 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 56073337404050611⟩), (false, ⟨false, 52718405752218226⟩), (false, ⟨false, 51040939926302033⟩), (false, ⟨false, 50202207013343937⟩), (false, ⟨false, 50189101811578966⟩), (false, ⟨false, 50182549210696481⟩), (true, ⟨false, 13419726607329539⟩), (true, ⟨false, 6709863303664769⟩), (true, ⟨false, 5871130390706672⟩), (true, ⟨false, 5451763934227624⟩), (true, ⟨false, 5346922320107862⟩), (true, ⟨false, 5294501513047981⟩), (true, ⟨false, 5268291109518040⟩)], [(false, ⟨false, 49711990559823017⟩), (false, ⟨false, 49476711234386285⟩), (false, ⟨false, 49359071571667919⟩), (false, ⟨false, 49300251740308736⟩), (false, ⟨false, 49270841824629145⟩), (false, ⟨false, 49256136866789349⟩), (false, ⟨false, 49248784387869451⟩), (false, ⟨false, 49245108148409502⟩), (false, ⟨false, 49243270028679528⟩), (false, ⟨false, 49140306603180177⟩), (false, ⟨false, 49088824890430501⟩), (false, ⟨false, 49063084034055663⟩), (false, ⟨false, 49050213605868244⟩), (false, ⟨false, 49043778391774535⟩), (false, ⟨false, 49040560784727680⟩), (false, ⟨false, 49038951981204253⟩)], .emptyVarId⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_298 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_298 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_299 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5821465], [0, 0, 0, 5470350], [0, 0, 0, 5656450], [0, 0, 0, 6073417], [0, 0, 0, 6490385]⟩) (.active ⟨[0, 0, 381566, 0], [0, 0, 481744, 0], [0, 0, 581921, 0], [0, 0, 682099, 0], [0, 0, 546958, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4785314], [0, 0, 0, 5095315], [0, 0, 0, 5405316], [0, 0, 0, 5715317], [0, 0, 0, 6025318]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 41052551445568372⟩), (false, ⟨false, 34744145988357877⟩), (false, ⟨false, 33167044624055253⟩), (false, ⟨false, 32378493941903941⟩), (false, ⟨false, 32329209524269484⟩), (false, ⟨false, 32323048972065176⟩), (true, ⟨false, 28440512565811777⟩), (true, ⟨false, 22132107108601282⟩), (true, ⟨false, 20555005744298658⟩), (true, ⟨false, 19766455062147346⟩), (true, ⟨false, 19372179721071690⟩), (true, ⟨false, 19175042050533862⟩), (true, ⟨false, 19150399841716633⟩), (true, ⟨false, 19138078737308019⟩)], [(false, ⟨false, 32080092194507813⟩), (false, ⟨false, 31958613805729132⟩), (false, ⟨false, 31897874611339791⟩), (false, ⟨false, 31867505014145121⟩), (false, ⟨false, 31852320215547786⟩), (false, ⟨false, 31844727816249118⟩), (false, ⟨false, 31840931616599784⟩), (false, ⟨false, 31839033516775117⟩), (false, ⟨false, 31838084466862784⟩), (false, ⟨false, 31811503654865007⟩), (false, ⟨false, 31798213248866118⟩), (false, ⟨false, 31791568045866674⟩), (false, ⟨false, 31788245444366952⟩), (false, ⟨false, 31786584143617091⟩), (false, ⟨false, 31785753493242160⟩), (true, ⟨false, 19125131951816154⟩), (true, ⟨false, 19123513603629671⟩), (true, ⟨false, 19122704429536429⟩)], .emptyVarId⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_299 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_299 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_300 : SlimCountTreeJ := .split 2 t_bn_p39_298 t_bn_p39_299

private theorem ok_bn_p39_300 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_300 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_298 ok_bn_p39_299

private def t_bn_p39_301 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63617268100411258⟩), (false, ⟨false, 54905787123704302⟩), (false, ⟨false, 50550046635350824⟩), (false, ⟨false, 49461111513262454⟩), (false, ⟨false, 48916643952218269⟩), (false, ⟨false, 48644410171696177⟩), (false, ⟨false, 48610380949130915⟩), (false, ⟨false, 48593366337848284⟩), (false, ⟨false, 48584859032206969⟩), (true, ⟨false, 17422961953413912⟩), (true, ⟨false, 8711480976706956⟩), (true, ⟨false, 4355740488353478⟩), (true, ⟨false, 2177870244176739⟩), (true, ⟨false, 1633402683132554⟩), (true, ⟨false, 1599373460567292⟩)], [(false, ⟨false, 47987220810904563⟩), (false, ⟨false, 47837811255578961⟩), (false, ⟨false, 47763106477916160⟩), (false, ⟨false, 47725754089084760⟩), (false, ⟨false, 47707077894669060⟩), (false, ⟨false, 47697739797461210⟩), (false, ⟨false, 47693070748857285⟩), (false, ⟨false, 47690736224555322⟩), (false, ⟨false, 47689568962404341⟩), (false, ⟨false, 47688985331328850⟩), (true, ⟨false, 1399451777996380⟩), (true, ⟨false, 1349471357353652⟩), (true, ⟨false, 1336976252192970⟩), (true, ⟨false, 1330728699612629⟩), (true, ⟨false, 1327604923322458⟩), (true, ⟨false, 1326823979249915⟩), (true, ⟨false, 1326433507213644⟩), (false, ⟨false, 47595567882308131⟩), (false, ⟨false, 47548859157797771⟩), (false, ⟨false, 47537181976670181⟩), (false, ⟨false, 47531343386106386⟩), (false, ⟨false, 47528424090824488⟩), (false, ⟨false, 47526964443183539⟩), (false, ⟨false, 47526234619363065⟩), (false, ⟨false, 47525869707452828⟩), (true, ⟨false, 1284982460113217⟩), (true, ⟨false, 1274619698338110⟩), (true, ⟨false, 1269438317450557⟩), (true, ⟨false, 1268142972228668⟩), (true, ⟨false, 1267819135923196⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 4 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 55740071158994160⟩), (false, ⟨false, 55331119272673126⟩), (false, ⟨false, 55126643329512609⟩), (false, ⟨false, 55024405357932350⟩), (false, ⟨false, 54998845865037285⟩), (false, ⟨false, 54992455991813519⟩), (true, ⟨false, 15417921938591982⟩), (true, ⟨false, 11563441453943986⟩), (true, ⟨false, 9636201211619988⟩), (true, ⟨false, 9154391151038988⟩), (true, ⟨false, 8913486120748488⟩), (true, ⟨false, 8898429556355331⟩), (true, ⟨false, 8890901274158753⟩)], [(false, ⟨false, 54606867079466880⟩), (false, ⟨false, 54414072623293560⟩), (false, ⟨false, 54365874009250230⟩), (false, ⟨false, 54341774702228565⟩), (false, ⟨false, 54335749875473148⟩)], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4218004], [0, 0, 0, 4399720], [0, 0, 0, 4581437], [0, 0, 0, 4763154], [0, 0, 0, 4944871]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_301 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_301 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_302 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5961594], [0, 0, 0, 6581596], [0, 0, 0, 7201599], [0, 0, 0, 7821601], [0, 0, 0, 8441603]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4570323], [0, 0, 0, 5040802], [0, 0, 0, 5511281], [0, 0, 0, 5981760], [0, 0, 0, 6452239]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))

private theorem ok_bn_p39_302 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_302 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_303 : SlimCountTreeJ := .split 2 t_bn_p39_301 t_bn_p39_302

private theorem ok_bn_p39_303 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_303 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_301 ok_bn_p39_302

private def t_bn_p39_304 : SlimCountTreeJ := .split 3 t_bn_p39_300 t_bn_p39_303

private theorem ok_bn_p39_304 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_304 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_300 ok_bn_p39_303

private def t_bn_p39_305 : SlimCountTreeJ := .split 0 t_bn_p39_297 t_bn_p39_304

private theorem ok_bn_p39_305 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_305 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_297 ok_bn_p39_304

private def t_bn_p39_306 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 59093872241839800⟩), (false, ⟨false, 55535921249107798⟩), (false, ⟨false, 55091177375016297⟩), (false, ⟨false, 54868805437970547⟩), (false, ⟨false, 54813212453709109⟩), (false, ⟨false, 54785415961578390⟩), (false, ⟨false, 54778466838545710⟩), (true, ⟨false, 14231803970928008⟩), (true, ⟨false, 7115901985464004⟩), (true, ⟨false, 6893530048418253⟩), (true, ⟨false, 6886580925385573⟩)], [(false, ⟨false, 54158691928068590⟩), (false, ⟨false, 53848804472830030⟩), (false, ⟨false, 53693860745210750⟩), (false, ⟨false, 53616388881401110⟩), (false, ⟨false, 53577652949496290⟩), (false, ⟨false, 53558284983543880⟩), (false, ⟨false, 53548601000567675⟩), (false, ⟨false, 53543759009079572⟩), (false, ⟨false, 53541338013335521⟩), (false, ⟨false, 53405724423610150⟩), (false, ⟨false, 53337917628747464⟩), (false, ⟨false, 53304014231316121⟩), (false, ⟨false, 53287062532600450⟩), (false, ⟨false, 53278586683242614⟩), (false, ⟨false, 53274348758563696⟩), (false, ⟨false, 53272229796224237⟩)], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56844299896089520⟩), (false, ⟨false, 56469855157802716⟩), (false, ⟨false, 56458153759731253⟩), (false, ⟨false, 56452303060695521⟩), (true, ⟨false, 14911273578009572⟩), (true, ⟨false, 11183455183507179⟩), (true, ⟨false, 9319545986255982⟩), (true, ⟨false, 8387591387630384⟩), (true, ⟨false, 8154602737973984⟩), (true, ⟨false, 8125479156766934⟩)], [(false, ⟨false, 55727913386334037⟩), (false, ⟨false, 55365718549153295⟩), (false, ⟨false, 55184621130562924⟩), (false, ⟨false, 55139346775915331⟩), (false, ⟨false, 55116709598591535⟩), (false, ⟨false, 55105391009929637⟩), (false, ⟨false, 55099731715598688⟩), (false, ⟨false, 55096902068433213⟩), (false, ⟨false, 55091904590993016⟩), (false, ⟨false, 55089405852272918⟩)], (.coupledZero 15)⟩, [], [6], 4, true⟩) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 15511829323347553⟩), (true, ⟨false, 11633871992510664⟩), (true, ⟨false, 9694893327092220⟩), (true, ⟨false, 8725403994382998⟩), (true, ⟨false, 8240659328028387⟩), (true, ⟨false, 7998286994851081⟩), (true, ⟨false, 7967990453203917⟩), (true, ⟨false, 7960416317792126⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 60223215081108841⟩), (false, ⟨false, 58072385971069239⟩), (false, ⟨false, 57937959151691763⟩), (false, ⟨false, 57921155799269578⟩), (false, ⟨false, 57916954961164032⟩), (true, ⟨false, 12132914138328232⟩), (true, ⟨false, 6066457069164116⟩), (true, ⟨false, 5308149935518601⟩), (true, ⟨false, 4928996368695844⟩), (true, ⟨false, 4739419585284465⟩), (true, ⟨false, 4644631193578776⟩), (true, ⟨false, 4632782644615564⟩), (true, ⟨false, 4626858370133958⟩)], [(false, ⟨false, 57129822921137332⟩), (false, ⟨false, 56933039911130657⟩), (false, ⟨false, 56834648406127319⟩), (false, ⟨false, 56785452653625650⟩), (false, ⟨false, 56760854777374816⟩), (false, ⟨false, 56748555839249399⟩), (false, ⟨false, 56742406370186690⟩), (false, ⟨false, 56739331635655336⟩), (false, ⟨false, 56737794268389659⟩), (false, ⟨false, 56732796323440987⟩), (false, ⟨false, 56731546837203819⟩)], (.coupledZero 15)⟩, [], [4], 3, true⟩)))) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16033471206941952⟩), (true, ⟨false, 12025103405206464⟩), (true, ⟨false, 10020919504338720⟩), (true, ⟨false, 9018827553904848⟩), (true, ⟨false, 8956196807002731⟩), (true, ⟨false, 8924881433551672⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60223215081108841⟩), (false, ⟨false, 59685507803598940⟩), (false, ⟨false, 59416654164843990⟩), (false, ⟨false, 59282227345466515⟩), (false, ⟨false, 59215013935777777⟩), (false, ⟨false, 59181407230933408⟩), (true, ⟨false, 12654556021922630⟩), (true, ⟨false, 6327278010961315⟩), (true, ⟨false, 5931823135276232⟩), (true, ⟨false, 5734095697433691⟩), (true, ⟨false, 5635231978512420⟩), (true, ⟨false, 5585800119051785⟩)], [(false, ⟨false, 58708812944059472⟩), (false, ⟨false, 58472515800622504⟩), (false, ⟨false, 58354367228904020⟩), (false, ⟨false, 58295292943044778⟩), (false, ⟨false, 58265755800115157⟩), (false, ⟨false, 58250987228650346⟩), (false, ⟨false, 58243602942917941⟩), (false, ⟨false, 58239910800051738⟩), (false, ⟨false, 58238064728618637⟩), (false, ⟨false, 58186360306058729⟩), (false, ⟨false, 58160508094778775⟩), (false, ⟨false, 58147581989138798⟩), (false, ⟨false, 58144350462728803⟩), (false, ⟨false, 58142734699523806⟩)], (.coupledZero 16)⟩, [], [6], 4, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16283654554109921⟩), (true, ⟨false, 12212740915582440⟩), (true, ⟨false, 10177284096318700⟩), (true, ⟨false, 9668419891502765⟩), (true, ⟨false, 9413987789094797⟩), (true, ⟨false, 9382183776293801⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 60223215081108841⟩), (false, ⟨false, 59954361442353890⟩), (false, ⟨false, 59819934622976415⟩), (false, ⟨false, 59752721213287677⟩), (false, ⟨false, 59735917860865492⟩), (true, ⟨false, 12885784265565986⟩), (true, ⟨false, 6442892132782993⟩), (true, ⟨false, 6040211374484055⟩), (true, ⟨false, 6015043827090371⟩)], [(false, ⟨false, 59228666659620800⟩), (false, ⟨false, 58975041058998454⟩), (false, ⟨false, 58848228258687281⟩), (false, ⟨false, 58816525058609488⟩), (false, ⟨false, 58800673458570591⟩), (false, ⟨false, 58792747658551143⟩), (false, ⟨false, 58788784758541419⟩), (false, ⟨false, 58786803308536557⟩), (false, ⟨false, 58772805447857677⟩), (false, ⟨false, 58765806517518237⟩), (false, ⟨false, 58762307052348517⟩)], (.coupled 16 ⟨[0, 0, 300871], [0, 0, 303798], [0, 0, 306725], [0, 0, 309653], [0, 0, 312580]⟩)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60223215081108841⟩), (false, ⟨false, 59954361442353890⟩), (false, ⟨false, 59819934622976415⟩), (false, ⟨false, 59786327918132046⟩), (false, ⟨false, 59782127080026499⟩), (true, ⟨false, 12904739369090599⟩), (true, ⟨false, 6452369684545299⟩), (true, ⟨false, 6049096579261217⟩)], [(false, ⟨false, 59271987802584245⟩), (false, ⟨false, 59016918163863118⟩), (false, ⟨false, 58889383344502554⟩), (false, ⟨false, 58857499639662413⟩), (false, ⟨false, 58841557787242342⟩), (false, ⟨false, 58833586861032307⟩), (false, ⟨false, 58829601397927289⟩), (false, ⟨false, 58827608666374780⟩), (false, ⟨false, 58820569887053076⟩), (false, ⟨false, 58817050497392224⟩), (false, ⟨false, 58815290802561798⟩)], (.coupled 16 ⟨[0, 0, 312563], [0, 0, 315490], [0, 0, 318418], [0, 0, 321345], [0, 0, 324272]⟩)⟩, [], [6], 4, true⟩)))))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_306 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_306 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_307 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_307 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_307 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_308 : SlimCountTreeJ := .split 2 t_bn_p39_306 t_bn_p39_307

private theorem ok_bn_p39_308 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_308 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_306 ok_bn_p39_307

private def t_bn_p39_309 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 59149202815032189⟩), (false, ⟨false, 55762498305128758⟩), (false, ⟨false, 54915822177652900⟩), (false, ⟨false, 54492484113914971⟩), (false, ⟨false, 54386649597980488⟩), (false, ⟨false, 54333732340013247⟩), (true, ⟨false, 13546818039613723⟩), (true, ⟨false, 6773409019806861⟩), (true, ⟨false, 6350070956068932⟩), (true, ⟨false, 6138401924199967⟩), (true, ⟨false, 6085484666232726⟩), (true, ⟨false, 6072255351740915⟩)], [(false, ⟨false, 53242313894438899⟩), (false, ⟨false, 52969459283045312⟩), (false, ⟨false, 52833031977348518⟩), (false, ⟨false, 52764818324500121⟩), (false, ⟨false, 52730711498075923⟩), (false, ⟨false, 52713658084863824⟩), (false, ⟨false, 52705131378257774⟩), (false, ⟨false, 52700868024954749⟩), (false, ⟨false, 52698736348303237⟩), (false, ⟨false, 52643296101640074⟩), (false, ⟨false, 52615575978308493⟩), (false, ⟨false, 52601715916642702⟩), (false, ⟨false, 52594785885809807⟩), (false, ⟨false, 52591320870393359⟩), (false, ⟨false, 52589588362685135⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_bn_p39_309 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_309 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_310 : SlimCountTreeJ := .split 0 t_bn_p39_308 t_bn_p39_309

private theorem ok_bn_p39_310 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_310 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_308 ok_bn_p39_309

private def t_bn_p39_311 : SlimCountTreeJ := .split 1 t_bn_p39_305 t_bn_p39_310

private theorem ok_bn_p39_311 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_311 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_305 ok_bn_p39_310

private def t_bn_p39_312 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [6], 4, true⟩)))

private theorem ok_bn_p39_312 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_312 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_313 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)))) (.leaf ⟨⟨[(true, ⟨false, 48905875535197297⟩), (true, ⟨false, 43253052796310396⟩), (true, ⟨false, 40426641426866946⟩), (true, ⟨false, 39013435742145221⟩), (true, ⟨false, 38660134320964789⟩), (true, ⟨false, 38483483610374573⟩), (true, ⟨false, 38395158255079465⟩), (true, ⟨false, 38350995577431911⟩), (true, ⟨false, 38339954908020022⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5520922], [0, 0, 0, 5612102], [0, 0, 0, 5703281], [0, 0, 0, 5794461], [0, 0, 0, 5885641]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))

private theorem ok_bn_p39_313 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨0, 800000⟩, a0U := ⟨23879, 800000⟩ } t_bn_p39_313 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_314 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6562159], [0, 0, 0, 6621177], [0, 0, 0, 6680195], [0, 0, 0, 6739213], [0, 0, 0, 6798230]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6798230], [0, 0, 0, 6857248], [0, 0, 0, 6916266], [0, 0, 0, 6975284], [0, 0, 0, 7034302]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 545731], [0, 0, 555718], [0, 0, 565706], [0, 0, 575694], [0, 0, 585682]⟩)⟩, [], [4], 4, true⟩)) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 7034302], [0, 0, 0, 7093320], [0, 0, 0, 7152338], [0, 0, 0, 7211356], [0, 0, 0, 7270374]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(true, ⟨false, 33304151339919801⟩), (true, ⟨false, 32159450575042056⟩), (true, ⟨false, 32087906777237197⟩), (true, ⟨false, 32052134878334767⟩), (true, ⟨false, 32043191903609159⟩)], [], (.normalized 17 (.active ⟨[0, 0, 0, 4406828], [0, 0, 0, 4442600], [0, 0, 0, 4478373], [0, 0, 0, 4514146], [0, 0, 0, 4549919]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 585682], [0, 0, 595670], [0, 0, 605658], [0, 0, 615645], [0, 0, 625633]⟩)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p39_314 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨23879, 800000⟩, a0U := ⟨47758, 800000⟩ } t_bn_p39_314 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_315 : SlimCountTreeJ := .split 4 t_bn_p39_313 t_bn_p39_314

private theorem ok_bn_p39_315 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ } t_bn_p39_315 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨0, 800000⟩, a0U := ⟨23879, 800000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨23879, 800000⟩, a0U := ⟨47758, 800000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_313 ok_bn_p39_314

private def t_bn_p39_316 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 58075175722356994⟩), (false, ⟨false, 55387336772629430⟩), (false, ⟨false, 54043417297765648⟩), (false, ⟨false, 53371457560333757⟩), (false, ⟨false, 53035477691617812⟩), (false, ⟨false, 52867487757259839⟩), (false, ⟨false, 52783492790080853⟩), (true, ⟨false, 48905875535197297⟩), (true, ⟨false, 43253052796310396⟩), (true, ⟨false, 40426641426866946⟩), (true, ⟨false, 39013435742145221⟩), (true, ⟨false, 38925110386850113⟩), (true, ⟨false, 38880947709202559⟩), (true, ⟨false, 38858866370378782⟩), (true, ⟨false, 38847825700966893⟩)], [], (.normalized 17 (.active ⟨[0, 0, 0, 4545297], [0, 0, 0, 4688389], [0, 0, 0, 4831480], [0, 0, 0, 4974571], [0, 0, 0, 5117662]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))

private theorem ok_bn_p39_316 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨21, 32⟩, uShiftU := ⟨22, 32⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ } t_bn_p39_316 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_317 : SlimCountTreeJ := .split 3 t_bn_p39_315 t_bn_p39_316

private theorem ok_bn_p39_317 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ } t_bn_p39_317 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨21, 32⟩, uShiftU := ⟨22, 32⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_315 ok_bn_p39_316

private def t_bn_p39_318 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_318 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨23879, 400000⟩, a0U := ⟨47758, 400000⟩ } t_bn_p39_318 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_319 : SlimCountTreeJ := .split 4 t_bn_p39_317 t_bn_p39_318

private theorem ok_bn_p39_319 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_319 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨23879, 400000⟩, a0U := ⟨47758, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_317 ok_bn_p39_318

private def t_bn_p39_320 : SlimCountTreeJ := .split 2 t_bn_p39_312 t_bn_p39_319

private theorem ok_bn_p39_320 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_320 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_312 ok_bn_p39_319

private def t_bn_p39_321 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [6], 6, true⟩)))

private theorem ok_bn_p39_321 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_321 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_322 : SlimCountTreeJ := .split 3 t_bn_p39_320 t_bn_p39_321

private theorem ok_bn_p39_322 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_322 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_320 ok_bn_p39_321

private def t_bn_p39_323 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 57984377456782243⟩), (false, ⟨false, 48789748505675697⟩), (false, ⟨false, 44192434030122424⟩), (false, ⟨false, 43617769720678265⟩), (false, ⟨false, 43330437565956185⟩), (false, ⟨false, 43186771488595145⟩), (false, ⟨false, 43177792358760080⟩), (true, ⟨false, 25815907752431819⟩), (true, ⟨false, 16621278801325273⟩), (true, ⟨false, 12023964325772000⟩), (true, ⟨false, 10874635706883682⟩), (true, ⟨false, 10299971397439523⟩), (true, ⟨false, 10290992267604458⟩)], [(false, ⟨false, 43121813096194596⟩), (false, ⟨false, 43093823464911854⟩), (false, ⟨false, 43079828649270483⟩), (false, ⟨false, 43072831241449798⟩), (false, ⟨false, 43069332537539455⟩), (false, ⟨false, 43067583185584284⟩), (false, ⟨false, 43066708509606698⟩), (false, ⟨false, 43039586720895467⟩), (false, ⟨false, 43026025826539851⟩), (false, ⟨false, 43019245379362043⟩), (false, ⟨false, 43017550267567591⟩), (false, ⟨false, 43016702711670365⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63643494346012573⟩), (false, ⟨false, 55111446572653484⟩), (false, ⟨false, 50845422685973939⟩), (false, ⟨false, 48712410742634167⟩), (false, ⟨false, 48445784249716695⟩), (false, ⟨false, 48312471003257959⟩), (false, ⟨false, 48295806847450617⟩), (true, ⟨false, 17064095546718178⟩), (true, ⟨false, 8532047773359089⟩), (true, ⟨false, 4266023886679544⟩), (true, ⟨false, 2133011943339772⟩), (true, ⟨false, 1599758957504829⟩), (true, ⟨false, 1333132464587357⟩), (true, ⟨false, 1199819218128621⟩), (true, ⟨false, 1166490906513937⟩), (true, ⟨false, 1149826750706595⟩)], [(false, ⟨false, 47866704835411561⟩), (false, ⟨false, 47652153829392033⟩), (false, ⟨false, 47544878326382269⟩), (false, ⟨false, 47491240574877387⟩), (false, ⟨false, 47464421699124946⟩), (false, ⟨false, 47451012261248726⟩), (false, ⟨false, 47444307542310616⟩), (false, ⟨false, 47440955182841561⟩), (false, ⟨false, 47439279003107033⟩), (false, ⟨false, 47438440913239769⟩), (false, ⟨false, 47438021868306137⟩), (true, ⟨false, 862370063029946⟩), (true, ⟨false, 718641719191621⟩), (true, ⟨false, 646777547272459⟩), (true, ⟨false, 637794525782563⟩), (true, ⟨false, 636671648096326⟩), (true, ⟨false, 636390928674766⟩), (false, ⟨false, 47330693984679669⟩), (false, ⟨false, 47277030042866435⟩), (false, ⟨false, 47250198071959818⟩), (false, ⟨false, 47236782086506509⟩), (false, ⟨false, 47230074093779855⟩), (false, ⟨false, 47226720097416528⟩), (false, ⟨false, 47225043099234864⟩), (false, ⟨false, 47224204600144032⟩), (false, ⟨false, 47223785350598616⟩), (false, ⟨false, 47223575725825908⟩), (true, ⟨false, 596616495632593⟩), (true, ⟨false, 576729279111506⟩), (true, ⟨false, 566785670850963⟩), (true, ⟨false, 561813866720691⟩), (true, ⟨false, 559327964655555⟩), (true, ⟨false, 558706489139271⟩), (true, ⟨false, 558551120260200⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p39_323 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_323 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_324 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 5, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩)))

private theorem ok_bn_p39_324 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨0, 800000⟩, a0U := ⟨23879, 800000⟩ } t_bn_p39_324 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_325 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 6, true⟩))) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 729183], [0, 0, 742570], [0, 0, 755956], [0, 0, 769343], [0, 0, 782730]⟩)⟩, [], [4], 3, true⟩)) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 51611496964739343⟩), (true, ⟨false, 32038370392926841⟩), (true, ⟨false, 30948878107872228⟩), (true, ⟨false, 30676505036608574⟩), (true, ⟨false, 30667993378131584⟩)], [], (.normalized 17 (.active ⟨[0, 0, 0, 4375958], [0, 0, 0, 4411605], [0, 0, 0, 4447251], [0, 0, 0, 4482898], [0, 0, 0, 4518545]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 782109], [0, 0, 795496], [0, 0, 808883], [0, 0, 822270], [0, 0, 835657]⟩)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p39_325 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨23879, 800000⟩, a0U := ⟨47758, 800000⟩ } t_bn_p39_325 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_326 : SlimCountTreeJ := .split 4 t_bn_p39_324 t_bn_p39_325

private theorem ok_bn_p39_326 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ } t_bn_p39_326 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨0, 800000⟩, a0U := ⟨23879, 800000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨23879, 800000⟩, a0U := ⟨47758, 800000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_324 ok_bn_p39_325

private def t_bn_p39_327 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 58181992609676754⟩), (false, ⟨false, 55520857881779130⟩), (false, ⟨false, 54190290517830318⟩), (false, ⟨false, 54023969597336716⟩), (false, ⟨false, 53940809137089915⟩), (false, ⟨false, 53920019022028215⟩), (true, ⟨false, 48450007136363631⟩), (true, ⟨false, 42809421585645198⟩), (true, ⟨false, 39989128810285981⟩), (true, ⟨false, 39284055616446177⟩), (true, ⟨false, 39239988541831189⟩)], [], (.normalized 17 (.active ⟨[0, 0, 0, 4509408], [0, 0, 0, 4651995], [0, 0, 0, 4794582], [0, 0, 0, 4937169], [0, 0, 0, 5079756]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))

private theorem ok_bn_p39_327 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨21, 32⟩, uShiftU := ⟨22, 32⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ } t_bn_p39_327 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_328 : SlimCountTreeJ := .split 3 t_bn_p39_326 t_bn_p39_327

private theorem ok_bn_p39_328 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ } t_bn_p39_328 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨20, 32⟩, uShiftU := ⟨21, 32⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨21, 32⟩, uShiftU := ⟨22, 32⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_326 ok_bn_p39_327

private def t_bn_p39_329 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_329 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨23879, 400000⟩, a0U := ⟨47758, 400000⟩ } t_bn_p39_329 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_330 : SlimCountTreeJ := .split 4 t_bn_p39_328 t_bn_p39_329

private theorem ok_bn_p39_330 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_330 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨23879, 400000⟩, a0U := ⟨47758, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_328 ok_bn_p39_329

private def t_bn_p39_331 : SlimCountTreeJ := .split 2 t_bn_p39_323 t_bn_p39_330

private theorem ok_bn_p39_331 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_331 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_323 ok_bn_p39_330

private def t_bn_p39_332 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)))

private theorem ok_bn_p39_332 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_332 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_333 : SlimCountTreeJ := .split 3 t_bn_p39_331 t_bn_p39_332

private theorem ok_bn_p39_333 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_333 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_331 ok_bn_p39_332

private def t_bn_p39_334 : SlimCountTreeJ := .split 0 t_bn_p39_322 t_bn_p39_333

private theorem ok_bn_p39_334 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_334 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_322 ok_bn_p39_333

private def t_bn_p39_335 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16283654554109921⟩), (true, ⟨false, 12212740915582440⟩), (true, ⟨false, 10177284096318700⟩), (true, ⟨false, 9668419891502765⟩), (true, ⟨false, 9413987789094797⟩), (true, ⟨false, 9382183776293801⟩)], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60223215081108841⟩), (false, ⟨false, 59954361442353890⟩), (false, ⟨false, 59819934622976415⟩), (false, ⟨false, 59786327918132046⟩), (false, ⟨false, 59782127080026499⟩), (true, ⟨false, 12904739369090599⟩), (true, ⟨false, 6452369684545299⟩), (true, ⟨false, 6049096579261217⟩)], [(false, ⟨false, 59271987802584245⟩), (false, ⟨false, 59016918163863118⟩), (false, ⟨false, 58889383344502554⟩), (false, ⟨false, 58857499639662413⟩), (false, ⟨false, 58841557787242342⟩), (false, ⟨false, 58833586861032307⟩), (false, ⟨false, 58829601397927289⟩), (false, ⟨false, 58827608666374780⟩), (false, ⟨false, 58820569887053076⟩), (false, ⟨false, 58817050497392224⟩), (false, ⟨false, 58815290802561798⟩)], (.coupledZero 17)⟩, [], [4], 5, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16283654554109921⟩), (true, ⟨false, 12212740915582440⟩), (true, ⟨false, 10177284096318700⟩), (true, ⟨false, 9668419891502765⟩), (true, ⟨false, 9413987789094797⟩), (true, ⟨false, 9382183776293801⟩)], [], (.coupledZero 15)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60223215081108841⟩), (false, ⟨false, 59954361442353890⟩), (false, ⟨false, 59819934622976415⟩), (false, ⟨false, 59786327918132046⟩), (false, ⟨false, 59782127080026499⟩), (true, ⟨false, 12904739369090599⟩), (true, ⟨false, 6452369684545299⟩), (true, ⟨false, 6049096579261217⟩)], [(false, ⟨false, 59271987802584245⟩), (false, ⟨false, 59016918163863118⟩), (false, ⟨false, 58889383344502554⟩), (false, ⟨false, 58857499639662413⟩), (false, ⟨false, 58841557787242342⟩), (false, ⟨false, 58833586861032307⟩), (false, ⟨false, 58829601397927289⟩), (false, ⟨false, 58827608666374780⟩), (false, ⟨false, 58820569887053076⟩), (false, ⟨false, 58817050497392224⟩), (false, ⟨false, 58815290802561798⟩)], (.coupledZero 16)⟩, [], [6], 4, true⟩)))) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16283654554109921⟩), (true, ⟨false, 12212740915582440⟩), (true, ⟨false, 10177284096318700⟩), (true, ⟨false, 9668419891502765⟩), (true, ⟨false, 9413987789094797⟩), (true, ⟨false, 9382183776293801⟩)], [], (.coupledZero 15)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60223215081108841⟩), (false, ⟨false, 59954361442353890⟩), (false, ⟨false, 59819934622976415⟩), (false, ⟨false, 59786327918132046⟩), (false, ⟨false, 59782127080026499⟩), (true, ⟨false, 12904739369090599⟩), (true, ⟨false, 6452369684545299⟩), (true, ⟨false, 6049096579261217⟩)], [(false, ⟨false, 59271987802584245⟩), (false, ⟨false, 59016918163863118⟩), (false, ⟨false, 58889383344502554⟩), (false, ⟨false, 58857499639662413⟩), (false, ⟨false, 58841557787242342⟩), (false, ⟨false, 58833586861032307⟩), (false, ⟨false, 58829601397927289⟩), (false, ⟨false, 58827608666374780⟩), (false, ⟨false, 58820569887053076⟩), (false, ⟨false, 58817050497392224⟩), (false, ⟨false, 58815290802561798⟩)], (.coupledZero 16)⟩, [], [4], 4, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16283654554109921⟩), (true, ⟨false, 12212740915582440⟩), (true, ⟨false, 10177284096318700⟩), (true, ⟨false, 9668419891502765⟩), (true, ⟨false, 9413987789094797⟩), (true, ⟨false, 9382183776293801⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60223215081108841⟩), (false, ⟨false, 59954361442353890⟩), (false, ⟨false, 59819934622976415⟩), (false, ⟨false, 59786327918132046⟩), (false, ⟨false, 59782127080026499⟩), (true, ⟨false, 12904739369090599⟩), (true, ⟨false, 6452369684545299⟩), (true, ⟨false, 6049096579261217⟩)], [(false, ⟨false, 59271987802584245⟩), (false, ⟨false, 59016918163863118⟩), (false, ⟨false, 58889383344502554⟩), (false, ⟨false, 58857499639662413⟩), (false, ⟨false, 58841557787242342⟩), (false, ⟨false, 58833586861032307⟩), (false, ⟨false, 58829601397927289⟩), (false, ⟨false, 58827608666374780⟩), (false, ⟨false, 58820569887053076⟩), (false, ⟨false, 58817050497392224⟩), (false, ⟨false, 58815290802561798⟩)], (.coupledZero 16)⟩, [], [4], 4, true⟩))))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_335 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_335 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_336 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 16283654554109921⟩), (true, ⟨false, 12212740915582440⟩), (true, ⟨false, 10177284096318700⟩), (true, ⟨false, 9668419891502765⟩), (true, ⟨false, 9413987789094797⟩), (true, ⟨false, 9382183776293801⟩)], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60223215081108841⟩), (false, ⟨false, 59954361442353890⟩), (false, ⟨false, 59819934622976415⟩), (false, ⟨false, 59786327918132046⟩), (false, ⟨false, 59782127080026499⟩), (true, ⟨false, 12904739369090599⟩), (true, ⟨false, 6452369684545299⟩), (true, ⟨false, 6049096579261217⟩)], [(false, ⟨false, 59271987802584245⟩), (false, ⟨false, 59016918163863118⟩), (false, ⟨false, 58889383344502554⟩), (false, ⟨false, 58857499639662413⟩), (false, ⟨false, 58841557787242342⟩), (false, ⟨false, 58833586861032307⟩), (false, ⟨false, 58829601397927289⟩), (false, ⟨false, 58827608666374780⟩), (false, ⟨false, 58820569887053076⟩), (false, ⟨false, 58817050497392224⟩), (false, ⟨false, 58815290802561798⟩)], (.coupledZero 16)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 62835415708678384⟩), (false, ⟨false, 59839857802383952⟩), (false, ⟨false, 59793052210098101⟩), (false, ⟨false, 59781350812026638⟩), (true, ⟨false, 16283654554109921⟩), (true, ⟨false, 12212740915582440⟩), (true, ⟨false, 11195012505950570⟩), (true, ⟨false, 10686148301134635⟩), (true, ⟨false, 10654344288333639⟩)], [(false, ⟨false, 59315123232616799⟩), (false, ⟨false, 59082009442911879⟩), (false, ⟨false, 58965452548059419⟩), (false, ⟨false, 58907174100633189⟩), (false, ⟨false, 58878034876920074⟩), (false, ⟨false, 58863465265063517⟩), (false, ⟨false, 58856180459135238⟩), (false, ⟨false, 58852538056171099⟩), (false, ⟨false, 58825212919871764⟩), (false, ⟨false, 58818381635796930⟩), (false, ⟨false, 58814965993759513⟩)], (.coupledZero 18)⟩, [], [6], 5, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 62835415708678384⟩), (false, ⟨false, 59839857802383952⟩), (false, ⟨false, 59793052210098101⟩), (false, ⟨false, 59781350812026638⟩), (true, ⟨false, 16283654554109921⟩), (true, ⟨false, 12212740915582440⟩), (true, ⟨false, 11195012505950570⟩), (true, ⟨false, 10686148301134635⟩), (true, ⟨false, 10654344288333639⟩)], [(false, ⟨false, 59315123232616799⟩), (false, ⟨false, 59082009442911879⟩), (false, ⟨false, 58965452548059419⟩), (false, ⟨false, 58907174100633189⟩), (false, ⟨false, 58878034876920074⟩), (false, ⟨false, 58863465265063517⟩), (false, ⟨false, 58856180459135238⟩), (false, ⟨false, 58852538056171099⟩), (false, ⟨false, 58825212919871764⟩), (false, ⟨false, 58818381635796930⟩), (false, ⟨false, 58814965993759513⟩)], .fast⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_336 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_336 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_337 : SlimCountTreeJ := .split 3 t_bn_p39_335 t_bn_p39_336

private theorem ok_bn_p39_337 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_337 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_335 ok_bn_p39_336

private def t_bn_p39_338 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_338 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_338 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_339 : SlimCountTreeJ := .split 2 t_bn_p39_337 t_bn_p39_338

private theorem ok_bn_p39_339 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_339 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_337 ok_bn_p39_338

private def t_bn_p39_340 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 4 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 63020494834805052⟩), (false, ⟨false, 60117476491573954⟩), (false, ⟨false, 58665967319958405⟩), (false, ⟨false, 57940212734150631⟩), (false, ⟨false, 57577335441246744⟩), (false, ⟨false, 57554655610440251⟩), (false, ⟨false, 57543315695037004⟩), (false, ⟨false, 57537645737335381⟩), (true, ⟨false, 14891978950231512⟩), (true, ⟨false, 11168984212673634⟩), (true, ⟨false, 9307486843894695⟩), (true, ⟨false, 8842112501699960⟩), (true, ⟨false, 8609425330602592⟩), (true, ⟨false, 8493081745053908⟩), (true, ⟨false, 8463995848666737⟩), (true, ⟨false, 8449452900473151⟩)], [(false, ⟨false, 56791691927215573⟩), (false, ⟨false, 56605203474685621⟩), (false, ⟨false, 56511959248420645⟩), (false, ⟨false, 56465337135288157⟩), (false, ⟨false, 56442026078721913⟩), (false, ⟨false, 56430370550438791⟩), (false, ⟨false, 56424542786297230⟩), (false, ⟨false, 56421628904226449⟩), (false, ⟨false, 56379366231848292⟩), (false, ⟨false, 56358234895659214⟩), (false, ⟨false, 56347669227564675⟩), (false, ⟨false, 56342386393517405⟩), (false, ⟨false, 56339744976493770⟩)], (.coupledZero 15)⟩, [], [6], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 63020494834805052⟩), (false, ⟨false, 60117476491573954⟩), (false, ⟨false, 59391721905766179⟩), (false, ⟨false, 59028844612862292⟩), (false, ⟨false, 58938125289636320⟩), (false, ⟨false, 58892765628023334⟩), (false, ⟨false, 58887095670321710⟩), (true, ⟨false, 15446664301234009⟩), (true, ⟨false, 11584998225925506⟩), (true, ⟨false, 9654165188271255⟩), (true, ⟨false, 9533488123417864⟩), (true, ⟨false, 9473149590991168⟩)], [(false, ⟨false, 58471948454855983⟩), (false, ⟨false, 58264374847123120⟩), (false, ⟨false, 58160588043256688⟩), (false, ⟨false, 58108694641323472⟩), (false, ⟨false, 58082747940356864⟩), (false, ⟨false, 58069774589873560⟩), (false, ⟨false, 58063287914631908⟩), (false, ⟨false, 58060044577011082⟩), (false, ⟨false, 57962719109811139⟩), (false, ⟨false, 57914056376211168⟩), (false, ⟨false, 57889725009411182⟩), (false, ⟨false, 57877559326011189⟩), (false, ⟨false, 57871476484311193⟩), (false, ⟨false, 57868435063461195⟩)], (.coupledZero 16)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63020494834805052⟩), (false, ⟨false, 60117476491573954⟩), (false, ⟨false, 60026757168347982⟩), (false, ⟨false, 60015417252944735⟩), (false, ⟨false, 60009747295243112⟩), (true, ⟨false, 15913496301856584⟩), (true, ⟨false, 11935122226392438⟩), (true, ⟨false, 10940528707526401⟩), (true, ⟨false, 10443231948093383⟩), (true, ⟨false, 10381069853164255⟩), (true, ⟨false, 10349988805699691⟩), (true, ⟨false, 10342218543833550⟩)], [(false, ⟨false, 59559517216498591⟩), (false, ⟨false, 59334402177126331⟩), (false, ⟨false, 59221844657440201⟩), (false, ⟨false, 59165565897597136⟩), (false, ⟨false, 59137426517675603⟩), (false, ⟨false, 59123356827714837⟩), (false, ⟨false, 59116321982734454⟩), (false, ⟨false, 59112804560244262⟩), (false, ⟨false, 59086417021602024⟩), (false, ⟨false, 59079820136941464⟩), (false, ⟨false, 59076521694611184⟩)], (.coupledZero 18)⟩, [], [6], 4, true⟩)))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 61515881077275050⟩), (false, ⟨false, 60521287558409013⟩), (false, ⟨false, 60272639178692504⟩), (false, ⟨false, 60148314988834249⟩), (false, ⟨false, 60132774465101967⟩), (true, ⟨false, 15913496301856584⟩), (true, ⟨false, 11935122226392438⟩), (true, ⟨false, 10940528707526401⟩), (true, ⟨false, 10443231948093383⟩), (true, ⟨false, 10427691424361101⟩)], [(false, ⟨false, 59678699787299357⟩), (false, ⟨false, 59451662448398052⟩), (false, ⟨false, 59338143778947400⟩), (false, ⟨false, 59281384444222074⟩), (false, ⟨false, 59253004776859411⟩), (false, ⟨false, 59238814943178079⟩), (false, ⟨false, 59231720026337413⟩), (false, ⟨false, 59228172567917080⟩), (false, ⟨false, 59121721100788184⟩), (false, ⟨false, 59095108234005960⟩), (false, ⟨false, 59081801800614848⟩), (false, ⟨false, 59075148583919292⟩), (false, ⟨false, 59071821975571514⟩)], (.coupledZero 18)⟩, [], [4], 4, true⟩))) .leafJointInward)

private theorem ok_bn_p39_340 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_340 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_341 : SlimCountTreeJ := .split 0 t_bn_p39_339 t_bn_p39_340

private theorem ok_bn_p39_341 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_341 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_339 ok_bn_p39_340

private def t_bn_p39_342 : SlimCountTreeJ := .split 1 t_bn_p39_334 t_bn_p39_341

private theorem ok_bn_p39_342 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_342 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_334 ok_bn_p39_341

private def t_bn_p39_343 : SlimCountTreeJ := .split 3 t_bn_p39_311 t_bn_p39_342

private theorem ok_bn_p39_343 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_343 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_311 ok_bn_p39_342

private def t_bn_p39_344 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p39_344 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ } t_bn_p39_344 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_345 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.split 1 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[(false, ⟨false, 27239567809029646⟩), (false, ⟨false, 23652718833227657⟩), (false, ⟨false, 23204362711252408⟩), (false, ⟨false, 23092273680758595⟩), (false, ⟨false, 23036229165511689⟩), (false, ⟨false, 23008206907888236⟩), (false, ⟨false, 23001201343482372⟩), (false, ⟨false, 22997698561279440⟩), (true, ⟨false, 47646536685813915⟩), (true, ⟨false, 38486425288135041⟩), (true, ⟨false, 33906369589295604⟩), (true, ⟨false, 32761355664585744⟩), (true, ⟨false, 32188848702230814⟩), (true, ⟨false, 32045721961642081⟩), (true, ⟨false, 32009940276494898⟩), (true, ⟨false, 31992049433921306⟩), (true, ⟨false, 31983104012634510⟩)], [], .emptyVarId⟩, [], [], 0, false⟩))) .leafJointInward) .leafJointInward))) .leafJointInward) .leafJointInward)

private theorem ok_bn_p39_345 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 800000⟩, a0U := ⟨23879, 800000⟩ } t_bn_p39_345 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_346 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward) .leafJointInward)

private theorem ok_bn_p39_346 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨23879, 800000⟩, a0U := ⟨47758, 800000⟩ } t_bn_p39_346 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_347 : SlimCountTreeJ := .split 4 t_bn_p39_345 t_bn_p39_346

private theorem ok_bn_p39_347 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ } t_bn_p39_347 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 800000⟩, a0U := ⟨23879, 800000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨23879, 800000⟩, a0U := ⟨47758, 800000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_345 ok_bn_p39_346

private def t_bn_p39_348 : SlimCountTreeJ := .split 0 t_bn_p39_344 t_bn_p39_347

private theorem ok_bn_p39_348 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ } t_bn_p39_348 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_344 ok_bn_p39_347

private def t_bn_p39_349 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_349 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨23879, 400000⟩, a0U := ⟨47758, 400000⟩ } t_bn_p39_349 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_350 : SlimCountTreeJ := .split 4 t_bn_p39_348 t_bn_p39_349

private theorem ok_bn_p39_350 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_350 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨23879, 400000⟩, a0U := ⟨47758, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_348 ok_bn_p39_349

private def t_bn_p39_351 : SlimCountTreeJ := .split 2 t_bn_p39_343 t_bn_p39_350

private theorem ok_bn_p39_351 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_351 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_343 ok_bn_p39_350

private def t_bn_p39_352 : SlimCountTreeJ := .split 1 t_bn_p39_286 t_bn_p39_351

private theorem ok_bn_p39_352 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_352 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_286 ok_bn_p39_351

private def t_bn_p39_353 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, false⟩))))))

private theorem ok_bn_p39_353 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_353 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_354 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p39_354 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_354 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_355 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 24)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 24)⟩, [], [4, 6], 6, true⟩)) .leafJointInward)))

private theorem ok_bn_p39_355 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_355 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_356 : SlimCountTreeJ := .split 3 t_bn_p39_354 t_bn_p39_355

private theorem ok_bn_p39_356 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_356 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_354 ok_bn_p39_355

private def t_bn_p39_357 : SlimCountTreeJ :=
  (.split 0 .leafJointInward (.split 4 (.split 2 (.split 1 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 27151244134448321⟩), (false, ⟨false, 25335738727901995⟩), (false, ⟨false, 24881862376265413⟩), (false, ⟨false, 24768393288356267⟩), (false, ⟨false, 24711658744401694⟩), (false, ⟨false, 24683291472424408⟩), (false, ⟨false, 24676199654430086⟩), (true, ⟨false, 47678197247220192⟩), (true, ⟨false, 38445592455663131⟩), (true, ⟨false, 33829290059884601⟩), (true, ⟨false, 33685030610016521⟩), (true, ⟨false, 33612900885082481⟩), (true, ⟨false, 33603884669465726⟩)], [], (.coupledZero 17)⟩, [], [4], 3, true⟩)) .leafJointInward))) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[(false, ⟨false, 45616453717562442⟩), (false, ⟨false, 40014859739098032⟩), (false, ⟨false, 38614461244481929⟩), (false, ⟨false, 37914261997173878⟩), (false, ⟨false, 37564162373519852⟩), (false, ⟨false, 37389112561692839⟩), (false, ⟨false, 37345350108736086⟩), (false, ⟨false, 37323468882257709⟩), (true, ⟨false, 40416175621034890⟩), (true, ⟨false, 34814581642570480⟩), (true, ⟨false, 33414183147954377⟩), (true, ⟨false, 32713983900646326⟩), (true, ⟨false, 32538934088819313⟩), (true, ⟨false, 32527993475580124⟩)], [(false, ⟨false, 37277996958482332⟩), (false, ⟨false, 37266628977538488⟩), (false, ⟨false, 37263786982302527⟩), (true, ⟨false, 32113617749145867⟩), (true, ⟨false, 32010023817537302⟩), (true, ⟨false, 31958226851733020⟩), (true, ⟨false, 31945277610281949⟩), (true, ⟨false, 31938802989556414⟩), (true, ⟨false, 31935565679193646⟩), (true, ⟨false, 31933947024012262⟩), (true, ⟨false, 31933137696421570⟩), (false, ⟨false, 37174708194125373⟩), (false, ⟨false, 37152438497081084⟩), (false, ⟨false, 37141303648558940⟩), (false, ⟨false, 37135736224297868⟩), (false, ⟨false, 37135040296265234⟩), (true, ⟨false, 31922512110357837⟩), (true, ⟨false, 31919855713841904⟩), (true, ⟨false, 31918527515583937⟩)], (.coupled 20 ⟨[0, 0, 210780], [0, 0, 249094], [0, 0, 287407], [0, 0, 325721], [0, 0, 364034]⟩)⟩, [], [4], 3, true⟩))) .leafJointInward) .leafJointInward)))

private theorem ok_bn_p39_357 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ } t_bn_p39_357 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_358 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_358 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨23879, 400000⟩, a0U := ⟨47758, 400000⟩ } t_bn_p39_358 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_359 : SlimCountTreeJ := .split 4 t_bn_p39_357 t_bn_p39_358

private theorem ok_bn_p39_359 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_359 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 400000⟩, a0U := ⟨23879, 400000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨23879, 400000⟩, a0U := ⟨47758, 400000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_357 ok_bn_p39_358

private def t_bn_p39_360 : SlimCountTreeJ := .split 2 t_bn_p39_356 t_bn_p39_359

private theorem ok_bn_p39_360 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_360 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_356 ok_bn_p39_359

private def t_bn_p39_361 : SlimCountTreeJ := .split 1 t_bn_p39_353 t_bn_p39_360

private theorem ok_bn_p39_361 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_361 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_353 ok_bn_p39_360

private def t_bn_p39_362 : SlimCountTreeJ := .split 3 t_bn_p39_352 t_bn_p39_361

private theorem ok_bn_p39_362 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_362 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_352 ok_bn_p39_361

private def t_bn_p39_363 : SlimCountTreeJ := .split 1 t_bn_p39_225 t_bn_p39_362

private theorem ok_bn_p39_363 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨421739, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_363 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_225 ok_bn_p39_362

private def t_bn_p39_364 : SlimCountTreeJ := .split 3 t_bn_p39_212 t_bn_p39_363

private theorem ok_bn_p39_364 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨421739, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_364 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨421739, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨421739, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_212 ok_bn_p39_363

private def t_bn_p39_365 : SlimCountTreeJ :=
  (.split 1 (.split 4 (.split 2 (.split 1 (.split 0 .leafJointInward (.split 4 (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) .leafJointInward) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_bn_p39_365 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 2000000⟩, lamU := ⟨843478, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_365 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_366 : SlimCountTreeJ := .split 1 t_bn_p39_364 t_bn_p39_365

private theorem ok_bn_p39_366 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 5
      spec_bn_p39.rootBoxShift t_bn_p39_366 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨421739, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 2000000⟩, lamU := ⟨843478, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_364 ok_bn_p39_365

private def t_bn_p39_367 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))))))

private theorem ok_bn_p39_367 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_367 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_368 : SlimCountTreeJ :=
  (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))) (.leafRhoFloor ⟨25776585, 1000000000⟩ ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))

private theorem ok_bn_p39_368 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨421739, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_368 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_369 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p39_369 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_369 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_370 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_370 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_370 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_371 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p39_371 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_371 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_372 : SlimCountTreeJ := .split 0 t_bn_p39_370 t_bn_p39_371

private theorem ok_bn_p39_372 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_372 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_370 ok_bn_p39_371

private def t_bn_p39_373 : SlimCountTreeJ := .split 1 t_bn_p39_369 t_bn_p39_372

private theorem ok_bn_p39_373 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_373 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 16000000⟩, lamU := ⟨1265217, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 16000000⟩, lamU := ⟨1686956, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_369 ok_bn_p39_372

private def t_bn_p39_374 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_374 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_374 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_375 : SlimCountTreeJ := .split 3 t_bn_p39_373 t_bn_p39_374

private theorem ok_bn_p39_375 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_375 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_373 ok_bn_p39_374

private def t_bn_p39_376 : SlimCountTreeJ := .split 1 t_bn_p39_368 t_bn_p39_375

private theorem ok_bn_p39_376 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_376 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨421739, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 8000000⟩, lamU := ⟨843478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_368 ok_bn_p39_375

private def t_bn_p39_377 : SlimCountTreeJ := .split 3 t_bn_p39_367 t_bn_p39_376

private theorem ok_bn_p39_377 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_377 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_367 ok_bn_p39_376

private def t_bn_p39_378 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_bn_p39_378 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_378 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_379 : SlimCountTreeJ :=
  (.split 0 (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) .leafJointInward))))))

private theorem ok_bn_p39_379 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_379 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_380 : SlimCountTreeJ := .split 1 t_bn_p39_378 t_bn_p39_379

private theorem ok_bn_p39_380 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_380 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_378 ok_bn_p39_379

private def t_bn_p39_381 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_bn_p39_381 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_381 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_382 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_bn_p39_382 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_382 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_383 : SlimCountTreeJ := .split 2 t_bn_p39_381 t_bn_p39_382

private theorem ok_bn_p39_383 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_383 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_381 ok_bn_p39_382

private def t_bn_p39_384 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))))

private theorem ok_bn_p39_384 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_384 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_385 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))))

private theorem ok_bn_p39_385 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_385 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_386 : SlimCountTreeJ := .split 2 t_bn_p39_384 t_bn_p39_385

private theorem ok_bn_p39_386 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_386 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_384 ok_bn_p39_385

private def t_bn_p39_387 : SlimCountTreeJ := .split 0 t_bn_p39_383 t_bn_p39_386

private theorem ok_bn_p39_387 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_387 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_383 ok_bn_p39_386

private def t_bn_p39_388 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))))

private theorem ok_bn_p39_388 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_388 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_389 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_389 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_389 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_390 : SlimCountTreeJ := .split 3 t_bn_p39_388 t_bn_p39_389

private theorem ok_bn_p39_390 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_390 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_388 ok_bn_p39_389

private def t_bn_p39_391 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p39_391 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_391 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_392 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 23167296149088023⟩), (false, ⟨false, 23123366580292923⟩), (false, ⟨false, 23101401795895373⟩), (false, ⟨false, 23090419403696598⟩), (false, ⟨false, 23084928207597210⟩), (true, ⟨false, 43377831418008624⟩), (true, ⟨false, 39457695584563487⟩), (true, ⟨false, 38967678605382844⟩), (true, ⟨false, 38722670115792523⟩), (true, ⟨false, 38692044054593732⟩), (true, ⟨false, 38676731023994337⟩), (true, ⟨false, 38669074508694639⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 17539709], [0, 0, 0, 16917587], [0, 0, 0, 16295464], [0, 0, 0, 15673342], [0, 0, 0, 15051220]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p39_392 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_392 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_393 : SlimCountTreeJ := .split 3 t_bn_p39_391 t_bn_p39_392

private theorem ok_bn_p39_393 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_393 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_391 ok_bn_p39_392

private def t_bn_p39_394 : SlimCountTreeJ := .split 2 t_bn_p39_390 t_bn_p39_393

private theorem ok_bn_p39_394 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_394 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_390 ok_bn_p39_393

private def t_bn_p39_395 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))))

private theorem ok_bn_p39_395 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_395 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_396 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_bn_p39_396 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_396 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_397 : SlimCountTreeJ := .split 3 t_bn_p39_395 t_bn_p39_396

private theorem ok_bn_p39_397 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_397 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_395 ok_bn_p39_396

private def t_bn_p39_398 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 0 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) .leafJointInward)))

private theorem ok_bn_p39_398 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_398 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_399 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p39_399 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_399 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_400 : SlimCountTreeJ :=
  (.split 0 (.split 4 (.split 4 (.split 2 (.slim (.split 4 (.leaf ⟨⟨[(true, ⟨false, 43876899117132378⟩), (true, ⟨false, 41809550897381731⟩), (true, ⟨false, 40775876787506408⟩), (true, ⟨false, 40259039732568746⟩), (true, ⟨false, 40000621205099915⟩), (true, ⟨false, 39936016573232707⟩), (true, ⟨false, 39903714257299103⟩), (true, ⟨false, 39887563099332301⟩), (true, ⟨false, 39879487520348900⟩)], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25809949320475217⟩), (false, ⟨false, 25272242042965316⟩), (false, ⟨false, 25003388404210366⟩), (false, ⟨false, 24969781699365997⟩), (false, ⟨false, 24965580861260450⟩), (true, ⟨false, 41345208155262772⟩), (true, ⟨false, 37843434456228880⟩), (true, ⟨false, 36092547606711934⟩), (true, ⟨false, 35654825894332697⟩), (true, ⟨false, 35600110680285292⟩), (true, ⟨false, 35572753073261590⟩)], [], .fast⟩, [], [6], 5, true⟩))) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) .leafJointInward))

private theorem ok_bn_p39_400 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_400 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_401 : SlimCountTreeJ := .split 1 t_bn_p39_399 t_bn_p39_400

private theorem ok_bn_p39_401 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_401 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4217390, 32000000⟩, lamU := ⟨4639129, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨4639129, 32000000⟩, lamU := ⟨5060868, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_399 ok_bn_p39_400

private def t_bn_p39_402 : SlimCountTreeJ := .split 3 t_bn_p39_398 t_bn_p39_401

private theorem ok_bn_p39_402 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_402 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_398 ok_bn_p39_401

private def t_bn_p39_403 : SlimCountTreeJ := .split 2 t_bn_p39_397 t_bn_p39_402

private theorem ok_bn_p39_403 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_403 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_397 ok_bn_p39_402

private def t_bn_p39_404 : SlimCountTreeJ := .split 0 t_bn_p39_394 t_bn_p39_403

private theorem ok_bn_p39_404 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_404 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_394 ok_bn_p39_403

private def t_bn_p39_405 : SlimCountTreeJ := .split 1 t_bn_p39_387 t_bn_p39_404

private theorem ok_bn_p39_405 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_405 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_387 ok_bn_p39_404

private def t_bn_p39_406 : SlimCountTreeJ := .split 3 t_bn_p39_380 t_bn_p39_405

private theorem ok_bn_p39_406 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_406 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_380 ok_bn_p39_405

private def t_bn_p39_407 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54892200340566672⟩), (false, ⟨false, 48425750684854651⟩), (false, ⟨false, 48021597581372649⟩), (false, ⟨false, 47819521029631648⟩), (false, ⟨false, 47769001891696398⟩), (false, ⟨false, 47743742322728773⟩), (true, ⟨false, 12932899311424041⟩), (true, ⟨false, 6466449655712020⟩), (true, ⟨false, 4849837241784015⟩), (true, ⟨false, 4041531034820012⟩), (true, ⟨false, 3991011896884761⟩), (true, ⟨false, 3965752327917136⟩), (true, ⟨false, 3959437435675229⟩)], [(false, ⟨false, 47020687161030505⟩), (false, ⟨false, 46659159580181371⟩), (false, ⟨false, 46478395789756804⟩), (false, ⟨false, 46433204842150662⟩), (false, ⟨false, 46410609368347591⟩), (false, ⟨false, 46399311631446055⟩), (false, ⟨false, 46393662762995287⟩), (false, ⟨false, 46390838328769903⟩), (false, ⟨false, 46389426111657211⟩), (false, ⟨false, 46380773523605424⟩), (false, ⟨false, 46376447229579531⟩), (false, ⟨false, 46374284082566584⟩), (false, ⟨false, 46373202509060111⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p39_407 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_407 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_408 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 58867067571362083⟩), (false, ⟨false, 55550896872376178⟩), (false, ⟨false, 53892811522883226⟩), (false, ⟨false, 53685550854196607⟩), (false, ⟨false, 53633735687024952⟩), (false, ⟨false, 53627258791128495⟩), (true, ⟨false, 13264682795943617⟩), (true, ⟨false, 6632341397971808⟩), (true, ⟨false, 5803298723225332⟩), (true, ⟨false, 5596038054538713⟩), (true, ⟨false, 5570130470952885⟩), (true, ⟨false, 5557176679159971⟩), (true, ⟨false, 5550699783263514⟩)], [(false, ⟨false, 52624149539164741⟩), (false, ⟨false, 52122594913182864⟩), (false, ⟨false, 51997206256687394⟩), (false, ⟨false, 51934511928439659⟩), (false, ⟨false, 51903164764315792⟩), (false, ⟨false, 51887491182253858⟩), (false, ⟨false, 51879654391222891⟩), (false, ⟨false, 51875735995707408⟩), (false, ⟨false, 51873776797949666⟩), (false, ⟨false, 51824781547773641⟩), (false, ⟨false, 51800283922685628⟩), (false, ⟨false, 51788035110141622⟩), (false, ⟨false, 51781910703869619⟩), (false, ⟨false, 51778848500733617⟩), (false, ⟨false, 51777317399165616⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward))

private theorem ok_bn_p39_408 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_408 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_409 : SlimCountTreeJ := .split 1 t_bn_p39_407 t_bn_p39_408

private theorem ok_bn_p39_409 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_409 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_407 ok_bn_p39_408

private def t_bn_p39_410 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39882136362359851⟩), (false, ⟨false, 36366879353176446⟩), (false, ⟨false, 34609250848584744⟩), (false, ⟨false, 34169843722436818⟩), (false, ⟨false, 34059991940899836⟩), (false, ⟨false, 34032528995515590⟩), (false, ⟨false, 34025663259169528⟩), (true, ⟨false, 29049967138609512⟩), (true, ⟨false, 22019453120242703⟩)], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 38771702564880013⟩), (false, ⟨false, 32296405445253123⟩), (false, ⟨false, 31486993305299761⟩), (false, ⟨false, 31461699175926218⟩), (false, ⟨false, 31449052111239446⟩), (true, ⟨false, 27939533341129674⟩), (true, ⟨false, 21464236221502784⟩), (true, ⟨false, 19845411941596061⟩), (true, ⟨false, 19794823682848975⟩), (true, ⟨false, 19769529553475432⟩)], [(false, ⟨false, 31273178867939033⟩), (false, ⟨false, 31229210557113929⟩), (false, ⟨false, 31218218479407653⟩), (false, ⟨false, 31212722440554515⟩), (false, ⟨false, 31209974421127946⟩), (false, ⟨false, 31208600411414661⟩), (false, ⟨false, 31207285105729654⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 40354628768057812⟩), (false, ⟨false, 36852126834588497⟩), (false, ⟨false, 35100875867853840⟩), (false, ⟨false, 34663063126170175⟩), (false, ⟨false, 34444156755328343⟩), (false, ⟨false, 34334703569907427⟩), (true, ⟨false, 28673164679105339⟩), (true, ⟨false, 21668160812166710⟩), (true, ⟨false, 21613434219456251⟩), (true, ⟨false, 21586070923101022⟩)], [], (.ownSingle 9)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p39_410 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_410 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_411 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))

private theorem ok_bn_p39_411 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_411 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_412 : SlimCountTreeJ := .split 1 t_bn_p39_410 t_bn_p39_411

private theorem ok_bn_p39_412 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_412 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2530434, 16000000⟩, lamU := ⟨2952173, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2952173, 16000000⟩, lamU := ⟨3373912, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_410 ok_bn_p39_411

private def t_bn_p39_413 : SlimCountTreeJ := .split 3 t_bn_p39_409 t_bn_p39_412

private theorem ok_bn_p39_413 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_413 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_409 ok_bn_p39_412

private def t_bn_p39_414 : SlimCountTreeJ :=
  (.split 4 (.split 0 .leafJointInward (.split 4 (.split 2 (.split 1 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) .leafJointInward) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_414 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_414 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_415 : SlimCountTreeJ := .split 2 t_bn_p39_413 t_bn_p39_414

private theorem ok_bn_p39_415 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_415 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_413 ok_bn_p39_414

private def t_bn_p39_416 : SlimCountTreeJ := .split 1 t_bn_p39_406 t_bn_p39_415

private theorem ok_bn_p39_416 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_416 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_406 ok_bn_p39_415

private def t_bn_p39_417 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p39_417 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_417 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_418 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p39_418 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_418 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_419 : SlimCountTreeJ := .split 2 t_bn_p39_417 t_bn_p39_418

private theorem ok_bn_p39_419 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_419 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_417 ok_bn_p39_418

private def t_bn_p39_420 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p39_420 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_420 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_421 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 14717670], [0, 0, 0, 14095846], [0, 0, 0, 13474022], [0, 0, 0, 12852198], [0, 0, 0, 12230374]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_421 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_421 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_422 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p39_422 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_422 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_423 : SlimCountTreeJ := .split 3 t_bn_p39_421 t_bn_p39_422

private theorem ok_bn_p39_423 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_423 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_421 ok_bn_p39_422

private def t_bn_p39_424 : SlimCountTreeJ := .split 2 t_bn_p39_420 t_bn_p39_423

private theorem ok_bn_p39_424 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_424 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_420 ok_bn_p39_423

private def t_bn_p39_425 : SlimCountTreeJ := .split 0 t_bn_p39_419 t_bn_p39_424

private theorem ok_bn_p39_425 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_425 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_419 ok_bn_p39_424

private def t_bn_p39_426 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩))))

private theorem ok_bn_p39_426 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_426 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_427 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 2, true⟩)))) (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p39_427 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_427 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_428 : SlimCountTreeJ := .split 2 t_bn_p39_426 t_bn_p39_427

private theorem ok_bn_p39_428 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_9 spec_bn_p39 6
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_428 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_426 ok_bn_p39_427

private def t_bn_p39_429 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p39_429 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_429 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_430 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 14776212], [0, 0, 0, 14154388], [0, 0, 0, 13532564], [0, 0, 0, 12910739], [0, 0, 0, 12288915]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.split 0 (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 14945433], [0, 0, 0, 14322637], [0, 0, 0, 13699842], [0, 0, 0, 13077047], [0, 0, 0, 12454251]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 14940380], [0, 0, 0, 14318556], [0, 0, 0, 13696732], [0, 0, 0, 13074907], [0, 0, 0, 12453083]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p39_430 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_430 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_431 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)))) (.split 0 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [2, 3, 4, 6, 8], 6, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p39_431 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_431 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_432 : SlimCountTreeJ := .split 3 t_bn_p39_430 t_bn_p39_431

private theorem ok_bn_p39_432 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_432 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_430 ok_bn_p39_431

private def t_bn_p39_433 : SlimCountTreeJ := .split 2 t_bn_p39_429 t_bn_p39_432

private theorem ok_bn_p39_433 :
    checkJointSubtreeFast sqN_bn_p39 pc_bn_p39_10 spec_bn_p39 6
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_433 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_429 ok_bn_p39_432

private def t_bn_p39_434 : SlimCountTreeJ := .split 0 t_bn_p39_428 t_bn_p39_433

private theorem ok_bn_p39_434 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_434 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p39_9_eq pc_bn_p39_10_eq ok_bn_p39_428 ok_bn_p39_433

private def t_bn_p39_435 : SlimCountTreeJ := .split 1 t_bn_p39_425 t_bn_p39_434

private theorem ok_bn_p39_435 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_435 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1686956, 16000000⟩, lamU := ⟨2108695, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨2108695, 16000000⟩, lamU := ⟨2530434, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_425 ok_bn_p39_434

private def t_bn_p39_436 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p39_436 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_436 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_437 : SlimCountTreeJ := .split 3 t_bn_p39_435 t_bn_p39_436

private theorem ok_bn_p39_437 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_437 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_435 ok_bn_p39_436

private def t_bn_p39_438 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 11471266], [0, 0, 0, 11000154], [0, 0, 0, 10529041], [0, 0, 0, 10057929], [0, 0, 0, 9586816]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p39_438 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_438 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_439 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p39_439 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_439 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_440 : SlimCountTreeJ := .split 3 t_bn_p39_438 t_bn_p39_439

private theorem ok_bn_p39_440 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_440 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_438 ok_bn_p39_439

private def t_bn_p39_441 : SlimCountTreeJ :=
  (.split 4 (.split 0 .leafJointInward (.split 4 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 23768726849043128⟩), (false, ⟨false, 21107592121145504⟩), (false, ⟨false, 19777024757196692⟩), (false, ⟨false, 19111741075222286⟩), (false, ⟨false, 18779099234235083⟩), (false, ⟨false, 18758309119173382⟩), (true, ⟨false, 41608169978301485⟩), (true, ⟨false, 35410578821203778⟩), (true, ⟨false, 34635879926566564⟩), (true, ⟨false, 34611670586109151⟩), (true, ⟨false, 34599565915880444⟩), (true, ⟨false, 34593513580766091⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_441 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_441 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_442 : SlimCountTreeJ := .split 2 t_bn_p39_440 t_bn_p39_441

private theorem ok_bn_p39_442 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_442 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_440 ok_bn_p39_441

private def t_bn_p39_443 : SlimCountTreeJ := .split 1 t_bn_p39_437 t_bn_p39_442

private theorem ok_bn_p39_443 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_443 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_437 ok_bn_p39_442

private def t_bn_p39_444 : SlimCountTreeJ := .split 3 t_bn_p39_416 t_bn_p39_443

private theorem ok_bn_p39_444 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_444 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_416 ok_bn_p39_443

private def t_bn_p39_445 : SlimCountTreeJ := .split 1 t_bn_p39_377 t_bn_p39_444

private theorem ok_bn_p39_445 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨421739, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_445 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_377 ok_bn_p39_444

private def t_bn_p39_446 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_446 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_446 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_447 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p39_447 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_447 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_448 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 0 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_448 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_448 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_449 : SlimCountTreeJ := .split 1 t_bn_p39_447 t_bn_p39_448

private theorem ok_bn_p39_449 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_449 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨843478, 8000000⟩, lamU := ⟨1265217, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨1265217, 8000000⟩, lamU := ⟨1686956, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_447 ok_bn_p39_448

private def t_bn_p39_450 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_450 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_450 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_451 : SlimCountTreeJ := .split 3 t_bn_p39_449 t_bn_p39_450

private theorem ok_bn_p39_451 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_451 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_449 ok_bn_p39_450

private def t_bn_p39_452 : SlimCountTreeJ := .split 1 t_bn_p39_446 t_bn_p39_451

private theorem ok_bn_p39_452 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨421739, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_452 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨421739, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 4000000⟩, lamU := ⟨843478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_446 ok_bn_p39_451

private def t_bn_p39_453 : SlimCountTreeJ := .split 3 t_bn_p39_445 t_bn_p39_452

private theorem ok_bn_p39_453 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨421739, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_453 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨421739, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨421739, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_445 ok_bn_p39_452

private def t_bn_p39_454 : SlimCountTreeJ :=
  (.split 1 (.split 4 (.split 2 (.split 1 (.split 0 .leafJointInward (.split 4 (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) .leafJointInward) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_bn_p39_454 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 2000000⟩, lamU := ⟨843478, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ } t_bn_p39_454 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_455 : SlimCountTreeJ := .split 1 t_bn_p39_453 t_bn_p39_454

private theorem ok_bn_p39_455 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 6
      spec_bn_p39.rootBoxShift t_bn_p39_455 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨421739, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨421739, 2000000⟩, lamU := ⟨843478, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨23879, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p39_453 ok_bn_p39_454

private def t_bn_p39_456 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_bn_p39_456 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 7
      spec_bn_p39.rootBoxShift t_bn_p39_456 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_457 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_457 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 8
      spec_bn_p39.rootBoxShift t_bn_p39_457 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_458 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_458 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 9
      spec_bn_p39.rootBoxShift t_bn_p39_458 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_459 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_459 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 10
      spec_bn_p39.rootBoxShift t_bn_p39_459 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_460 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_460 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 11
      spec_bn_p39.rootBoxShift t_bn_p39_460 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_461 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_461 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 12
      spec_bn_p39.rootBoxShift t_bn_p39_461 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_462 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_462 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 13
      spec_bn_p39.rootBoxShift t_bn_p39_462 = true := by
  prawitz_kernel_rfl

private def t_bn_p39_463 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p39_463 :
    checkJointSubtreeFast sqN_bn_p39 rc0_bn_p39 spec_bn_p39 14
      spec_bn_p39.rootBoxShift t_bn_p39_463 = true := by
  prawitz_kernel_rfl

private def roots_bn_p39 : List SlimCountTreeJ :=
  [t_bn_p39_1, t_bn_p39_2, t_bn_p39_3, t_bn_p39_4, t_bn_p39_5, t_bn_p39_366, t_bn_p39_455, t_bn_p39_456, t_bn_p39_457, t_bn_p39_458, t_bn_p39_459, t_bn_p39_460, t_bn_p39_461, t_bn_p39_462, t_bn_p39_463]

private theorem roots_bn_p39_ok :
    checkJointCountForestFast spec_bn_p39 roots_bn_p39 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p39_eq rc0_bn_p39_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p39_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p39_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p39_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p39_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p39_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p39_366
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p39_455
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p39_456
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p39_457
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p39_458
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p39_459
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p39_460
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p39_461
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p39_462
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_bn_p39_463
    (by decide))))))))))))))))

theorem bn_p39_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p39 P H) :
    Real.sqrt (spec_bn_p39.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p39.n H - gaussianCDF (H / Real.sqrt (spec_bn_p39.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p39_ok

end BerryEsseen.Data.Finite12To14.N14

end
