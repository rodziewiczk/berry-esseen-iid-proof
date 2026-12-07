module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p39 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨39, 100⟩, pU := ⟨40, 100⟩,
    lamMax := ⟨153787, 500000⟩, d0 := ⟨20709, 200000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨3, 2⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨182351, 500000⟩, outer1 := ⟨31681, 62500⟩,
    hMinus := ⟨1592031, 1000000⟩, hPlus := ⟨1539679, 1000000⟩,
    dCap := ⟨57859, 62500⟩,
    bCharge := ⟨8261, 1000000⟩, gCharge := ⟨8860731, 1000000⟩, hCharge := ⟨745741, 250000⟩,
    gapA := ⟨571849, 1000000⟩, gapB := ⟨492909, 500000⟩,
    quads := [
    { a := ⟨false, 401601, 500000⟩, fPlus := ⟨false, 277539, 1000000⟩, fMinus := ⟨false, 58429, 100000⟩, qBudget := ⟨29783, 62500⟩ },
    { a := ⟨false, 837943, 1000000⟩, fPlus := ⟨false, 277539, 1000000⟩, fMinus := ⟨false, 58429, 100000⟩, qBudget := ⟨261647, 500000⟩ },
    { a := ⟨false, 200877, 250000⟩, fPlus := ⟨false, 277441, 1000000⟩, fMinus := ⟨false, 584509, 1000000⟩, qBudget := ⟨238391, 500000⟩ },
    { a := ⟨false, 83827, 100000⟩, fPlus := ⟨false, 277441, 1000000⟩, fMinus := ⟨false, 584509, 1000000⟩, qBudget := ⟨261779, 500000⟩ },
    { a := ⟨false, 680459, 1000000⟩, fPlus := ⟨false, 68437, 250000⟩, fMinus := ⟨false, 296391, 500000⟩, qBudget := ⟨486399, 1000000⟩ },
    { a := ⟨false, 711099, 1000000⟩, fPlus := ⟨false, 68437, 250000⟩, fMinus := ⟨false, 296391, 500000⟩, qBudget := ⟨133381, 250000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 137691, 1000000⟩, ⟨false, 253257, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p39 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_b0_p39_eq :
    sqN_b0_p39 = sqrtCheckedF (DInterval.ofNat spec_b0_p39.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p39 : ProbSlabCache :=
  { n := 14, pL := ⟨39, 100⟩, pU := ⟨40, 100⟩,
    massTbl := [(⟨false, 903477299768181⟩, ⟨false, 1138721262511280⟩), (⟨false, 8432454797836342⟩, ⟨false, 10192488677559986⟩), (⟨false, 36540637457290876⟩, ⟨false, 42357309504286140⟩), (⟨false, 97441699886108760⟩, ⟨false, 108323611191289312⟩), (⟨false, 178643116457866060⟩, ⟨false, 190454218037144061⟩), (⟨false, 238190821943820746⟩, ⟨false, 243531623063889160⟩), (⟨false, 233550818839956618⟩, ⟨false, 238190821943822748⟩), (⟨false, 170650715405306136⟩, ⟨false, 181478721481007808⟩), (⟨false, 95466486282066900⟩, ⟨false, 105862587530588889⟩), (⟨false, 40690633497273760⟩, ⟨false, 47050038902484618⟩), (⟨false, 13007661527816956⟩, ⟨false, 15683346300828206⟩), (⟨false, 3024135914067632⟩, ⟨false, 3802023345655444⟩), (⟨false, 483365986264889⟩, ⟨false, 633670557609271⟩), (⟨false, 47544195370308⟩, ⟨false, 64991852062508⟩), (⟨false, 2171222036817⟩, ⟨false, 3094850098214⟩)],
    cumHiTbl := [⟨false, 1138721262511280⟩, ⟨false, 11331209940071266⟩, ⟨false, 53688519444357406⟩, ⟨false, 162012130635646718⟩, ⟨false, 352466348672790779⟩, ⟨false, 595997971736679939⟩, ⟨false, 829548790576639560⟩, ⟨false, 1000199505981949128⟩, ⟨false, 1095665992264019031⟩, ⟨false, 1136356625761294793⟩, ⟨false, 1149364287289112750⟩, ⟨false, 1152388423203180746⟩, ⟨false, 1152871789189445726⟩, ⟨false, 1152919333384816062⟩, ⟨false, 1152921504606852881⟩],
    cdfMidTbl := [⟨⟨false, 1014787210175551⟩, ⟨false, 1014787210175552⟩⟩, ⟨⟨false, 10290445511449587⟩, ⟨false, 10290445511449616⟩⟩, ⟨⟨false, 49654499542062990⟩, ⟨false, 49654499542063110⟩⟩, ⟨⟨false, 152456491886474714⟩, ⟨false, 152456491886475198⟩⟩, ⟨⟨false, 337032796323031747⟩, ⟨false, 337032796323033232⟩⟩, ⟨⟨false, 578049788893081443⟩, ⟨false, 578049788893084930⟩⟩, ⟨⟨false, 814087091533996218⟩, ⟨false, 814087091534002708⟩⟩, ⟨⟨false, 990209376385304442⟩, ⟨false, 990209376385314364⟩⟩, ⟨⟨false, 1090824689941887267⟩, ⟨false, 1090824689941900192⟩⟩, ⟨⟨false, 1134618683170372767⟩, ⟨false, 1134618683170387694⟩⟩, ⟨⟨false, 1148915069389588868⟩, ⟨false, 1148915069389604796⟩⟩, ⟨⟨false, 1152309252744414040⟩, ⟨false, 1152309252744430332⟩⟩, ⟨⟨false, 1152863262011007368⟩, ⟨false, 1152863262011023751⟩⟩, ⟨⟨false, 1152918909477073308⟩, ⟨false, 1152918909477089719⟩⟩, ⟨⟨false, 1152921504606836714⟩, ⟨false, 1152921504606853126⟩⟩] }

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
      spec_b0_p39.rootBoxShift t_b0_p39_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_6 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p39_6 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))

private theorem ok_b0_p39_7 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_7 = true := by
  prawitz_kernel_rfl

private def pc_b0_p39_8 : ProbSlabCache :=
  { n := 14, pL := ⟨78, 200⟩, pU := ⟨79, 200⟩,
    massTbl := [(⟨false, 1014787210175551⟩, ⟨false, 1138721262511280⟩), (⟨false, 9275658301274036⟩, ⟨false, 10192488677559986⟩), (⟨false, 39364054030613403⟩, ⟨false, 42357309504286140⟩), (⟨false, 102801992344411724⟩, ⟨false, 108323611191289312⟩), (⟨false, 184576304436557033⟩, ⟨false, 190454218037144061⟩), (⟨false, 241016992570049696⟩, ⟨false, 243531623063889160⟩), (⟨false, 233550818839956618⟩, ⟨false, 236037302640917778⟩), (⟨false, 170650715405306136⟩, ⟨false, 176122284851311656⟩), (⟨false, 95466486282066900⟩, ⟨false, 100615313556585828⟩), (⟨false, 40690633497273760⟩, ⟨false, 43793993228487502⟩), (⟨false, 13007661527816956⟩, ⟨false, 14296386219217102⟩), (⟨false, 3024135914067632⟩, ⟨false, 3394183354825536⟩), (⟨false, 483365986264889⟩, ⟨false, 554009266593419⟩), (⟨false, 47544195370308⟩, ⟨false, 55647466065968⟩), (⟨false, 2171222036817⟩, ⟨false, 2595129763407⟩)],
    cumHiTbl := [⟨false, 1138721262511280⟩, ⟨false, 11331209940071266⟩, ⟨false, 53688519444357406⟩, ⟨false, 162012130635646718⟩, ⟨false, 352466348672790779⟩, ⟨false, 595997971736679939⟩, ⟨false, 829548790576639560⟩, ⟨false, 1000199505981949128⟩, ⟨false, 1095665992264019031⟩, ⟨false, 1136356625761294793⟩, ⟨false, 1149364287289112750⟩, ⟨false, 1152388423203180746⟩, ⟨false, 1152871789189445726⟩, ⟨false, 1152919333384816062⟩, ⟨false, 1152921504606852881⟩],
    cdfMidTbl := [⟨⟨false, 1075097103074833⟩, ⟨false, 1075097103074835⟩⟩, ⟨⟨false, 10799637977801091⟩, ⟨false, 10799637977801121⟩⟩, ⟨⟨false, 51638707782978644⟩, ⟨false, 51638707782978765⟩⟩, ⟨⟨false, 157181653616935548⟩, ⟨false, 157181653616936033⟩⟩, ⟨⟨false, 344704974044140310⟩, ⟨false, 344704974044141796⟩⟩, ⟨⟨false, 587019058876001352⟩, ⟨false, 587019058876004840⟩⟩, ⟨⟨false, 821854313929100052⟩, ⟨false, 821854313929106543⟩⟩, ⟨⟨false, 995254126008284028⟩, ⟨false, 995254126008293951⟩⟩, ⟨⟨false, 1093282106190908520⟩, ⟨false, 1093282106190921446⟩⟩, ⟨⟨false, 1135505406297003628⟩, ⟨false, 1135505406297018556⟩⟩, ⟨⟨false, 1149145443574075834⟩, ⟨false, 1149145443574091763⟩⟩, ⟨⟨false, 1152350061385523978⟩, ⟨false, 1152350061385540271⟩⟩, ⟨⟨false, 1152867679694574730⟩, ⟨false, 1152867679694591114⟩⟩, ⟨⟨false, 1152919130200760844⟩, ⟨false, 1152919130200777256⟩⟩, ⟨⟨false, 1152921504606837040⟩, ⟨false, 1152921504606853453⟩⟩] }

private theorem pc_b0_p39_8_eq :
    pc_b0_p39_8 = buildProbSlabCache spec_b0_p39.n ⟨78, 200⟩ ⟨79, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p39_9 : ProbSlabCache :=
  { n := 14, pL := ⟨79, 200⟩, pU := ⟨80, 200⟩,
    massTbl := [(⟨false, 903477299768181⟩, ⟨false, 1014787210175552⟩), (⟨false, 8432454797836342⟩, ⟨false, 9275658301274064⟩), (⟨false, 36540637457290876⟩, ⟨false, 39364054030613494⟩), (⟨false, 97441699886108760⟩, ⟨false, 102801992344412088⟩), (⟨false, 178643116457866060⟩, ⟨false, 184576304436558034⟩), (⟨false, 238190821943820746⟩, ⟨false, 241016992570051698⟩), (⟨false, 236037302640914775⟩, ⟨false, 238190821943822748⟩), (⟨false, 176122284851308224⟩, ⟨false, 181478721481007808⟩), (⟨false, 100615313556582825⟩, ⟨false, 105862587530588889⟩), (⟨false, 43793993228485500⟩, ⟨false, 47050038902484618⟩), (⟨false, 14296386219216101⟩, ⟨false, 15683346300828206⟩), (⟨false, 3394183354825172⟩, ⟨false, 3802023345655444⟩), (⟨false, 554009266593328⟩, ⟨false, 633670557609271⟩), (⟨false, 55647466065940⟩, ⟨false, 64991852062508⟩), (⟨false, 2595129763406⟩, ⟨false, 3094850098214⟩)],
    cumHiTbl := [⟨false, 1014787210175552⟩, ⟨false, 10290445511449616⟩, ⟨false, 49654499542063110⟩, ⟨false, 152456491886475198⟩, ⟨false, 337032796323033232⟩, ⟨false, 578049788893084930⟩, ⟨false, 814087091534002708⟩, ⟨false, 990209376385314364⟩, ⟨false, 1090824689941900192⟩, ⟨false, 1134618683170387694⟩, ⟨false, 1148915069389604796⟩, ⟨false, 1152309252744430332⟩, ⟨false, 1152863262011023751⟩, ⟨false, 1152918909477089719⟩, ⟨false, 1152921504606853126⟩],
    cdfMidTbl := [⟨⟨false, 957631575256438⟩, ⟨false, 957631575256439⟩⟩, ⟨⟨false, 9802809527625028⟩, ⟨false, 9802809527625043⟩⟩, ⟨⟨false, 47734309169836385⟩, ⟨false, 47734309169836491⟩⟩, ⟨⟨false, 147835694117746913⟩, ⟨false, 147835694117747383⟩⟩, ⟨⟨false, 329451173654982657⟩, ⟨false, 329451173654984128⟩⟩, ⟨⟨false, 569093175699966195⟩, ⟨false, 569093175699969668⟩⟩, ⟨⟨false, 806249264860663902⟩, ⟨false, 806249264860670378⟩⟩, ⟨⟨false, 985065237245017206⟩, ⟨false, 985065237245030546⟩⟩, ⟨⟨false, 1088292507610052022⟩, ⟨false, 1088292507610068365⟩⟩, ⟨⟨false, 1133695373413759434⟩, ⟨false, 1133695373413777779⟩⟩, ⟨⟨false, 1148672667319961061⟩, ⟨false, 1148672667319981408⟩⟩, ⟨⟨false, 1152265861934953225⟩, ⟨false, 1152265861934973936⟩⟩, ⟨⟨false, 1152858515403608564⟩, ⟨false, 1152858515403629366⟩⟩, ⟨⟨false, 1152918669825259496⟩, ⟨false, 1152918669825280326⟩⟩, ⟨⟨false, 1152921504606837000⟩, ⟨false, 1152921504606857831⟩⟩] }

private theorem pc_b0_p39_9_eq :
    pc_b0_p39_9 = buildProbSlabCache spec_b0_p39.n ⟨79, 200⟩ ⟨80, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p39_10 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p39_10 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_10 = true := by
  prawitz_kernel_rfl

private def pc_b0_p39_11 : ProbSlabCache :=
  { n := 14, pL := ⟨156, 400⟩, pU := ⟨157, 400⟩,
    massTbl := [(⟨false, 1075097103074833⟩, ⟨false, 1138721262511280⟩), (⟨false, 9724540874726258⟩, ⟨false, 10192488677559986⟩), (⟨false, 40839069805177553⟩, ⟨false, 42357309504286140⟩), (⟨false, 105542945833956904⟩, ⟨false, 108323611191289312⟩), (⟨false, 187523320427204762⟩, ⟨false, 190454218037144061⟩), (⟨false, 242314084831861042⟩, ⟨false, 243531623063889160⟩), (⟨false, 233550818839956618⟩, ⟨false, 234835255053101703⟩), (⟨false, 170650715405306136⟩, ⟨false, 173399812079187408⟩), (⟨false, 95466486282066900⟩, ⟨false, 98027980182627495⟩), (⟨false, 40690633497273760⟩, ⟨false, 42223300106097110⟩), (⟨false, 13007661527816956⟩, ⟨false, 13640037277073207⟩), (⟨false, 3024135914067632⟩, ⟨false, 3204617811448508⟩), (⟨false, 483365986264889⟩, ⟨false, 517618309050843⟩), (⟨false, 47544195370308⟩, ⟨false, 51450506186142⟩), (⟨false, 2171222036817⟩, ⟨false, 2374406076197⟩)],
    cumHiTbl := [⟨false, 1138721262511280⟩, ⟨false, 11331209940071266⟩, ⟨false, 53688519444357406⟩, ⟨false, 162012130635646718⟩, ⟨false, 352466348672790779⟩, ⟨false, 595997971736679939⟩, ⟨false, 829548790576639560⟩, ⟨false, 1000199505981949128⟩, ⟨false, 1095665992264019031⟩, ⟨false, 1136356625761294793⟩, ⟨false, 1149364287289112750⟩, ⟨false, 1152388423203180746⟩, ⟨false, 1152871789189445726⟩, ⟨false, 1152919333384816062⟩, ⟨false, 1152921504606852881⟩],
    cdfMidTbl := [⟨⟨false, 1106484613098445⟩, ⟨false, 1106484613098447⟩⟩, ⟨⟨false, 11062574088657749⟩, ⟨false, 11062574088657779⟩⟩, ⟨⟨false, 52655313386451251⟩, ⟨false, 52655313386451372⟩⟩, ⟨⟨false, 159583669856343299⟩, ⟨false, 159583669856343784⟩⟩, ⟨⟨false, 348574599695069314⟩, ⟨false, 348574599695070800⟩⟩, ⟨⟨false, 591507499241356264⟩, ⟨false, 591507499241359752⟩⟩, ⟨⟨false, 825710777140703020⟩, ⟨false, 825710777140709511⟩⟩, ⟨⟨false, 997739233538463268⟩, ⟨false, 997739233538473191⟩⟩, ⟨⟨false, 1094483162688230167⟩, ⟨false, 1094483162688243093⟩⟩, ⟨⟨false, 1135935386950895383⟩, ⟨false, 1135935386950910311⟩⟩, ⟨⟨false, 1149256276267337090⟩, ⟨false, 1149256276267353019⟩⟩, ⟨⟨false, 1152369539926882402⟩, ⟨false, 1152369539926898695⟩⟩, ⟨⟨false, 1152869771716121402⟩, ⟨false, 1152869771716137877⟩⟩, ⟨⟨false, 1152919233902200008⟩, ⟨false, 1152919233902216497⟩⟩, ⟨⟨false, 1152921504606841047⟩, ⟨false, 1152921504606857537⟩⟩] }

private theorem pc_b0_p39_11_eq :
    pc_b0_p39_11 = buildProbSlabCache spec_b0_p39.n ⟨156, 400⟩ ⟨157, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p39_12 : ProbSlabCache :=
  { n := 14, pL := ⟨157, 400⟩, pU := ⟨158, 400⟩,
    massTbl := [(⟨false, 1014787210175551⟩, ⟨false, 1075097103074834⟩), (⟨false, 9275658301274036⟩, ⟨false, 9724540874726286⟩), (⟨false, 39364054030613403⟩, ⟨false, 40839069805177644⟩), (⟨false, 102801992344411724⟩, ⟨false, 105542945833957268⟩), (⟨false, 184576304436557033⟩, ⟨false, 187523320427205763⟩), (⟨false, 241016992570049696⟩, ⟨false, 242314084831863044⟩), (⟨false, 234835255053098700⟩, ⟨false, 236037302640917778⟩), (⟨false, 173399812079183976⟩, ⟨false, 176122284851311656⟩), (⟨false, 98027980182624492⟩, ⟨false, 100615313556585828⟩), (⟨false, 42223300106095108⟩, ⟨false, 43793993228487502⟩), (⟨false, 13640037277072206⟩, ⟨false, 14296386219217102⟩), (⟨false, 3204617811448144⟩, ⟨false, 3394183354825536⟩), (⟨false, 517618309050752⟩, ⟨false, 554009266593419⟩), (⟨false, 51450506186114⟩, ⟨false, 55647466065968⟩), (⟨false, 2374406076196⟩, ⟨false, 2595129763407⟩)],
    cumHiTbl := [⟨false, 1075097103074834⟩, ⟨false, 10799637977801120⟩, ⟨false, 51638707782978764⟩, ⟨false, 157181653616936032⟩, ⟨false, 344704974044141795⟩, ⟨false, 587019058876004839⟩, ⟨false, 821854313929106542⟩, ⟨false, 995254126008293950⟩, ⟨false, 1093282106190921445⟩, ⟨false, 1135505406297018555⟩, ⟨false, 1149145443574091762⟩, ⟨false, 1152350061385540270⟩, ⟨false, 1152867679694591113⟩, ⟨false, 1152919130200777255⟩, ⟨false, 1152921504606853452⟩],
    cdfMidTbl := [⟨⟨false, 1044538043936971⟩, ⟨false, 1044538043936973⟩⟩, ⟨⟨false, 10542296340353557⟩, ⟨false, 10542296340353573⟩⟩, ⟨⟨false, 50638502756668879⟩, ⟨false, 50638502756669077⟩⟩, ⟨⟨false, 154805966848539695⟩, ⟨false, 154805966848540257⟩⟩, ⟨⟨false, 340857648847679652⟩, ⟨false, 340857648847681215⟩⟩, ⟨⟨false, 582533029588830008⟩, ⟨false, 582533029588833573⟩⟩, ⟨⟨false, 817979663403660446⟩, ⟨false, 817979663403670017⟩⟩, ⟨⟨false, 992744175101268278⟩, ⟨false, 992744175101281281⟩⟩, ⟨⟨false, 1092062666929418873⟩, ⟨false, 1092062666929434879⟩⟩, ⟨⟨false, 1135066549989030347⟩, ⟨false, 1135066549989048355⟩⟩, ⟨⟨false, 1149031728508388413⟩, ⟨false, 1149031728508407422⟩⟩, ⟨⟨false, 1152329971232735165⟩, ⟨false, 1152329971232754902⟩⟩, ⟨⟨false, 1152865510644162640⟩, ⟨false, 1152865510644182468⟩⟩, ⟨⟨false, 1152919022115883382⟩, ⟨false, 1152919022115903224⟩⟩, ⟨⟨false, 1152921504606839499⟩, ⟨false, 1152921504606859342⟩⟩] }

private theorem pc_b0_p39_12_eq :
    pc_b0_p39_12 = buildProbSlabCache spec_b0_p39.n ⟨157, 400⟩ ⟨158, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p39_13 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p39_13 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨153787, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_14 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 9)⟩, [], [10], 6, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [12], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16304052], [0, 0, 0, 15263266], [0, 0, 0, 14222481], [0, 0, 0, 13181696], [0, 0, 0, 12140910]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16272181], [0, 0, 0, 15237358], [0, 0, 0, 14202535], [0, 0, 0, 13167713], [0, 0, 0, 12132890]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p39_14 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨153787, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_15 : SlimCountTreeJ := .split 3 t_b0_p39_13 t_b0_p39_14

private theorem ok_b0_p39_15 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨153787, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨153787, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨153787, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_13 ok_b0_p39_14

private def t_b0_p39_16 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20572504], [0, 0, 0, 19531718], [0, 0, 0, 18490933], [0, 0, 0, 17450148], [0, 0, 0, 16409363]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 4, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11203484], [0, 0, 0, 10495557], [0, 0, 0, 9787630], [0, 0, 0, 9079703], [0, 0, 0, 8371776]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩)))

private theorem ok_b0_p39_16 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨153787, 16000000⟩, lamU := ⟨307574, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_17 : SlimCountTreeJ := .split 1 t_b0_p39_15 t_b0_p39_16

private theorem ok_b0_p39_17 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨153787, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨153787, 16000000⟩, lamU := ⟨307574, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_15 ok_b0_p39_16

private def t_b0_p39_18 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p39_18 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_12 spec_b0_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨153787, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_19 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16238620], [0, 0, 0, 15209807], [0, 0, 0, 14180993], [0, 0, 0, 13152180], [0, 0, 0, 12123367]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 5, true⟩))))

private theorem ok_b0_p39_19 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_12 spec_b0_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨153787, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_20 : SlimCountTreeJ := .split 3 t_b0_p39_18 t_b0_p39_19

private theorem ok_b0_p39_20 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_12 spec_b0_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨153787, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨153787, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨153787, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_18 ok_b0_p39_19

private def t_b0_p39_21 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 101192422974833400⟩), (false, ⟨false, 97578407868589350⟩), (false, ⟨false, 95771400315467325⟩), (false, ⟨false, 94867896538906312⟩), (false, ⟨false, 94416144650625806⟩), (false, ⟨false, 94190268706485553⟩), (false, ⟨false, 94162034213468021⟩), (true, ⟨false, 101192422974833400⟩), (true, ⟨false, 97578407868589350⟩), (true, ⟨false, 95771400315467325⟩), (true, ⟨false, 94867896538906312⟩), (true, ⟨false, 94416144650625806⟩), (true, ⟨false, 94190268706485553⟩), (true, ⟨false, 94162034213468021⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 21007765], [0, 0, 0, 19985007], [0, 0, 0, 18962248], [0, 0, 0, 17939489], [0, 0, 0, 16916731]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16332673], [0, 0, 0, 15308291], [0, 0, 0, 14283909], [0, 0, 0, 13259527], [0, 0, 0, 12235145]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)))

private theorem ok_b0_p39_21 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_12 spec_b0_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨153787, 16000000⟩, lamU := ⟨307574, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_22 : SlimCountTreeJ := .split 1 t_b0_p39_20 t_b0_p39_21

private theorem ok_b0_p39_22 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_12 spec_b0_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨153787, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨153787, 16000000⟩, lamU := ⟨307574, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_20 ok_b0_p39_21

private def t_b0_p39_23 : SlimCountTreeJ := .split 0 t_b0_p39_17 t_b0_p39_22

private theorem ok_b0_p39_23 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_23 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_11_eq pc_b0_p39_12_eq ok_b0_p39_17 ok_b0_p39_22

private def t_b0_p39_24 : SlimCountTreeJ := .split 3 t_b0_p39_10 t_b0_p39_23

private theorem ok_b0_p39_24 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_10 ok_b0_p39_23

private def t_b0_p39_25 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 14178264], [0, 0, 0, 12762410], [0, 0, 0, 11346557], [0, 0, 0, 9930703], [0, 0, 0, 8514849]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 14095430], [0, 0, 0, 12696096], [0, 0, 0, 11296763], [0, 0, 0, 9897430], [0, 0, 0, 8498096]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)))))

private theorem ok_b0_p39_25 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨153787, 8000000⟩, lamU := ⟨307574, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_26 : SlimCountTreeJ := .split 1 t_b0_p39_24 t_b0_p39_25

private theorem ok_b0_p39_26 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨153787, 8000000⟩, lamU := ⟨307574, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_24 ok_b0_p39_25

private def t_b0_p39_27 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p39_27 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_9 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_27 = true := by
  prawitz_kernel_rfl

private def pc_b0_p39_28 : ProbSlabCache :=
  { n := 14, pL := ⟨158, 400⟩, pU := ⟨159, 400⟩,
    massTbl := [(⟨false, 957631575256438⟩, ⟨false, 1014787210175552⟩), (⟨false, 8845177952368590⟩, ⟨false, 9275658301274064⟩), (⟨false, 37931499642211357⟩, ⟨false, 39364054030613494⟩), (⟨false, 100101384947910528⟩, ⟨false, 102801992344412088⟩), (⟨false, 181615479537235744⟩, ⟨false, 184576304436558034⟩), (⟨false, 239642002044983538⟩, ⟨false, 241016992570051698⟩), (⟨false, 236037302640914775⟩, ⟨false, 237156089160700710⟩), (⟨false, 176122284851308224⟩, ⟨false, 178815972384360168⟩), (⟨false, 100615313556582825⟩, ⟨false, 103227270365037819⟩), (⟨false, 43793993228485500⟩, ⟨false, 45402865803709414⟩), (⟨false, 14296386219216101⟩, ⟨false, 14977293906203629⟩), (⟨false, 3394183354825172⟩, ⟨false, 3593194614992528⟩), (⟨false, 554009266593328⟩, ⟨false, 592653468655430⟩), (⟨false, 55647466065940⟩, ⟨false, 60154421650960⟩), (⟨false, 2595129763406⟩, ⟨false, 2834781577505⟩)],
    cumHiTbl := [⟨false, 1014787210175552⟩, ⟨false, 10290445511449616⟩, ⟨false, 49654499542063110⟩, ⟨false, 152456491886475198⟩, ⟨false, 337032796323033232⟩, ⟨false, 578049788893084930⟩, ⟨false, 814087091534002708⟩, ⟨false, 990209376385314364⟩, ⟨false, 1090824689941900192⟩, ⟨false, 1134618683170387694⟩, ⟨false, 1148915069389604796⟩, ⟨false, 1152309252744430332⟩, ⟨false, 1152863262011023751⟩, ⟨false, 1152918909477089719⟩, ⟨false, 1152921504606853126⟩],
    cdfMidTbl := [⟨⟨false, 985824829836640⟩, ⟨false, 985824829836641⟩⟩, ⟨⟨false, 10043983411234160⟩, ⟨false, 10043983411234189⟩⟩, ⟨⟨false, 48686500506409335⟩, ⟨false, 48686500506409455⟩⟩, ⟨⟨false, 150133108532666283⟩, ⟨false, 150133108532666767⟩⟩, ⟨⟨false, 333230583785024950⟩, ⟨false, 333230583785026435⟩⟩, ⟨⟨false, 573569712791227176⟩, ⟨false, 573569712791230663⟩⟩, ⟨⟨false, 810176867744538318⟩, ⟨false, 810176867744544808⟩⟩, ⟨⟨false, 987649729312594086⟩, ⟨false, 987649729312604008⟩⟩, ⟨⟨false, 1089568021191350439⟩, ⟨false, 1089568021191363364⟩⟩, ⟨⟨false, 1134161669949895325⟩, ⟨false, 1134161669949910252⟩⟩, ⟨⟨false, 1148795403548713659⟩, ⟨false, 1148795403548729587⟩⟩, ⟨⟨false, 1152287888811898395⟩, ⟨false, 1152287888811914687⟩⟩, ⟨⟨false, 1152860931166157952⟩, ⟨false, 1152860931166174426⟩⟩, ⟨⟨false, 1152918792107804796⟩, ⟨false, 1152918792107821298⟩⟩, ⟨⟨false, 1152921504606843845⟩, ⟨false, 1152921504606860348⟩⟩] }

private theorem pc_b0_p39_28_eq :
    pc_b0_p39_28 = buildProbSlabCache spec_b0_p39.n ⟨158, 400⟩ ⟨159, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p39_29 : ProbSlabCache :=
  { n := 14, pL := ⟨159, 400⟩, pU := ⟨160, 400⟩,
    massTbl := [(⟨false, 903477299768181⟩, ⟨false, 957631575256439⟩), (⟨false, 8432454797836342⟩, ⟨false, 8845177952368604⟩), (⟨false, 36540637457290876⟩, ⟨false, 37931499642211448⟩), (⟨false, 97441699886108760⟩, ⟨false, 100101384947910892⟩), (⟨false, 178643116457866060⟩, ⟨false, 181615479537236745⟩), (⟨false, 238190821943820746⟩, ⟨false, 239642002044985540⟩), (⟨false, 237156089160697707⟩, ⟨false, 238190821943822748⟩), (⟨false, 178815972384353304⟩, ⟨false, 181478721481007808⟩), (⟨false, 103227270365034816⟩, ⟨false, 105862587530588889⟩), (⟨false, 45402865803707412⟩, ⟨false, 47050038902484618⟩), (⟨false, 14977293906201627⟩, ⟨false, 15683346300828206⟩), (⟨false, 3593194614992164⟩, ⟨false, 3802023345655444⟩), (⟨false, 592653468655339⟩, ⟨false, 633670557609271⟩), (⟨false, 60154421650932⟩, ⟨false, 64991852062508⟩), (⟨false, 2834781577504⟩, ⟨false, 3094850098214⟩)],
    cumHiTbl := [⟨false, 957631575256439⟩, ⟨false, 9802809527625043⟩, ⟨false, 47734309169836491⟩, ⟨false, 147835694117747383⟩, ⟨false, 329451173654984128⟩, ⟨false, 569093175699969668⟩, ⟨false, 806249264860670378⟩, ⟨false, 985065237245030546⟩, ⟨false, 1088292507610068365⟩, ⟨false, 1133695373413777779⟩, ⟨false, 1148672667319981408⟩, ⟨false, 1152265861934973936⟩, ⟨false, 1152858515403629366⟩, ⟨false, 1152918669825280326⟩, ⟨false, 1152921504606857831⟩],
    cdfMidTbl := [⟨⟨false, 930188553966722⟩, ⟨false, 930188553966723⟩⟩, ⟨⟨false, 9566824899113042⟩, ⟨false, 9566824899113057⟩⟩, ⟨⟨false, 46797730224811308⟩, ⟨false, 46797730224811414⟩⟩, ⟨⟨false, 145564123562838268⟩, ⟨false, 145564123562838738⟩⟩, ⟨⟨false, 325694723470913084⟩, ⟨false, 325694723470914555⟩⟩, ⟨⟨false, 564620550376010416⟩, ⟨false, 564620550376013889⟩⟩, ⟨⟨false, 802304559053950240⟩, ⟨false, 802304559053956716⟩⟩, ⟨⟨false, 982455907478689360⟩, ⟨false, 982455907478699268⟩⟩, ⟨⟨false, 1086997997144083741⟩, ⟨false, 1086997997144096652⟩⟩, ⟨⟨false, 1133219655637862509⟩, ⟨false, 1133219655637877422⟩⟩, ⟨⟨false, 1148546796032368449⟩, ⟨false, 1148546796032384363⟩⟩, ⟨⟨false, 1152243154214827209⟩, ⟨false, 1152243154214843487⟩⟩, ⟨⟨false, 1152856011938426148⟩, ⟨false, 1152856011938442517⟩⟩, ⟨⟨false, 1152918542440210262⟩, ⟨false, 1152918542440226659⟩⟩, ⟨⟨false, 1152921504606837695⟩, ⟨false, 1152921504606854093⟩⟩] }

private theorem pc_b0_p39_29_eq :
    pc_b0_p39_29 = buildProbSlabCache spec_b0_p39.n ⟨159, 400⟩ ⟨160, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p39_30 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14033718], [0, 0, 0, 13527320], [0, 0, 0, 13020923], [0, 0, 0, 12514525], [0, 0, 0, 12008127]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14054414], [0, 0, 0, 13549553], [0, 0, 0, 13044691], [0, 0, 0, 12539830], [0, 0, 0, 12034968]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))))

private theorem ok_b0_p39_30 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_28 spec_b0_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨153787, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_31 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20388494], [0, 0, 0, 19371834], [0, 0, 0, 18355175], [0, 0, 0, 17338515], [0, 0, 0, 16321855]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 6, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20396355], [0, 0, 0, 19385837], [0, 0, 0, 18375319], [0, 0, 0, 17364801], [0, 0, 0, 16354283]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16255685], [0, 0, 0, 15243573], [0, 0, 0, 14231461], [0, 0, 0, 13219349], [0, 0, 0, 12207237]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p39_31 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_28 spec_b0_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨153787, 16000000⟩, lamU := ⟨307574, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_32 : SlimCountTreeJ := .split 1 t_b0_p39_30 t_b0_p39_31

private theorem ok_b0_p39_32 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_28 spec_b0_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨153787, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨153787, 16000000⟩, lamU := ⟨307574, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_30 ok_b0_p39_31

private def t_b0_p39_33 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14072056], [0, 0, 0, 13569888], [0, 0, 0, 13067721], [0, 0, 0, 12565554], [0, 0, 0, 12063386]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14115101], [0, 0, 0, 13616046], [0, 0, 0, 13116990], [0, 0, 0, 12617934], [0, 0, 0, 12118879]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20367986], [0, 0, 0, 19368310], [0, 0, 0, 18368634], [0, 0, 0, 17368958], [0, 0, 0, 16369283]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16235420], [0, 0, 0, 15235745], [0, 0, 0, 14236069], [0, 0, 0, 13236393], [0, 0, 0, 12236717]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p39_33 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_29 spec_b0_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_34 : SlimCountTreeJ := .split 0 t_b0_p39_32 t_b0_p39_33

private theorem ok_b0_p39_34 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_9 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_34 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_28_eq pc_b0_p39_29_eq ok_b0_p39_32 ok_b0_p39_33

private def t_b0_p39_35 : SlimCountTreeJ := .split 3 t_b0_p39_27 t_b0_p39_34

private theorem ok_b0_p39_35 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_9 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_27 ok_b0_p39_34

private def t_b0_p39_36 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20508464], [0, 0, 0, 18484240], [0, 0, 0, 16460016], [0, 0, 0, 14435793], [0, 0, 0, 12411569]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20429390], [0, 0, 0, 18430038], [0, 0, 0, 16430687], [0, 0, 0, 14431335], [0, 0, 0, 12431983]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))))

private theorem ok_b0_p39_36 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_9 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨153787, 8000000⟩, lamU := ⟨307574, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_36 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_37 : SlimCountTreeJ := .split 1 t_b0_p39_35 t_b0_p39_36

private theorem ok_b0_p39_37 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_9 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨153787, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨153787, 8000000⟩, lamU := ⟨307574, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_35 ok_b0_p39_36

private def t_b0_p39_38 : SlimCountTreeJ := .split 0 t_b0_p39_26 t_b0_p39_37

private theorem ok_b0_p39_38 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_38 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_8_eq pc_b0_p39_9_eq ok_b0_p39_26 ok_b0_p39_37

private def t_b0_p39_39 : SlimCountTreeJ := .split 3 t_b0_p39_7 t_b0_p39_38

private theorem ok_b0_p39_39 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_7 ok_b0_p39_38

private def t_b0_p39_40 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 64838798652998674⟩), (false, ⟨false, 60207455892070197⟩), (false, ⟨false, 59049620201838078⟩), (false, ⟨false, 58760161279280048⟩), (false, ⟨false, 58615431818001033⟩), (false, ⟨false, 58543067087361525⟩), (false, ⟨false, 58506884722041771⟩), (true, ⟨false, 77291514451551678⟩), (true, ⟨false, 74975843071087439⟩), (true, ⟨false, 74396925225971379⟩), (true, ⟨false, 74107466303413349⟩), (true, ⟨false, 73962736842134334⟩), (true, ⟨false, 73890372111494827⟩), (true, ⟨false, 73854189746175073⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 18475266], [0, 0, 0, 17487243], [0, 0, 0, 16499220], [0, 0, 0, 15511197], [0, 0, 0, 14523174]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))))

private theorem ok_b0_p39_40 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_8 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨153787, 4000000⟩, lamU := ⟨307574, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_40 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_41 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18223663], [0, 0, 0, 17247475], [0, 0, 0, 16271287], [0, 0, 0, 15295099], [0, 0, 0, 14318910]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18147740], [0, 0, 0, 17183546], [0, 0, 0, 16219353], [0, 0, 0, 15255159], [0, 0, 0, 14290966]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))))

private theorem ok_b0_p39_41 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_9 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨153787, 4000000⟩, lamU := ⟨307574, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_41 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_42 : SlimCountTreeJ := .split 0 t_b0_p39_40 t_b0_p39_41

private theorem ok_b0_p39_42 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 4000000⟩, lamU := ⟨307574, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_42 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨153787, 4000000⟩, lamU := ⟨307574, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨153787, 4000000⟩, lamU := ⟨307574, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_8_eq pc_b0_p39_9_eq ok_b0_p39_40 ok_b0_p39_41

private def t_b0_p39_43 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 29449448], [0, 0, 0, 25338870], [0, 0, 0, 21228293], [0, 0, 0, 17117715], [0, 0, 0, 13007138]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84089208883651963⟩), (false, ⟨false, 78082836820533965⟩), (false, ⟨false, 76581243804754465⟩), (false, ⟨false, 76393544677782027⟩), (true, ⟨false, 92443961017064475⟩), (true, ⟨false, 89440774985505476⟩), (true, ⟨false, 87939181969725976⟩), (true, ⟨false, 87188385461836226⟩), (true, ⟨false, 87164923070964671⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 20306608], [0, 0, 0, 17499028], [0, 0, 0, 14691449], [0, 0, 0, 11883869], [0, 0, 0, 9076289]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 6, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20183803], [0, 0, 0, 17376223], [0, 0, 0, 14568643], [0, 0, 0, 11761064], [0, 0, 0, 8953484]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84288572261711673⟩), (false, ⟨false, 78267959957303696⟩), (false, ⟨false, 77515383419252699⟩), (true, ⟨false, 92415480534484516⟩), (true, ⟨false, 89405174382280527⟩), (true, ⟨false, 88652597844229530⟩), (true, ⟨false, 88276309575204031⟩), (true, ⟨false, 88088165440691282⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 19958167], [0, 0, 0, 17218410], [0, 0, 0, 14478653], [0, 0, 0, 11738897], [0, 0, 0, 8999140]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 19855739], [0, 0, 0, 17115983], [0, 0, 0, 14376226], [0, 0, 0, 11636469], [0, 0, 0, 8896713]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p39_43 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 4000000⟩, lamU := ⟨307574, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_44 : SlimCountTreeJ := .split 3 t_b0_p39_42 t_b0_p39_43

private theorem ok_b0_p39_44 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 4000000⟩, lamU := ⟨307574, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 4000000⟩, lamU := ⟨307574, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 4000000⟩, lamU := ⟨307574, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_42 ok_b0_p39_43

private def t_b0_p39_45 : SlimCountTreeJ := .split 1 t_b0_p39_39 t_b0_p39_44

private theorem ok_b0_p39_45 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 4000000⟩, lamU := ⟨307574, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_39 ok_b0_p39_44

private def t_b0_p39_46 : SlimCountTreeJ := .split 3 t_b0_p39_6 t_b0_p39_45

private theorem ok_b0_p39_46 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_6 ok_b0_p39_45

private def t_b0_p39_47 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p39_47 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_47 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_48 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 .leafJointInward (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) .leafJointInward)

private theorem ok_b0_p39_48 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_48 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_49 : SlimCountTreeJ := .split 2 t_b0_p39_47 t_b0_p39_48

private theorem ok_b0_p39_49 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_49 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_47 ok_b0_p39_48

private def t_b0_p39_50 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 32207276], [0, 0, 0, 30803486], [0, 0, 0, 29399696], [0, 0, 0, 27995906], [0, 0, 0, 26592116]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 23076413], [0, 0, 0, 22076725], [0, 0, 0, 21077038], [0, 0, 0, 20077351], [0, 0, 0, 19077663]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 22958978], [0, 0, 0, 21970955], [0, 0, 0, 20982932], [0, 0, 0, 19994909], [0, 0, 0, 19006887]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18826639], [0, 0, 0, 17835469], [0, 0, 0, 16844300], [0, 0, 0, 15853131], [0, 0, 0, 14861961]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 5, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 22685562], [0, 0, 0, 21718336], [0, 0, 0, 20751111], [0, 0, 0, 19783885], [0, 0, 0, 18816660]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 26406915], [0, 0, 0, 25037037], [0, 0, 0, 23667159], [0, 0, 0, 22297280], [0, 0, 0, 20927402]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p39_50 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨307574, 4000000⟩, lamU := ⟨461361, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_50 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_51 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20683530], [0, 0, 0, 17875950], [0, 0, 0, 15068371], [0, 0, 0, 12260791], [0, 0, 0, 9453211]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14803813], [0, 0, 0, 12821475], [0, 0, 0, 10839136], [0, 0, 0, 8856797], [0, 0, 0, 6874459]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20348332], [0, 0, 0, 17608575], [0, 0, 0, 14868818], [0, 0, 0, 12129062], [0, 0, 0, 9389305]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14563074], [0, 0, 0, 12628623], [0, 0, 0, 10694172], [0, 0, 0, 8759721], [0, 0, 0, 6825270]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_b0_p39_51 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨307574, 4000000⟩, lamU := ⟨461361, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_52 : SlimCountTreeJ := .split 3 t_b0_p39_50 t_b0_p39_51

private theorem ok_b0_p39_52 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨307574, 4000000⟩, lamU := ⟨461361, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨307574, 4000000⟩, lamU := ⟨461361, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨307574, 4000000⟩, lamU := ⟨461361, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_50 ok_b0_p39_51

private def t_b0_p39_53 : SlimCountTreeJ :=
  (.split 3 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 46220636159882671⟩), (false, ⟨false, 44571996253166023⟩), (false, ⟨false, 43747676299807699⟩), (false, ⟨false, 43696156302722803⟩), (false, ⟨false, 43670396304180355⟩), (false, ⟨false, 43657516304909131⟩), (false, ⟨false, 43651076305273519⟩), (true, ⟨false, 13189119253733183⟩), (true, ⟨false, 9891839440299887⟩), (true, ⟨false, 9067519486941563⟩), (true, ⟨false, 8655359510262401⟩), (true, ⟨false, 8449279521922820⟩), (true, ⟨false, 8436399522651596⟩)], [(false, ⟨false, 42987353842828267⟩), (false, ⟨false, 42821423227216954⟩), (false, ⟨false, 42779940573314125⟩), (false, ⟨false, 42759199246362711⟩), (false, ⟨false, 42754013914624857⟩), (false, ⟨false, 42751421248755930⟩)], (.coupledZero 10)⟩, [], [4], 1, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 4, true⟩)) .leafJointInward) .leafJointInward)))

private theorem ok_b0_p39_53 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨461361, 4000000⟩, lamU := ⟨615148, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_53 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_54 : SlimCountTreeJ := .split 1 t_b0_p39_52 t_b0_p39_53

private theorem ok_b0_p39_54 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_54 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨307574, 4000000⟩, lamU := ⟨461361, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨461361, 4000000⟩, lamU := ⟨615148, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_52 ok_b0_p39_53

private def t_b0_p39_55 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18289158], [0, 0, 0, 17324965], [0, 0, 0, 16360771], [0, 0, 0, 15396578], [0, 0, 0, 14432384]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20064305], [0, 0, 0, 17324549], [0, 0, 0, 14584792], [0, 0, 0, 11845035], [0, 0, 0, 9105279]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward))) .leafJointInward)

private theorem ok_b0_p39_55 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_55 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_56 : SlimCountTreeJ := .split 2 t_b0_p39_54 t_b0_p39_55

private theorem ok_b0_p39_56 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_54 ok_b0_p39_55

private def t_b0_p39_57 : SlimCountTreeJ := .split 3 t_b0_p39_49 t_b0_p39_56

private theorem ok_b0_p39_57 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_57 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_49 ok_b0_p39_56

private def t_b0_p39_58 : SlimCountTreeJ := .split 1 t_b0_p39_46 t_b0_p39_57

private theorem ok_b0_p39_58 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨153787, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_58 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_46 ok_b0_p39_57

private def t_b0_p39_59 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8525160], [0, 0, 0, 9805886], [0, 0, 0, 13070997], [0, 0, 0, 16336108], [0, 0, 0, 19601220]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8479018], [0, 0, 0, 9681836], [0, 0, 0, 12935439], [0, 0, 0, 16189042], [0, 0, 0, 19442645]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p39_59 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_59 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_60 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p39_60 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_60 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_61 : SlimCountTreeJ := .split 3 t_b0_p39_59 t_b0_p39_60

private theorem ok_b0_p39_61 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_59 ok_b0_p39_60

private def t_b0_p39_62 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 92322114385781309⟩), (false, ⟨false, 89288466696401518⟩), (false, ⟨false, 88909260735229044⟩), (false, ⟨false, 88719657754642807⟩), (false, ⟨false, 88672257009496247⟩), (false, ⟨false, 88648556636922967⟩), (true, ⟨false, 84942135302634127⟩), (true, ⟨false, 78874839923874546⟩), (true, ⟨false, 78495633962702072⟩), (true, ⟨false, 78306030982115835⟩), (true, ⟨false, 78258630236969275⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 3551444], [0, 0, 0, 3979703], [0, 0, 0, 5224093], [0, 0, 0, 6468483], [0, 0, 0, 7712873]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8808129], [0, 0, 0, 10272134], [0, 0, 0, 13537245], [0, 0, 0, 16802357], [0, 0, 0, 20067468]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3391078], [0, 0, 0, 3795466], [0, 0, 0, 5035470], [0, 0, 0, 6275474], [0, 0, 0, 7515479]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8754869], [0, 0, 0, 10141121], [0, 0, 0, 13394724], [0, 0, 0, 16648327], [0, 0, 0, 19901930]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))

private theorem ok_b0_p39_62 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 4000000⟩, lamU := ⟨307574, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_63 : SlimCountTreeJ := .split 1 t_b0_p39_61 t_b0_p39_62

private theorem ok_b0_p39_63 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_63 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 4000000⟩, lamU := ⟨307574, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_61 ok_b0_p39_62

private def t_b0_p39_64 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))))

private theorem ok_b0_p39_64 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_64 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_65 : SlimCountTreeJ := .split 3 t_b0_p39_63 t_b0_p39_64

private theorem ok_b0_p39_65 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_65 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_63 ok_b0_p39_64

private def t_b0_p39_66 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4991029], [0, 0, 0, 5484893], [0, 0, 0, 7158661], [0, 0, 0, 8832429], [0, 0, 0, 10506198]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4955317], [0, 0, 0, 5419455], [0, 0, 0, 7087324], [0, 0, 0, 8755193], [0, 0, 0, 10423062]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩))) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))

private theorem ok_b0_p39_66 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨307574, 4000000⟩, lamU := ⟨461361, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_66 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_67 : SlimCountTreeJ :=
  (.split 3 (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3869660], [0, 0, 0, 4113856], [0, 0, 0, 5353860], [0, 0, 0, 6593864], [0, 0, 0, 7833869]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) .leafJointInward)))

private theorem ok_b0_p39_67 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨461361, 4000000⟩, lamU := ⟨615148, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_67 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_68 : SlimCountTreeJ := .split 1 t_b0_p39_66 t_b0_p39_67

private theorem ok_b0_p39_68 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_68 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨307574, 4000000⟩, lamU := ⟨461361, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨461361, 4000000⟩, lamU := ⟨615148, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_66 ok_b0_p39_67

private def t_b0_p39_69 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)

private theorem ok_b0_p39_69 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_69 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_70 : SlimCountTreeJ := .split 2 t_b0_p39_68 t_b0_p39_69

private theorem ok_b0_p39_70 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_70 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_68 ok_b0_p39_69

private def t_b0_p39_71 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_b0_p39_71 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_71 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_72 : SlimCountTreeJ := .split 3 t_b0_p39_70 t_b0_p39_71

private theorem ok_b0_p39_72 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_70 ok_b0_p39_71

private def t_b0_p39_73 : SlimCountTreeJ := .split 1 t_b0_p39_65 t_b0_p39_72

private theorem ok_b0_p39_73 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨153787, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_73 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_65 ok_b0_p39_72

private def t_b0_p39_74 : SlimCountTreeJ := .split 3 t_b0_p39_58 t_b0_p39_73

private theorem ok_b0_p39_74 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨153787, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨153787, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨153787, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_58 ok_b0_p39_73

private def t_b0_p39_75 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p39_75 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 1000000⟩, lamU := ⟨307574, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_75 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_76 : SlimCountTreeJ := .split 1 t_b0_p39_74 t_b0_p39_75

private theorem ok_b0_p39_76 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      spec_b0_p39.rootBoxShift t_b0_p39_76 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨153787, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 1000000⟩, lamU := ⟨307574, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_74 ok_b0_p39_75

private def t_b0_p39_77 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p39_77 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_77 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_78 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p39_78 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_78 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_79 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 25872685], [0, 0, 0, 23572331], [0, 0, 0, 21271977], [0, 0, 0, 18971624], [0, 0, 0, 16671270]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12081917], [0, 0, 0, 10408345], [0, 0, 0, 8734773], [0, 0, 0, 7061201], [0, 0, 0, 5387629]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16620167], [0, 0, 0, 14319813], [0, 0, 0, 12019459], [0, 0, 0, 9719106], [0, 0, 0, 7418752]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p39_79 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 4000000⟩, lamU := ⟨307574, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_79 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_80 : SlimCountTreeJ := .split 1 t_b0_p39_78 t_b0_p39_79

private theorem ok_b0_p39_80 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_80 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨153787, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 4000000⟩, lamU := ⟨307574, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_78 ok_b0_p39_79

private def t_b0_p39_81 : SlimCountTreeJ := .split 3 t_b0_p39_77 t_b0_p39_80

private theorem ok_b0_p39_81 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_81 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_77 ok_b0_p39_80

private def t_b0_p39_82 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_b0_p39_82 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨307574, 4000000⟩, lamU := ⟨461361, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_82 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_83 : SlimCountTreeJ :=
  (.split 3 (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 64216851570994460⟩), (false, ⟨false, 59019295793520298⟩), (false, ⟨false, 58369601321336027⟩), (false, ⟨false, 58207177703289959⟩), (false, ⟨false, 58125965894266925⟩), (false, ⟨false, 58115814418139045⟩), (true, ⟨false, 31185334664844972⟩), (true, ⟨false, 25987778887370810⟩), (true, ⟨false, 23389000998633729⟩), (true, ⟨false, 22089612054265188⟩), (true, ⟨false, 21439917582080918⟩), (true, ⟨false, 21115070345988783⟩), (true, ⟨false, 20952646727942715⟩), (true, ⟨false, 20932343775686956⟩)], [(false, ⟨false, 58066821649560940⟩), (false, ⟨false, 58060697553488676⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 26508168], [0, 0, 0, 24838053], [0, 0, 0, 23167939], [0, 0, 0, 21497825], [0, 0, 0, 19827710]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_b0_p39_83 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨461361, 4000000⟩, lamU := ⟨615148, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_83 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_84 : SlimCountTreeJ := .split 1 t_b0_p39_82 t_b0_p39_83

private theorem ok_b0_p39_84 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_84 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨307574, 4000000⟩, lamU := ⟨461361, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨461361, 4000000⟩, lamU := ⟨615148, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_82 ok_b0_p39_83

private def t_b0_p39_85 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 .leafJointInward (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward))) .leafJointInward)

private theorem ok_b0_p39_85 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_85 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_86 : SlimCountTreeJ := .split 2 t_b0_p39_84 t_b0_p39_85

private theorem ok_b0_p39_86 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_86 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_84 ok_b0_p39_85

private def t_b0_p39_87 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 26263566], [0, 0, 0, 23958450], [0, 0, 0, 21653334], [0, 0, 0, 19348217], [0, 0, 0, 17043101]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 3 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))))

private theorem ok_b0_p39_87 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_87 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_88 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 64296306355619515⟩), (false, ⟨false, 62000009700061675⟩), (false, ⟨false, 60851861372282755⟩), (false, ⟨false, 60708342831310390⟩), (false, ⟨false, 60636583560824207⟩), (true, ⟨false, 84941740823505947⟩), (true, ⟨false, 82645444167948107⟩), (true, ⟨false, 81497295840169187⟩), (true, ⟨false, 80923221676279727⟩), (true, ⟨false, 80636184594334997⟩), (true, ⟨false, 80564425323848814⟩), (true, ⟨false, 80528545688605723⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 19015720], [0, 0, 0, 17345606], [0, 0, 0, 15675492], [0, 0, 0, 14005378], [0, 0, 0, 12335263]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16895682], [0, 0, 0, 14605155], [0, 0, 0, 12314628], [0, 0, 0, 10024101], [0, 0, 0, 7733574]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) .leafJointInward)

private theorem ok_b0_p39_88 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_88 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_89 : SlimCountTreeJ := .split 2 t_b0_p39_87 t_b0_p39_88

private theorem ok_b0_p39_89 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_89 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_87 ok_b0_p39_88

private def t_b0_p39_90 : SlimCountTreeJ := .split 3 t_b0_p39_86 t_b0_p39_89

private theorem ok_b0_p39_90 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_90 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_86 ok_b0_p39_89

private def t_b0_p39_91 : SlimCountTreeJ := .split 1 t_b0_p39_81 t_b0_p39_90

private theorem ok_b0_p39_91 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨153787, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_91 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨153787, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 2000000⟩, lamU := ⟨307574, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_81 ok_b0_p39_90

private def t_b0_p39_92 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p39_92 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨153787, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_92 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_93 : SlimCountTreeJ := .split 3 t_b0_p39_91 t_b0_p39_92

private theorem ok_b0_p39_93 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨153787, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_93 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨153787, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨153787, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_91 ok_b0_p39_92

private def t_b0_p39_94 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p39_94 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 1000000⟩, lamU := ⟨307574, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ } t_b0_p39_94 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_95 : SlimCountTreeJ := .split 1 t_b0_p39_93 t_b0_p39_94

private theorem ok_b0_p39_95 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      spec_b0_p39.rootBoxShift t_b0_p39_95 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨153787, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨153787, 1000000⟩, lamU := ⟨307574, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20709, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_93 ok_b0_p39_94

private def t_b0_p39_96 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_96 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 7
      spec_b0_p39.rootBoxShift t_b0_p39_96 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_97 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_97 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 8
      spec_b0_p39.rootBoxShift t_b0_p39_97 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_98 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_98 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 9
      spec_b0_p39.rootBoxShift t_b0_p39_98 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_99 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_99 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 10
      spec_b0_p39.rootBoxShift t_b0_p39_99 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_100 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_100 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 11
      spec_b0_p39.rootBoxShift t_b0_p39_100 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_101 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_101 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 12
      spec_b0_p39.rootBoxShift t_b0_p39_101 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_102 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_102 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 13
      spec_b0_p39.rootBoxShift t_b0_p39_102 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_103 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_103 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 14
      spec_b0_p39.rootBoxShift t_b0_p39_103 = true := by
  prawitz_kernel_rfl

private def roots_b0_p39 : List SlimCountTreeJ :=
  [t_b0_p39_1, t_b0_p39_2, t_b0_p39_3, t_b0_p39_4, t_b0_p39_5, t_b0_p39_76, t_b0_p39_95, t_b0_p39_96, t_b0_p39_97, t_b0_p39_98, t_b0_p39_99, t_b0_p39_100, t_b0_p39_101, t_b0_p39_102, t_b0_p39_103]

private theorem roots_b0_p39_ok :
    checkJointCountForestFast spec_b0_p39 roots_b0_p39 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p39_eq rc0_b0_p39_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p39_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p39_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p39_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p39_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p39_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p39_76
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p39_95
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p39_96
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p39_97
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p39_98
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p39_99
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p39_100
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p39_101
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p39_102
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_b0_p39_103
    (by decide))))))))))))))))

theorem b0_p39_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p39 P H) :
    Real.sqrt (spec_b0_p39.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p39.n H - gaussianCDF (H / Real.sqrt (spec_b0_p39.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p39_ok

end BerryEsseen.Data.Finite12To14.N14

end
