module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p44 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨44, 100⟩, pU := ⟨45, 100⟩,
    lamMax := ⟨4843, 20000⟩, d0 := ⟨41159, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨2, 1⟩,
    outer0 := ⟨210999, 500000⟩, outer1 := ⟨92823, 200000⟩,
    hMinus := ⟨59353, 40000⟩, hPlus := ⟨1470891, 1000000⟩,
    dCap := ⟨784949, 1000000⟩,
    bCharge := ⟨2091, 200000⟩, gCharge := ⟨588037, 62500⟩, hCharge := ⟨3198409, 1000000⟩,
    gapA := ⟨706981, 1000000⟩, gapB := ⟨14406, 15625⟩,
    quads := [
    { a := ⟨false, 294237, 500000⟩, fPlus := ⟨false, 135939, 500000⟩, fMinus := ⟨false, 208003, 500000⟩, qBudget := ⟨114209, 250000⟩ },
    { a := ⟨false, 326483, 500000⟩, fPlus := ⟨false, 135939, 500000⟩, fMinus := ⟨false, 208003, 500000⟩, qBudget := ⟨560259, 1000000⟩ },
    { a := ⟨false, 588657, 1000000⟩, fPlus := ⟨false, 135919, 500000⟩, fMinus := ⟨false, 416131, 1000000⟩, qBudget := ⟨11427, 25000⟩ },
    { a := ⟨false, 163297, 250000⟩, fPlus := ⟨false, 135919, 500000⟩, fMinus := ⟨false, 416131, 1000000⟩, qBudget := ⟨560523, 1000000⟩ },
    { a := ⟨false, 233413, 500000⟩, fPlus := ⟨false, 270337, 1000000⟩, fMinus := ⟨false, 16833, 40000⟩, qBudget := ⟨466277, 1000000⟩ },
    { a := ⟨false, 522013, 1000000⟩, fPlus := ⟨false, 270337, 1000000⟩, fMinus := ⟨false, 16833, 40000⟩, qBudget := ⟨570489, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 58897, 1000000⟩, ⟨false, 76441, 500000⟩)),
    useAlloc := false }

private def sqN_b0_p44 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_b0_p44_eq :
    sqN_b0_p44 = sqrtCheckedF (DInterval.ofNat spec_b0_p44.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p44 : ProbSlabCache :=
  { n := 14, pL := ⟨44, 100⟩, pU := ⟨45, 100⟩,
    massTbl := [(⟨false, 267225188909295⟩, ⟨false, 343899954154268⟩), (⟨false, 3060943072961004⟩, ⟨false, 3782899495696958⟩), (⟨false, 16278651797110885⟩, ⟨false, 19319808138738016⟩), (⟨false, 53275587699635392⟩, ⟨false, 60719397007462284⟩), (⟨false, 119870072324180178⟩, ⟨false, 131197268533981650⟩), (⟨false, 196151027439567200⟩, ⟨false, 206167136267684592⟩), (⟨false, 240730806403103016⟩, ⟨false, 242982696315487128⟩), (⟨false, 218188543630230888⟩, ⟨false, 225098935857451656⟩), (⟨false, 150004623745781805⟩, ⟨false, 161150374534311162⟩), (⟨false, 78573850533504326⟩, ⟨false, 87900204291443544⟩), (⟨false, 30868298423876914⟩, ⟨false, 35959174482863632⟩), (⟨false, 8819513835393352⟩, ⟨false, 10698597366802436⟩), (⟨false, 1732404503380824⟩, ⟨false, 2188349461391366⟩), (⟨false, 209411533375702⟩, ⟨false, 275456575559760⟩), (⟨false, 11752688097616⟩, ⟨false, 16098111558687⟩)],
    cumHiTbl := [⟨false, 343899954154268⟩, ⟨false, 4126799449851226⟩, ⟨false, 23446607588589242⟩, ⟨false, 84166004596051526⟩, ⟨false, 215363273130033176⟩, ⟨false, 421530409397717768⟩, ⟨false, 664513105713204896⟩, ⟨false, 882701649343439216⟩, ⟨false, 1032706273089224024⟩, ⟨false, 1111280123622730352⟩, ⟨false, 1142148422046608267⟩, ⟨false, 1150967935882001983⟩, ⟨false, 1152700340385382898⟩, ⟨false, 1152909751918758614⟩, ⟨false, 1152921504606856231⟩],
    cdfMidTbl := [⟨⟨false, 303320318648625⟩, ⟨false, 303320318648626⟩⟩, ⟨⟨false, 3708159210866521⟩, ⟨false, 3708159210866536⟩⟩, ⟨⟨false, 21453197941930074⟩, ⟨false, 21453197941930180⟩⟩, ⟨⟨false, 78365214052367926⟩, ⟨false, 78365214052368396⟩⟩, ⟨⟨false, 203853645971554262⟩, ⟨false, 203853645971555733⟩⟩, ⟨⟨false, 405087347607727468⟩, ⟨false, 405087347607730941⟩⟩, ⟨⟨false, 647111664440420863⟩, ⟨false, 647111664440427339⟩⟩, ⟨⟨false, 868889416801909615⟩, ⟨false, 868889416801919523⟩⟩, ⟨⟨false, 1024483493064530611⟩, ⟨false, 1024483493064543522⟩⟩, ⟨⟨false, 1107653900195902171⟩, ⟨false, 1107653900195917084⟩⟩, ⟨⟨false, 1140996991343163066⟩, ⟨false, 1140996991343178980⟩⟩, ⟨⟨false, 1150718646092077902⟩, ⟨false, 1150718646092094180⟩⟩, ⟨⟨false, 1152667356165621590⟩, ⟨false, 1152667356165637959⟩⟩, ⟨⟨false, 1152907737588414920⟩, ⟨false, 1152907737588431317⟩⟩, ⟨⟨false, 1152921504606837447⟩, ⟨false, 1152921504606853845⟩⟩] }

private theorem rc0_b0_p44_eq :
    rc0_b0_p44 = buildProbSlabCache spec_b0_p44.n
      spec_b0_p44.rootBoxShift.pL spec_b0_p44.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p44_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_1 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 0
      spec_b0_p44.rootBoxShift t_b0_p44_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_2 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 1
      spec_b0_p44.rootBoxShift t_b0_p44_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_3 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 2
      spec_b0_p44.rootBoxShift t_b0_p44_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_4 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 3
      spec_b0_p44.rootBoxShift t_b0_p44_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_5 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 4
      spec_b0_p44.rootBoxShift t_b0_p44_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_6 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩))))

private theorem ok_b0_p44_6 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      spec_b0_p44.rootBoxShift t_b0_p44_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_7 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p44_7 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨4843, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_8 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34688627246172641⟩), (false, ⟨false, 34012702732927045⟩), (false, ⟨false, 33928212168771345⟩), (false, ⟨false, 33907089527732420⟩), (true, ⟨false, 10814792211929535⟩), (true, ⟨false, 8111094158947151⟩), (true, ⟨false, 7942113030635752⟩), (true, ⟨false, 7857622466480052⟩), (true, ⟨false, 7815377184402202⟩), (true, ⟨false, 7804815863882739⟩)], [(false, ⟨false, 33593550324810878⟩), (false, ⟨false, 33554357924445685⟩), (false, ⟨false, 33534761724263088⟩), (false, ⟨false, 33524963624171790⟩), (false, ⟨false, 33522514099148965⟩)], (.ownSingle 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 31199548117876290⟩), (false, ⟨false, 28652271768701697⟩), (false, ⟨false, 27378633594114401⟩), (false, ⟨false, 26741814506820753⟩), (false, ⟨false, 26423404963173929⟩), (false, ⟨false, 26383603770218076⟩), (false, ⟨false, 26378628621098594⟩), (true, ⟨false, 19398424038575071⟩), (true, ⟨false, 18761604951281422⟩), (true, ⟨false, 18443195407634598⟩), (true, ⟨false, 18433245109395634⟩)], [], (.ownSingle 10)⟩, [], [], 0, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 31403119094507227⟩), (false, ⟨false, 27865415826696465⟩), (false, ⟨false, 26096564192791084⟩), (false, ⟨false, 25212138375838394⟩), (false, ⟨false, 25101585148719307⟩), (false, ⟨false, 25073946841939535⟩), (true, ⟨false, 7075406535621523⟩), (true, ⟨false, 3537703267810761⟩), (true, ⟨false, 1768851633905380⟩), (true, ⟨false, 884425816952690⟩), (true, ⟨false, 663319362714517⟩), (true, ⟨false, 552766135595431⟩), (true, ⟨false, 538946982205545⟩), (true, ⟨false, 532037405510602⟩)], [(false, ⟨false, 24700829700412619⟩), (false, ⟨false, 24514271129649161⟩), (false, ⟨false, 24467631486958296⟩), (false, ⟨false, 24444311665612864⟩), (false, ⟨false, 24432651754940148⟩), (false, ⟨false, 24426821799603790⟩), (false, ⟨false, 24423906821935611⟩), (false, ⟨false, 24422449333101521⟩), (false, ⟨false, 24421720588684476⟩), (false, ⟨false, 24421356216475954⟩), (false, ⟨false, 24421174030371693⟩), (true, ⟨false, 266018702755301⟩), (true, ⟨false, 133009351377650⟩), (true, ⟨false, 99757013533237⟩), (true, ⟨false, 83130844611031⟩), (true, ⟨false, 82091709053393⟩), (true, ⟨false, 81831925163983⟩), (true, ⟨false, 81702033219278⟩), (false, ⟨false, 24415332688403818⟩), (false, ⟨false, 24412412017419881⟩), (false, ⟨false, 24410951681927912⟩), (false, ⟨false, 24410221514181928⟩), (false, ⟨false, 24409856430308936⟩), (false, ⟨false, 24409673888372440⟩), (false, ⟨false, 24409582617404192⟩), (false, ⟨false, 24409536981920068⟩), (false, ⟨false, 24409514164178006⟩), (true, ⟨false, 79148844681175⟩), (true, ⟨false, 78510547546649⟩), (true, ⟨false, 78191398979386⟩), (true, ⟨false, 78111611837570⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 22854484756696683⟩), (false, ⟨false, 19536479897976908⟩), (false, ⟨false, 18706978683296964⟩), (false, ⟨false, 18655134857379467⟩), (false, ⟨false, 18629212944420719⟩), (true, ⟨false, 15624040873432067⟩), (true, ⟨false, 12306036014712292⟩), (true, ⟨false, 11476534800032348⟩), (true, ⟨false, 11061784192692376⟩), (true, ⟨false, 11048823236213001⟩), (true, ⟨false, 11045582997093157⟩)], [(false, ⟨false, 18553877384884356⟩), (false, ⟨false, 18516209605116175⟩), (false, ⟨false, 18497375715232084⟩), (false, ⟨false, 18487958770290039⟩), (false, ⟨false, 18485604534054527⟩), (false, ⟨false, 18484427415936771⟩), (false, ⟨false, 18483838856877893⟩)], .emptyVarId⟩, [], [], 0, false⟩))))))

private theorem ok_b0_p44_8 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_9 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 14305850418886136⟩), (false, ⟨false, 12756697194071743⟩), (false, ⟨false, 12563053040969943⟩), (false, ⟨false, 12514642002694493⟩), (false, ⟨false, 12490436483556768⟩), (false, ⟨false, 12484385103772336⟩), (false, ⟨false, 12481359413880120⟩), (true, ⟨false, 24172675211242614⟩), (true, ⟨false, 22623521986428221⟩), (true, ⟨false, 22236233680224622⟩), (true, ⟨false, 22139411603673722⟩), (true, ⟨false, 22091000565398272⟩), (true, ⟨false, 22078897805829409⟩)], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 8635824121613388⟩), (false, ⟨false, 7196520101344490⟩), (false, ⟨false, 6476868091210041⟩), (false, ⟨false, 6117042086142816⟩), (false, ⟨false, 5937129083609204⟩), (false, ⟨false, 5847172582342398⟩), (false, ⟨false, 5824683457025696⟩), (false, ⟨false, 5813438894367345⟩), (false, ⟨false, 5810627753702757⟩), (true, ⟨false, 35599917589590953⟩), (true, ⟨false, 34160613569322055⟩), (true, ⟨false, 33800787564254830⟩), (true, ⟨false, 33755809313621427⟩), (true, ⟨false, 33733320188304725⟩), (true, ⟨false, 33722075625646374⟩), (true, ⟨false, 33716453344317199⟩), (true, ⟨false, 33713642203652611⟩)], [(true, ⟨false, 33608180504657688⟩), (true, ⟨false, 33581815079908957⟩), (true, ⟨false, 33568632367534591⟩), (true, ⟨false, 33562041011347408⟩), (true, ⟨false, 33560393172300612⟩)], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_b0_p44_9 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_10 : SlimCountTreeJ := .split 2 t_b0_p44_8 t_b0_p44_9

private theorem ok_b0_p44_10 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_8 ok_b0_p44_9

private def t_b0_p44_11 : SlimCountTreeJ := .split 1 t_b0_p44_7 t_b0_p44_10

private theorem ok_b0_p44_11 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨4843, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_7 ok_b0_p44_10

private def t_b0_p44_12 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75495500999472771⟩), (false, ⟨false, 73158959640024783⟩), (false, ⟨false, 71990688960300789⟩), (false, ⟨false, 71917672042818039⟩), (false, ⟨false, 71881163584076664⟩), (false, ⟨false, 71862909354705976⟩), (true, ⟨false, 65423158064543664⟩), (true, ⟨false, 64254887384819670⟩), (true, ⟨false, 64218378926078295⟩), (true, ⟨false, 64200124696707607⟩)], [], .fast⟩, [], [6], 5, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))))

private theorem ok_b0_p44_12 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨4843, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_12 = true := by
  prawitz_kernel_rfl

private def pc_b0_p44_13 : ProbSlabCache :=
  { n := 14, pL := ⟨88, 200⟩, pU := ⟨89, 200⟩,
    massTbl := [(⟨false, 303320318648625⟩, ⟨false, 343899954154268⟩), (⟨false, 3404838892217896⟩, ⟨false, 3782899495696958⟩), (⟨false, 17745038731063553⟩, ⟨false, 19319808138738016⟩), (⟨false, 56912016110437852⟩, ⟨false, 60719397007462284⟩), (⟨false, 125488431919186336⟩, ⟨false, 131197268533981650⟩), (⟨false, 201233701636173206⟩, ⟨false, 206167136267684592⟩), (⟨false, 242024316832693395⟩, ⟨false, 242982696315487128⟩), (⟨false, 218188543630230888⟩, ⟨false, 221777752361492184⟩), (⟨false, 150004623745781805⟩, ⟨false, 155594076262623999⟩), (⟨false, 78573850533504326⟩, ⟨false, 83170407131373562⟩), (⟨false, 30868298423876914⟩, ⟨false, 33343091147261896⟩), (⟨false, 8819513835393352⟩, ⟨false, 9721654748915200⟩), (⟨false, 1732404503380824⟩, ⟨false, 1948710073543779⟩), (⟨false, 209411533375702⟩, ⟨false, 240381422793358⟩), (⟨false, 11752688097616⟩, ⟨false, 13767018422528⟩)],
    cumHiTbl := [⟨false, 343899954154268⟩, ⟨false, 4126799449851226⟩, ⟨false, 23446607588589242⟩, ⟨false, 84166004596051526⟩, ⟨false, 215363273130033176⟩, ⟨false, 421530409397717768⟩, ⟨false, 664513105713204896⟩, ⟨false, 882701649343439216⟩, ⟨false, 1032706273089224024⟩, ⟨false, 1111280123622730352⟩, ⟨false, 1142148422046608267⟩, ⟨false, 1150967935882001983⟩, ⟨false, 1152700340385382898⟩, ⟨false, 1152909751918758614⟩, ⟨false, 1152921504606856231⟩],
    cdfMidTbl := [⟨⟨false, 323018907479635⟩, ⟨false, 323018907479637⟩⟩, ⟨⟨false, 3912439771760061⟩, ⟨false, 3912439771760091⟩⟩, ⟨⟨false, 22430954141063373⟩, ⟨false, 22430954141063494⟩⟩, ⟨⟨false, 81225161196968057⟩, ⟨false, 81225161196968542⟩⟩, ⟨⟨false, 209557359781997496⟩, ⟨false, 209557359781998982⟩⟩, ⟨⟨false, 413277531526841250⟩, ⟨false, 413277531526846740⟩⟩, ⟨⟨false, 655823296541443299⟩, ⟨false, 655823296541451792⟩⟩, ⟨⟨false, 875839185882042651⟩, ⟨false, 875839185882054576⟩⟩, ⟨⟨false, 1028641700956593993⟩, ⟨false, 1028641700956608921⟩⟩, ⟨⟨false, 1109496843462411673⟩, ⟨false, 1109496843462428603⟩⟩, ⟨⟨false, 1141585095084675510⟩, ⟨false, 1141585095084693441⟩⟩, ⟨⟨false, 1150846604317680994⟩, ⟨false, 1150846604317699289⟩⟩, ⟨⟨false, 1152684370163243732⟩, ⟨false, 1152684370163262118⟩⟩, ⟨⟨false, 1152908781722170672⟩, ⟨false, 1152908781722189086⟩⟩, ⟨⟨false, 1152921504606837574⟩, ⟨false, 1152921504606855989⟩⟩] }

private theorem pc_b0_p44_13_eq :
    pc_b0_p44_13 = buildProbSlabCache spec_b0_p44.n ⟨88, 200⟩ ⟨89, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p44_14 : ProbSlabCache :=
  { n := 14, pL := ⟨89, 200⟩, pU := ⟨90, 200⟩,
    massTbl := [(⟨false, 267225188909295⟩, ⟨false, 303320318648626⟩), (⟨false, 3060943072961004⟩, ⟨false, 3404838892217910⟩), (⟨false, 16278651797110885⟩, ⟨false, 17745038731063644⟩), (⟨false, 53275587699635392⟩, ⟨false, 56912016110438216⟩), (⟨false, 119870072324180178⟩, ⟨false, 125488431919187337⟩), (⟨false, 196151027439567200⟩, ⟨false, 201233701636175208⟩), (⟨false, 240730806403103016⟩, ⟨false, 242024316832696398⟩), (⟨false, 221777752361488752⟩, ⟨false, 225098935857451656⟩), (⟨false, 155594076262620996⟩, ⟨false, 161150374534311162⟩), (⟨false, 83170407131371560⟩, ⟨false, 87900204291443544⟩), (⟨false, 33343091147260895⟩, ⟨false, 35959174482863632⟩), (⟨false, 9721654748914836⟩, ⟨false, 10698597366802436⟩), (⟨false, 1948710073543688⟩, ⟨false, 2188349461391366⟩), (⟨false, 240381422793330⟩, ⟨false, 275456575559760⟩), (⟨false, 13767018422527⟩, ⟨false, 16098111558687⟩)],
    cumHiTbl := [⟨false, 303320318648626⟩, ⟨false, 3708159210866536⟩, ⟨false, 21453197941930180⟩, ⟨false, 78365214052368396⟩, ⟨false, 203853645971555733⟩, ⟨false, 405087347607730941⟩, ⟨false, 647111664440427339⟩, ⟨false, 868889416801919523⟩, ⟨false, 1024483493064543522⟩, ⟨false, 1107653900195917084⟩, ⟨false, 1140996991343178980⟩, ⟨false, 1150718646092094180⟩, ⟨false, 1152667356165637959⟩, ⟨false, 1152907737588431317⟩, ⟨false, 1152921504606853845⟩],
    cdfMidTbl := [⟨⟨false, 284742106007289⟩, ⟨false, 284742106007290⟩⟩, ⟨⟨false, 3513537208515271⟩, ⟨false, 3513537208515300⟩⟩, ⟨⟨false, 20512193777601463⟩, ⟨false, 20512193777601583⟩⟩, ⟨⟨false, 75584764381518511⟩, ⟨false, 75584764381518995⟩⟩, ⟨⟨false, 198252062480062710⟩, ⟨false, 198252062480064195⟩⟩, ⟨⟨false, 396961984286753004⟩, ⟨false, 396961984286756491⟩⟩, ⟨⟨false, 638381052183116361⟩, ⟨false, 638381052183122851⟩⟩, ⟨⟨false, 861853647676066593⟩, ⟨false, 861853647676076515⟩⟩, ⟨⟨false, 1020231001834812315⟩, ⟨false, 1020231001834828243⟩⟩, ⟨⟨false, 1105749995483124539⟩, ⟨false, 1105749995483142469⟩⟩, ⟨⟨false, 1140383253091830295⟩, ⟨false, 1140383253091849226⟩⟩, ⟨⟨false, 1150583751836311067⟩, ⟨false, 1150583751836330726⟩⟩, ⟨⟨false, 1152649237441811111⟩, ⟨false, 1152649237441830952⟩⟩, ⟨⟨false, 1152906614346360015⟩, ⟨false, 1152906614346379884⟩⟩, ⟨⟨false, 1152921504606836503⟩, ⟨false, 1152921504606856374⟩⟩] }

private theorem pc_b0_p44_14_eq :
    pc_b0_p44_14 = buildProbSlabCache spec_b0_p44.n ⟨89, 200⟩ ⟨90, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p44_15 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_b0_p44_15 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_13 spec_b0_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_15 = true := by
  prawitz_kernel_rfl

private def pc_b0_p44_16 : ProbSlabCache :=
  { n := 14, pL := ⟨176, 400⟩, pU := ⟨177, 400⟩,
    massTbl := [(⟨false, 323018907479635⟩, ⟨false, 343899954154268⟩), (⟨false, 3589420864280426⟩, ⟨false, 3782899495696958⟩), (⟨false, 18518514369303312⟩, ⟨false, 19319808138738016⟩), (⟨false, 58794207055904684⟩, ⟨false, 60719397007462284⟩), (⟨false, 128332198585029439⟩, ⟨false, 131197268533981650⟩), (⟨false, 203720171744843754⟩, ⟨false, 206167136267684592⟩), (⟨false, 242545765014602049⟩, ⟨false, 242982696315487128⟩), (⟨false, 218188543630230888⟩, ⟨false, 220015889340602784⟩), (⟨false, 150004623745781805⟩, ⟨false, 152802515074554345⟩), (⟨false, 78573850533504326⟩, ⟨false, 80855142505819682⟩), (⟨false, 30868298423876914⟩, ⟨false, 32088251622264838⟩), (⟨false, 8819513835393352⟩, ⟨false, 9261509233005848⟩), (⟨false, 1732404503380824⟩, ⟨false, 1837765845562829⟩), (⟨false, 209411533375702⟩, ⟨false, 224411558926968⟩), (⟨false, 11752688097616⟩, ⟨false, 12722884666903⟩)],
    cumHiTbl := [⟨false, 343899954154268⟩, ⟨false, 4126799449851226⟩, ⟨false, 23446607588589242⟩, ⟨false, 84166004596051526⟩, ⟨false, 215363273130033176⟩, ⟨false, 421530409397717768⟩, ⟨false, 664513105713204896⟩, ⟨false, 882701649343439216⟩, ⟨false, 1032706273089224024⟩, ⟨false, 1111280123622730352⟩, ⟨false, 1142148422046608267⟩, ⟨false, 1150967935882001983⟩, ⟨false, 1152700340385382898⟩, ⟨false, 1152909751918758614⟩, ⟨false, 1152921504606856231⟩],
    cdfMidTbl := [⟨⟨false, 333307622522660⟩, ⟨false, 333307622522662⟩⟩, ⟨⟨false, 4018332836184816⟩, ⟨false, 4018332836184846⟩⟩, ⟨⟨false, 22933971209222495⟩, ⟨false, 22933971209222616⟩⟩, ⟨⟨false, 82685383698549599⟩, ⟨false, 82685383698550084⟩⟩, ⟨⟨false, 212447539568827530⟩, ⟨false, 212447539568829016⟩⟩, ⟨⟨false, 417396268974679962⟩, ⟨false, 417396268974683450⟩⟩, ⟨⟨false, 660171106156780185⟩, ⟨false, 660171106156786676⟩⟩, ⟨⟨false, 879281409832793649⟩, ⟨false, 879281409832803572⟩⟩, ⟨⟨false, 1030685649313618980⟩, ⟨false, 1030685649313631906⟩⟩, ⟨⟨false, 1110395860404939790⟩, ⟨false, 1110395860404954718⟩⟩, ⟨⟨false, 1141869802815718658⟩, ⟨false, 1141869802815734587⟩⟩, ⟨⟨false, 1150908079546249342⟩, ⟨false, 1150908079546265635⟩⟩, ⟨⟨false, 1152692482055129242⟩, ⟨false, 1152692482055145717⟩⟩, ⟨⟨false, 1152909275751785436⟩, ⟨false, 1152909275751801953⟩⟩, ⟨⟨false, 1152921504606838111⟩, ⟨false, 1152921504606854629⟩⟩] }

private theorem pc_b0_p44_16_eq :
    pc_b0_p44_16 = buildProbSlabCache spec_b0_p44.n ⟨176, 400⟩ ⟨177, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p44_17 : ProbSlabCache :=
  { n := 14, pL := ⟨177, 400⟩, pU := ⟨178, 400⟩,
    massTbl := [(⟨false, 303320318648625⟩, ⟨false, 323018907479637⟩), (⟨false, 3404838892217896⟩, ⟨false, 3589420864280454⟩), (⟨false, 17745038731063553⟩, ⟨false, 18518514369303403⟩), (⟨false, 56912016110437852⟩, ⟨false, 58794207055905048⟩), (⟨false, 125488431919186336⟩, ⟨false, 128332198585030440⟩), (⟨false, 201233701636173206⟩, ⟨false, 203720171744847758⟩), (⟨false, 242024316832693395⟩, ⟨false, 242545765014605052⟩), (⟨false, 220015889340599352⟩, ⟨false, 221777752361492184⟩), (⟨false, 152802515074551342⟩, ⟨false, 155594076262623999⟩), (⟨false, 80855142505817680⟩, ⟨false, 83170407131373562⟩), (⟨false, 32088251622263837⟩, ⟨false, 33343091147261896⟩), (⟨false, 9261509233005484⟩, ⟨false, 9721654748915200⟩), (⟨false, 1837765845562738⟩, ⟨false, 1948710073543779⟩), (⟨false, 224411558926940⟩, ⟨false, 240381422793358⟩), (⟨false, 12722884666902⟩, ⟨false, 13767018422528⟩)],
    cumHiTbl := [⟨false, 323018907479637⟩, ⟨false, 3912439771760091⟩, ⟨false, 22430954141063494⟩, ⟨false, 81225161196968542⟩, ⟨false, 209557359781998982⟩, ⟨false, 413277531526846740⟩, ⟨false, 655823296541451792⟩, ⟨false, 875839185882054576⟩, ⟨false, 1028641700956608921⟩, ⟨false, 1109496843462428603⟩, ⟨false, 1141585095084693441⟩, ⟨false, 1150846604317699289⟩, ⟨false, 1152684370163262118⟩, ⟨false, 1152908781722189086⟩, ⟨false, 1152921504606855989⟩],
    cdfMidTbl := [⟨⟨false, 313025757862470⟩, ⟨false, 313025757862471⟩⟩, ⟨⟨false, 3809066244551178⟩, ⟨false, 3809066244551193⟩⟩, ⟨⟨false, 21937411015414505⟩, ⟨false, 21937411015414611⟩⟩, ⟨⟨false, 79785162868506433⟩, ⟨false, 79785162868506903⟩⟩, ⟨⟨false, 206692730838351095⟩, ⟨false, 206692730838352566⟩⟩, ⟨⟨false, 409174468498102645⟩, ⟨false, 409174468498108120⟩⟩, ⟨⟨false, 651470030978592163⟩, ⟨false, 651470030978600641⟩⟩, ⟨⟨false, 872375134492106011⟩, ⟨false, 872375134492117921⟩⟩, ⟨⟨false, 1026574342983980557⟩, ⟨false, 1026574342983995470⟩⟩, ⟨⟨false, 1108582910796139545⟩, ⟨false, 1108582910796156460⟩⟩, ⟨⟨false, 1141294193462787130⟩, ⟨false, 1141294193462805046⟩⟩, ⟨⟨false, 1150783472602039042⟩, ⟨false, 1150783472602057686⟩⟩, ⟨⟨false, 1152675997374193240⟩, ⟨false, 1152675997374211975⟩⟩, ⟨⟨false, 1152908269213126598⟩, ⟨false, 1152908269213145347⟩⟩, ⟨⟨false, 1152921504606837889⟩, ⟨false, 1152921504606856639⟩⟩] }

private theorem pc_b0_p44_17_eq :
    pc_b0_p44_17 = buildProbSlabCache spec_b0_p44.n ⟨177, 400⟩ ⟨178, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p44_18 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [10], 3, true⟩)))))

private theorem ok_b0_p44_18 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_16 spec_b0_p44 6
      { pL := ⟨176, 400⟩, pU := ⟨177, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_19 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9274145], [0, 0, 0, 9084990], [0, 0, 0, 8895835], [0, 0, 0, 8706679], [0, 0, 0, 8517524]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9275261], [0, 0, 0, 9086457], [0, 0, 0, 8897652], [0, 0, 0, 8708848], [0, 0, 0, 8520044]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9276486], [0, 0, 0, 9088036], [0, 0, 0, 8899586], [0, 0, 0, 8711136], [0, 0, 0, 8522686]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9277469], [0, 0, 0, 9089376], [0, 0, 0, 8901283], [0, 0, 0, 8713190], [0, 0, 0, 8525097]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩)))))

private theorem ok_b0_p44_19 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_16 spec_b0_p44 6
      { pL := ⟨176, 400⟩, pU := ⟨177, 400⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_20 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17072092], [0, 0, 0, 15968204], [0, 0, 0, 14864315], [0, 0, 0, 13760427], [0, 0, 0, 12656539]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩))

private theorem ok_b0_p44_20 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_16 spec_b0_p44 6
      { pL := ⟨176, 400⟩, pU := ⟨177, 400⟩, lamL := ⟨4843, 640000⟩, lamU := ⟨9686, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_21 : SlimCountTreeJ := .split 1 t_b0_p44_19 t_b0_p44_20

private theorem ok_b0_p44_21 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_16 spec_b0_p44 6
      { pL := ⟨176, 400⟩, pU := ⟨177, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨176, 400⟩, pU := ⟨177, 400⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨176, 400⟩, pU := ⟨177, 400⟩, lamL := ⟨4843, 640000⟩, lamU := ⟨9686, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_19 ok_b0_p44_20

private def t_b0_p44_22 : SlimCountTreeJ := .split 3 t_b0_p44_18 t_b0_p44_21

private theorem ok_b0_p44_22 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_16 spec_b0_p44 6
      { pL := ⟨176, 400⟩, pU := ⟨177, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨176, 400⟩, pU := ⟨177, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨176, 400⟩, pU := ⟨177, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_18 ok_b0_p44_21

private def t_b0_p44_23 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [10], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [10], 5, true⟩)))))

private theorem ok_b0_p44_23 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_17 spec_b0_p44 6
      { pL := ⟨177, 400⟩, pU := ⟨178, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_23 = true := by
  prawitz_kernel_rfl

private def pc_b0_p44_24 : ProbSlabCache :=
  { n := 14, pL := ⟨354, 800⟩, pU := ⟨355, 800⟩,
    massTbl := [(⟨false, 313025757862470⟩, ⟨false, 323018907479637⟩), (⟨false, 3496040486688708⟩, ⟨false, 3589420864280454⟩), (⟨false, 18128344770863327⟩, ⟨false, 18518514369303403⟩), (⟨false, 57847751853091928⟩, ⟨false, 58794207055905048⟩), (⟨false, 126907567969844662⟩, ⟨false, 128332198585030440⟩), (⟨false, 202481737659751550⟩, ⟨false, 203720171744847758⟩), (⟨false, 242295562480489518⟩, ⟨false, 242545765014605052⟩), (⟨false, 220015889340599352⟩, ⟨false, 220905103513517280⟩), (⟨false, 152802515074551342⟩, ⟨false, 154199208491877549⟩), (⟨false, 80855142505817680⟩, ⟨false, 82008567812160990⟩), (⟨false, 32088251622263837⟩, ⟨false, 32711282666648586⟩), (⟨false, 9261509233005484⟩, ⟨false, 9489279139252640⟩), (⟨false, 1837765845562738⟩, ⟨false, 1892524772154289⟩), (⟨false, 224411558926940⟩, ⟨false, 232271838933372⟩), (⟨false, 12722884666902⟩, ⟨false, 13235393711292⟩)],
    cumHiTbl := [⟨false, 323018907479637⟩, ⟨false, 3912439771760091⟩, ⟨false, 22430954141063494⟩, ⟨false, 81225161196968542⟩, ⟨false, 209557359781998982⟩, ⟨false, 413277531526846740⟩, ⟨false, 655823296541451792⟩, ⟨false, 875839185882054576⟩, ⟨false, 1028641700956608921⟩, ⟨false, 1109496843462428603⟩, ⟨false, 1141585095084693441⟩, ⟨false, 1150846604317699289⟩, ⟨false, 1152684370163262118⟩, ⟨false, 1152908781722189086⟩, ⟨false, 1152921504606855989⟩],
    cdfMidTbl := [⟨⟨false, 317985882477316⟩, ⟨false, 317985882477318⟩⟩, ⟨⟨false, 3860441403767820⟩, ⟨false, 3860441403767850⟩⟩, ⟨⟨false, 22183007363214842⟩, ⟨false, 22183007363214963⟩⟩, ⟨⟨false, 80502644917638906⟩, ⟨false, 80502644917639391⟩⟩, ⟨⟨false, 208121851788276388⟩, ⟨false, 208121851788277874⟩⟩, ⟨⟨false, 411224023889919202⟩, ⟨false, 411224023889922690⟩⟩, ⟨⟨false, 653647323586998703⟩, ⟨false, 653647323587005194⟩⟩, ⟨⟨false, 874109878642606711⟩, ⟨false, 874109878642616634⟩⟩, ⟨⟨false, 1027610953381801894⟩, ⟨false, 1027610953381814820⟩⟩, ⟨⟨false, 1109041751728295490⟩, ⟨false, 1109041751728310418⟩⟩, ⟨⟨false, 1141440425144492578⟩, ⟨false, 1141440425144508507⟩⟩, ⟨⟨false, 1150815247898123458⟩, ⟨false, 1150815247898139751⟩⟩, ⟨⟨false, 1152680216846586988⟩, ⟨false, 1152680216846603463⟩⟩, ⟨⟨false, 1152908527816881500⟩, ⟨false, 1152908527816898003⟩⟩, ⟨⟨false, 1152921504606839718⟩, ⟨false, 1152921504606856222⟩⟩] }

private theorem pc_b0_p44_24_eq :
    pc_b0_p44_24 = buildProbSlabCache spec_b0_p44.n ⟨354, 800⟩ ⟨355, 800⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p44_25 : ProbSlabCache :=
  { n := 14, pL := ⟨355, 800⟩, pU := ⟨356, 800⟩,
    massTbl := [(⟨false, 303320318648625⟩, ⟨false, 313025757862471⟩), (⟨false, 3404838892217896⟩, ⟨false, 3496040486688722⟩), (⟨false, 17745038731063553⟩, ⟨false, 18128344770863418⟩), (⟨false, 56912016110437852⟩, ⟨false, 57847751853092292⟩), (⟨false, 125488431919186336⟩, ⟨false, 126907567969845663⟩), (⟨false, 201233701636173206⟩, ⟨false, 202481737659755554⟩), (⟨false, 242024316832693395⟩, ⟨false, 242295562480492521⟩), (⟨false, 220905103513513848⟩, ⟨false, 221777752361492184⟩), (⟨false, 154199208491874546⟩, ⟨false, 155594076262623999⟩), (⟨false, 82008567812158988⟩, ⟨false, 83170407131373562⟩), (⟨false, 32711282666647585⟩, ⟨false, 33343091147261896⟩), (⟨false, 9489279139251912⟩, ⟨false, 9721654748915200⟩), (⟨false, 1892524772154198⟩, ⟨false, 1948710073543779⟩), (⟨false, 232271838933358⟩, ⟨false, 240381422793358⟩), (⟨false, 13235393711291⟩, ⟨false, 13767018422528⟩)],
    cumHiTbl := [⟨false, 313025757862471⟩, ⟨false, 3809066244551193⟩, ⟨false, 21937411015414611⟩, ⟨false, 79785162868506903⟩, ⟨false, 206692730838352566⟩, ⟨false, 409174468498108120⟩, ⟨false, 651470030978600641⟩, ⟨false, 872375134492117921⟩, ⟨false, 1026574342983995470⟩, ⟨false, 1108582910796156460⟩, ⟨false, 1141294193462805046⟩, ⟨false, 1150783472602057686⟩, ⟨false, 1152675997374211975⟩, ⟨false, 1152908269213145347⟩, ⟨false, 1152921504606856639⟩],
    cdfMidTbl := [⟨⟨false, 308137557851958⟩, ⟨false, 308137557851959⟩⟩, ⟨⟨false, 3758307693800648⟩, ⟨false, 3758307693800677⟩⟩, ⟨⟨false, 21694147157565416⟩, ⟨false, 21694147157565536⟩⟩, ⟨⟨false, 79072693203625200⟩, ⟨false, 79072693203625684⟩⟩, ⟨⟨false, 205269995966907951⟩, ⟨false, 205269995966909436⟩⟩, ⟨⟨false, 407128898699627183⟩, ⟨false, 407128898699630670⟩⟩, ⟨⟨false, 649291463114075861⟩, ⟨false, 649291463114082351⟩⟩, ⟨⟨false, 870634973702115701⟩, ⟨false, 870634973702125623⟩⟩, ⟨⟨false, 1025531859556543418⟩, ⟨false, 1025531859556556343⟩⟩, ⟨⟨false, 1108120300383313296⟩, ⟨false, 1108120300383328223⟩⟩, ⟨⟨false, 1141146386675682466⟩, ⟨false, 1141146386675698394⟩⟩, ⟨⟨false, 1150751273618672350⟩, ⟨false, 1150751273618688642⟩⟩, ⟨⟨false, 1152671710799905648⟩, ⟨false, 1152671710799922122⟩⟩, ⟨⟨false, 1152908005830771248⟩, ⟨false, 1152908005830787750⟩⟩, ⟨⟨false, 1152921504606839498⟩, ⟨false, 1152921504606856001⟩⟩] }

private theorem pc_b0_p44_25_eq :
    pc_b0_p44_25 = buildProbSlabCache spec_b0_p44.n ⟨355, 800⟩ ⟨356, 800⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p44_26 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6551480], [0, 0, 0, 6418928], [0, 0, 0, 6286376], [0, 0, 0, 6153824], [0, 0, 0, 6021272]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6552929], [0, 0, 0, 6420633], [0, 0, 0, 6288338], [0, 0, 0, 6156043], [0, 0, 0, 6023748]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩))))

private theorem ok_b0_p44_26 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_24 spec_b0_p44 6
      { pL := ⟨354, 800⟩, pU := ⟨355, 800⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_27 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [12], 5, true⟩))))

private theorem ok_b0_p44_27 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_25 spec_b0_p44 6
      { pL := ⟨355, 800⟩, pU := ⟨356, 800⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_27 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_28 : SlimCountTreeJ := .split 0 t_b0_p44_26 t_b0_p44_27

private theorem ok_b0_p44_28 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_17 spec_b0_p44 6
      { pL := ⟨177, 400⟩, pU := ⟨178, 400⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_28 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨354, 800⟩, pU := ⟨355, 800⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨355, 800⟩, pU := ⟨356, 800⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p44_24_eq pc_b0_p44_25_eq ok_b0_p44_26 ok_b0_p44_27

private def t_b0_p44_29 : SlimCountTreeJ :=
  (.slim (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17037215], [0, 0, 0, 15939131], [0, 0, 0, 14841048], [0, 0, 0, 13742965], [0, 0, 0, 12644881]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17029753], [0, 0, 0, 15935984], [0, 0, 0, 14842216], [0, 0, 0, 13748447], [0, 0, 0, 12654678]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩)))

private theorem ok_b0_p44_29 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_17 spec_b0_p44 6
      { pL := ⟨177, 400⟩, pU := ⟨178, 400⟩, lamL := ⟨4843, 640000⟩, lamU := ⟨9686, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_30 : SlimCountTreeJ := .split 1 t_b0_p44_28 t_b0_p44_29

private theorem ok_b0_p44_30 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_17 spec_b0_p44 6
      { pL := ⟨177, 400⟩, pU := ⟨178, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨177, 400⟩, pU := ⟨178, 400⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨177, 400⟩, pU := ⟨178, 400⟩, lamL := ⟨4843, 640000⟩, lamU := ⟨9686, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_28 ok_b0_p44_29

private def t_b0_p44_31 : SlimCountTreeJ := .split 3 t_b0_p44_23 t_b0_p44_30

private theorem ok_b0_p44_31 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_17 spec_b0_p44 6
      { pL := ⟨177, 400⟩, pU := ⟨178, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨177, 400⟩, pU := ⟨178, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨177, 400⟩, pU := ⟨178, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_23 ok_b0_p44_30

private def t_b0_p44_32 : SlimCountTreeJ := .split 0 t_b0_p44_22 t_b0_p44_31

private theorem ok_b0_p44_32 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_13 spec_b0_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_32 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨176, 400⟩, pU := ⟨177, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨177, 400⟩, pU := ⟨178, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p44_16_eq pc_b0_p44_17_eq ok_b0_p44_22 ok_b0_p44_31

private def t_b0_p44_33 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21655146], [0, 0, 0, 19447370], [0, 0, 0, 17239593], [0, 0, 0, 15031817], [0, 0, 0, 12824041]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21595080], [0, 0, 0, 19404462], [0, 0, 0, 17213844], [0, 0, 0, 15023225], [0, 0, 0, 12832607]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p44_33 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_13 spec_b0_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨4843, 320000⟩, lamU := ⟨9686, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_34 : SlimCountTreeJ := .split 1 t_b0_p44_32 t_b0_p44_33

private theorem ok_b0_p44_34 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_13 spec_b0_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨4843, 320000⟩, lamU := ⟨9686, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_32 ok_b0_p44_33

private def t_b0_p44_35 : SlimCountTreeJ := .split 3 t_b0_p44_15 t_b0_p44_34

private theorem ok_b0_p44_35 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_13 spec_b0_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_15 ok_b0_p44_34

private def t_b0_p44_36 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_b0_p44_36 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_14 spec_b0_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_36 = true := by
  prawitz_kernel_rfl

private def pc_b0_p44_37 : ProbSlabCache :=
  { n := 14, pL := ⟨178, 400⟩, pU := ⟨179, 400⟩,
    massTbl := [(⟨false, 284742106007289⟩, ⟨false, 303320318648626⟩), (⟨false, 3228795102507982⟩, ⟨false, 3404838892217910⟩), (⟨false, 16998656569086192⟩, ⟨false, 17745038731063644⟩), (⟨false, 55072570603917048⟩, ⟨false, 56912016110438216⟩), (⟨false, 122667298098544199⟩, ⟨false, 125488431919187337⟩), (⟨false, 198709921806690294⟩, ⟨false, 201233701636175208⟩), (⟨false, 241419067896363357⟩, ⟨false, 242024316832696398⟩), (⟨false, 221777752361488752⟩, ⟨false, 223472595492953664⟩), (⟨false, 155594076262620996⟩, ⟨false, 158377354158751728⟩), (⟨false, 83170407131371560⟩, ⟨false, 85518993648314226⟩), (⟨false, 33343091147260895⟩, ⟨false, 34633257608706757⟩), (⟨false, 9721654748914836⟩, ⟨false, 10200498744481500⟩), (⟨false, 1948710073543688⟩, ⟨false, 2065485605500226⟩), (⟨false, 240381422793330⟩, ⟨false, 257376904548932⟩), (⟨false, 13767018422527⟩, ⟨false, 14890260476490⟩)],
    cumHiTbl := [⟨false, 303320318648626⟩, ⟨false, 3708159210866536⟩, ⟨false, 21453197941930180⟩, ⟨false, 78365214052368396⟩, ⟨false, 203853645971555733⟩, ⟨false, 405087347607730941⟩, ⟨false, 647111664440427339⟩, ⟨false, 868889416801919523⟩, ⟨false, 1024483493064543522⟩, ⟨false, 1107653900195917084⟩, ⟨false, 1140996991343178980⟩, ⟨false, 1150718646092094180⟩, ⟨false, 1152667356165637959⟩, ⟨false, 1152907737588431317⟩, ⟨false, 1152921504606853845⟩],
    cdfMidTbl := [⟨⟨false, 293894926602156⟩, ⟨false, 293894926602158⟩⟩, ⟨⟨false, 3609666581585384⟩, ⟨false, 3609666581585414⟩⟩, ⟨⟨false, 20978172507970452⟩, ⟨false, 20978172507970664⟩⟩, ⟨⟨false, 76965139692796584⟩, ⟨false, 76965139692797160⟩⟩, ⟨⟨false, 201040094622149011⟩, ⟨false, 201040094622150588⟩⟩, ⟨⟨false, 401016432815280511⟩, ⟨false, 401016432815284090⟩⟩, ⟨⟨false, 642748552685306296⟩, ⟨false, 642748552685312878⟩⟩, ⟨⟨false, 865382198073502624⟩, ⟨false, 865382198073512638⟩⟩, ⟨⟨false, 1022369071613315941⟩, ⟨false, 1022369071613328958⟩⟩, ⟨⟨false, 1106709649271274563⟩, ⟨false, 1106709649271289582⟩⟩, ⟨⟨false, 1140693380900948389⟩, ⟨false, 1140693380900964409⟩⟩, ⟨⟨false, 1150652085757745813⟩, ⟨false, 1150652085757762197⟩⟩, ⟨⟨false, 1152658438824267617⟩, ⟨false, 1152658438824284183⟩⟩, ⟨⟨false, 1152907186191778749⟩, ⟨false, 1152907186191795329⟩⟩, ⟨⟨false, 1152921504606838644⟩, ⟨false, 1152921504606855226⟩⟩] }

private theorem pc_b0_p44_37_eq :
    pc_b0_p44_37 = buildProbSlabCache spec_b0_p44.n ⟨178, 400⟩ ⟨179, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p44_38 : ProbSlabCache :=
  { n := 14, pL := ⟨179, 400⟩, pU := ⟨180, 400⟩,
    massTbl := [(⟨false, 267225188909295⟩, ⟨false, 284742106007290⟩), (⟨false, 3060943072961004⟩, ⟨false, 3228795102508010⟩), (⟨false, 16278651797110885⟩, ⟨false, 16998656569086283⟩), (⟨false, 53275587699635392⟩, ⟨false, 55072570603917412⟩), (⟨false, 119870072324180178⟩, ⟨false, 122667298098545200⟩), (⟨false, 196151027439567200⟩, ⟨false, 198709921806692296⟩), (⟨false, 240730806403103016⟩, ⟨false, 241419067896366360⟩), (⟨false, 223472595492950232⟩, ⟨false, 225098935857451656⟩), (⟨false, 158377354158745722⟩, ⟨false, 161150374534311162⟩), (⟨false, 85518993648312224⟩, ⟨false, 87900204291443544⟩), (⟨false, 34633257608705756⟩, ⟨false, 35959174482863632⟩), (⟨false, 10200498744480772⟩, ⟨false, 10698597366802436⟩), (⟨false, 2065485605500044⟩, ⟨false, 2188349461391366⟩), (⟨false, 257376904548904⟩, ⟨false, 275456575559760⟩), (⟨false, 14890260476488⟩, ⟨false, 16098111558687⟩)],
    cumHiTbl := [⟨false, 284742106007290⟩, ⟨false, 3513537208515300⟩, ⟨false, 20512193777601583⟩, ⟨false, 75584764381518995⟩, ⟨false, 198252062480064195⟩, ⟨false, 396961984286756491⟩, ⟨false, 638381052183122851⟩, ⟨false, 861853647676076515⟩, ⟨false, 1020231001834828243⟩, ⟨false, 1105749995483142469⟩, ⟨false, 1140383253091849226⟩, ⟨false, 1150583751836330726⟩, ⟨false, 1152649237441830952⟩, ⟨false, 1152906614346379884⟩, ⟨false, 1152921504606856374⟩],
    cdfMidTbl := [⟨⟨false, 275854564487602⟩, ⟨false, 275854564487604⟩⟩, ⟨⟨false, 3419720870870110⟩, ⟨false, 3419720870870140⟩⟩, ⟨⟨false, 20055122290243301⟩, ⟨false, 20055122290243513⟩⟩, ⟨⟨false, 74223912399585573⟩, ⟨false, 74223912399586149⟩⟩, ⟨⟨false, 195489531527585920⟩, ⟨false, 195489531527587497⟩⟩, ⟨⟨false, 392924258361834824⟩, ⟨false, 392924258361840405⟩⟩, ⟨⟨false, 634009520040392120⟩, ⟨false, 634009520040400704⟩⟩, ⟨⟨false, 858303939068837600⟩, ⟨false, 858303939068849616⟩⟩, ⟨⟨false, 1018069209765686417⟩, ⟨false, 1018069209765701436⟩⟩, ⟨⟨false, 1104774776175616885⟩, ⟨false, 1104774776175633906⟩⟩, ⟨⟨false, 1140066497650860118⟩, ⟨false, 1140066497650878140⟩⟩, ⟨⟨false, 1150513603822463674⟩, ⟨false, 1150513603822482424⟩⟩, ⟨⟨false, 1152639743910675541⟩, ⟨false, 1152639743910694382⟩⟩, ⟨⟨false, 1152906021354132041⟩, ⟨false, 1152906021354150896⟩⟩, ⟨⟨false, 1152921504606837075⟩, ⟨false, 1152921504606855932⟩⟩] }

private theorem pc_b0_p44_38_eq :
    pc_b0_p44_38 = buildProbSlabCache spec_b0_p44.n ⟨179, 400⟩ ⟨180, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p44_39 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21417623], [0, 0, 0, 20328239], [0, 0, 0, 19238855], [0, 0, 0, 18149471], [0, 0, 0, 17060087]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21409246], [0, 0, 0, 20324317], [0, 0, 0, 19239387], [0, 0, 0, 18154457], [0, 0, 0, 17069528]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p44_39 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_37 spec_b0_p44 6
      { pL := ⟨178, 400⟩, pU := ⟨179, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_39 = true := by
  prawitz_kernel_rfl

private def pc_b0_p44_40 : ProbSlabCache :=
  { n := 14, pL := ⟨356, 800⟩, pU := ⟨357, 800⟩,
    massTbl := [(⟨false, 293894926602156⟩, ⟨false, 303320318648626⟩), (⟨false, 3315771654983228⟩, ⟨false, 3404838892217910⟩), (⟨false, 17368505926385068⟩, ⟨false, 17745038731063644⟩), (⟨false, 55986967184826132⟩, ⟨false, 56912016110438216⟩), (⟨false, 124074954929352427⟩, ⟨false, 125488431919187337⟩), (⟨false, 199976338193131500⟩, ⟨false, 201233701636175208⟩), (⟨false, 241732119870025785⟩, ⟨false, 242024316832696398⟩), (⟨false, 221777752361488752⟩, ⟨false, 222633645388199760⟩), (⟨false, 155594076262620996⟩, ⟨false, 156986873539816320⟩), (⟨false, 83170407131371560⟩, ⟨false, 84340577657960624⟩), (⟨false, 33343091147260895⟩, ⟨false, 33983731629674827⟩), (⟨false, 9721654748914836⟩, ⟨false, 9958704856797788⟩), (⟨false, 1948710073543688⟩, ⟨false, 2006353066521986⟩), (⟨false, 240381422793330⟩, ⟨false, 248747367511146⟩), (⟨false, 13767018422527⟩, ⟨false, 14318415059897⟩)],
    cumHiTbl := [⟨false, 303320318648626⟩, ⟨false, 3708159210866536⟩, ⟨false, 21453197941930180⟩, ⟨false, 78365214052368396⟩, ⟨false, 203853645971555733⟩, ⟨false, 405087347607730941⟩, ⟨false, 647111664440427339⟩, ⟨false, 868889416801919523⟩, ⟨false, 1024483493064543522⟩, ⟨false, 1107653900195917084⟩, ⟨false, 1140996991343178980⟩, ⟨false, 1150718646092094180⟩, ⟨false, 1152667356165637959⟩, ⟨false, 1152907737588431317⟩, ⟨false, 1152921504606853845⟩],
    cdfMidTbl := [⟨⟨false, 298573088307300⟩, ⟨false, 298573088307301⟩⟩, ⟨⟨false, 3658614314331496⟩, ⟨false, 3658614314331525⟩⟩, ⟨⟨false, 21214545613101724⟩, ⟨false, 21214545613101844⟩⟩, ⟨⟨false, 77662703520759604⟩, ⟨false, 77662703520760088⟩⟩, ⟨⟨false, 202443679414153424⟩, ⟨false, 202443679414154909⟩⟩, ⟨⟨false, 403049848099585934⟩, ⟨false, 403049848099589421⟩⟩, ⟨⟨false, 644930679451413602⟩, ⟨false, 644930679451420092⟩⟩, ⟨⟨false, 867138484577975714⟩, ⟨false, 867138484577985636⟩⟩, ⟨⟨false, 1023429233645995280⟩, ⟨false, 1023429233646008205⟩⟩, ⟨⟨false, 1107183689929721508⟩, ⟨false, 1107183689929736435⟩⟩, ⟨⟨false, 1140845993949054497⟩, ⟨false, 1140845993949070425⟩⟩, ⟨⟨false, 1150685585120842693⟩, ⟨false, 1150685585120858985⟩⟩, ⟨⟨false, 1152662932501193581⟩, ⟨false, 1152662932501209964⟩⟩, ⟨⟨false, 1152907464403403309⟩, ⟨false, 1152907464403419706⟩⟩, ⟨⟨false, 1152921504606839896⟩, ⟨false, 1152921504606856294⟩⟩] }

private theorem pc_b0_p44_40_eq :
    pc_b0_p44_40 = buildProbSlabCache spec_b0_p44.n ⟨356, 800⟩ ⟨357, 800⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p44_41 : ProbSlabCache :=
  { n := 14, pL := ⟨357, 800⟩, pU := ⟨358, 800⟩,
    massTbl := [(⟨false, 284742106007289⟩, ⟨false, 293894926602158⟩), (⟨false, 3228795102507982⟩, ⟨false, 3315771654983256⟩), (⟨false, 16998656569086192⟩, ⟨false, 17368505926385250⟩), (⟨false, 55072570603917048⟩, ⟨false, 55986967184826496⟩), (⟨false, 122667298098544199⟩, ⟨false, 124074954929353428⟩), (⟨false, 198709921806690294⟩, ⟨false, 199976338193133502⟩), (⟨false, 241419067896363357⟩, ⟨false, 241732119870028788⟩), (⟨false, 222633645388196328⟩, ⟨false, 223472595492953664⟩), (⟨false, 156986873539813317⟩, ⟨false, 158377354158751728⟩), (⟨false, 84340577657958622⟩, ⟨false, 85518993648314226⟩), (⟨false, 33983731629673826⟩, ⟨false, 34633257608706757⟩), (⟨false, 9958704856797424⟩, ⟨false, 10200498744481500⟩), (⟨false, 2006353066521804⟩, ⟨false, 2065485605500226⟩), (⟨false, 248747367511132⟩, ⟨false, 257376904548932⟩), (⟨false, 14318415059895⟩, ⟨false, 14890260476490⟩)],
    cumHiTbl := [⟨false, 293894926602158⟩, ⟨false, 3609666581585414⟩, ⟨false, 20978172507970664⟩, ⟨false, 76965139692797160⟩, ⟨false, 201040094622150588⟩, ⟨false, 401016432815284090⟩, ⟨false, 642748552685312878⟩, ⟨false, 865382198073512638⟩, ⟨false, 1022369071613328958⟩, ⟨false, 1106709649271289582⟩, ⟨false, 1140693380900964409⟩, ⟨false, 1150652085757762197⟩, ⟨false, 1152658438824284183⟩, ⟨false, 1152907186191795329⟩, ⟨false, 1152921504606855226⟩],
    cdfMidTbl := [⟨⟨false, 289284904895399⟩, ⟨false, 289284904895400⟩⟩, ⟨⟨false, 3561309648401547⟩, ⟨false, 3561309648401576⟩⟩, ⟨⟨false, 20744061055683826⟩, ⟨false, 20744061055683946⟩⟩, ⟨⟨false, 76272500631759838⟩, ⟨false, 76272500631760322⟩⟩, ⟨⟨false, 199642889689906068⟩, ⟨false, 199642889689907553⟩⟩, ⟨⟨false, 398987134156741536⟩, ⟨false, 398987134156745023⟩⟩, ⟨⟨false, 640565328722482569⟩, ⟨false, 640565328722489059⟩⟩, ⟨⟨false, 863620578587864217⟩, ⟨false, 863620578587874139⟩⟩, ⟨⟨false, 1021302997454563944⟩, ⟨false, 1021302997454576869⟩⟩, ⟨⟨false, 1106231757898773626⟩, ⟨false, 1106231757898790555⟩⟩, ⟨⟨false, 1140539138530191520⟩, ⟨false, 1140539138530209450⟩⟩, ⟨⟨false, 1150618143009478172⟩, ⟨false, 1150618143009496466⟩⟩, ⟨⟨false, 1152653874140181533⟩, ⟨false, 1152653874140199918⟩⟩, ⟨⟨false, 1152906902868291551⟩, ⟨false, 1152906902868309964⟩⟩, ⟨⟨false, 1152921504606838659⟩, ⟨false, 1152921504606857073⟩⟩] }

private theorem pc_b0_p44_41_eq :
    pc_b0_p44_41 = buildProbSlabCache spec_b0_p44.n ⟨357, 800⟩ ⟨358, 800⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p44_42 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14764729], [0, 0, 0, 14220037], [0, 0, 0, 13675346], [0, 0, 0, 13130654], [0, 0, 0, 12585962]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p44_42 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_40 spec_b0_p44 6
      { pL := ⟨356, 800⟩, pU := ⟨357, 800⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_42 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_43 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14773920], [0, 0, 0, 14231455], [0, 0, 0, 13688990], [0, 0, 0, 13146525], [0, 0, 0, 12604060]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p44_43 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_41 spec_b0_p44 6
      { pL := ⟨357, 800⟩, pU := ⟨358, 800⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_44 : SlimCountTreeJ := .split 0 t_b0_p44_42 t_b0_p44_43

private theorem ok_b0_p44_44 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_37 spec_b0_p44 6
      { pL := ⟨178, 400⟩, pU := ⟨179, 400⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_44 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨356, 800⟩, pU := ⟨357, 800⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨357, 800⟩, pU := ⟨358, 800⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p44_40_eq pc_b0_p44_41_eq ok_b0_p44_42 ok_b0_p44_43

private def t_b0_p44_45 : SlimCountTreeJ :=
  (.slim (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17025973], [0, 0, 0, 15936590], [0, 0, 0, 14847206], [0, 0, 0, 13757822], [0, 0, 0, 12668438]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17025809], [0, 0, 0, 15940879], [0, 0, 0, 14855949], [0, 0, 0, 13771020], [0, 0, 0, 12686090]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 5, true⟩)))

private theorem ok_b0_p44_45 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_37 spec_b0_p44 6
      { pL := ⟨178, 400⟩, pU := ⟨179, 400⟩, lamL := ⟨4843, 640000⟩, lamU := ⟨9686, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_46 : SlimCountTreeJ := .split 1 t_b0_p44_44 t_b0_p44_45

private theorem ok_b0_p44_46 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_37 spec_b0_p44 6
      { pL := ⟨178, 400⟩, pU := ⟨179, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨178, 400⟩, pU := ⟨179, 400⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨178, 400⟩, pU := ⟨179, 400⟩, lamL := ⟨4843, 640000⟩, lamU := ⟨9686, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_44 ok_b0_p44_45

private def t_b0_p44_47 : SlimCountTreeJ := .split 3 t_b0_p44_39 t_b0_p44_46

private theorem ok_b0_p44_47 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_37 spec_b0_p44 6
      { pL := ⟨178, 400⟩, pU := ⟨179, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨178, 400⟩, pU := ⟨179, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨178, 400⟩, pU := ⟨179, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_39 ok_b0_p44_46

private def t_b0_p44_48 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [10], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [10], 4, true⟩)))))

private theorem ok_b0_p44_48 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_38 spec_b0_p44 6
      { pL := ⟨179, 400⟩, pU := ⟨180, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_48 = true := by
  prawitz_kernel_rfl

private def pc_b0_p44_49 : ProbSlabCache :=
  { n := 14, pL := ⟨358, 800⟩, pU := ⟨359, 800⟩,
    massTbl := [(⟨false, 275854564487602⟩, ⟨false, 284742106007290⟩), (⟨false, 3143866306382508⟩, ⟨false, 3228795102508010⟩), (⟨false, 16635401419373191⟩, ⟨false, 16998656569086283⟩), (⟨false, 54168790109342272⟩, ⟨false, 55072570603917412⟩), (⟨false, 121265619128000347⟩, ⟨false, 122667298098545200⟩), (⟨false, 197434726834248904⟩, ⟨false, 198709921806692296⟩), (⟨false, 241085261678557296⟩, ⟨false, 241419067896366360⟩), (⟨false, 223472595492950232⟩, ⟨false, 224294419028448912⟩), (⟨false, 158377354158745722⟩, ⟨false, 159765270696851820⟩), (⟨false, 85518993648312224⟩, ⟨false, 86705566409932470⟩), (⟨false, 34633257608705756⟩, ⟨false, 35291721475244234⟩), (⟨false, 10200498744480772⟩, ⟨false, 10447106171604284⟩), (⟨false, 2065485605500044⟩, ⟨false, 2126140088211958⟩), (⟨false, 257376904548904⟩, ⟨false, 266277443456514⟩), (⟨false, 14890260476488⟩, ⟨false, 15483252705036⟩)],
    cumHiTbl := [⟨false, 284742106007290⟩, ⟨false, 3513537208515300⟩, ⟨false, 20512193777601583⟩, ⟨false, 75584764381518995⟩, ⟨false, 198252062480064195⟩, ⟨false, 396961984286756491⟩, ⟨false, 638381052183122851⟩, ⟨false, 861853647676076515⟩, ⟨false, 1020231001834828243⟩, ⟨false, 1105749995483142469⟩, ⟨false, 1140383253091849226⟩, ⟨false, 1150583751836330726⟩, ⟨false, 1152649237441830952⟩, ⟨false, 1152906614346379884⟩, ⟨false, 1152921504606856374⟩],
    cdfMidTbl := [⟨⟨false, 280265624087469⟩, ⟨false, 280265624087470⟩⟩, ⟨⟨false, 3466343013204133⟩, ⟨false, 3466343013204148⟩⟩, ⟨⟨false, 20282553287245129⟩, ⟨false, 20282553287245235⟩⟩, ⟨⟨false, 74901908967822089⟩, ⟨false, 74901908967822559⟩⟩, ⟨⟨false, 196867610624875343⟩, ⟨false, 196867610624876814⟩⟩, ⟨⟨false, 394941015127949443⟩, ⟨false, 394941015127952916⟩⟩, ⟨⟨false, 636195767724841477⟩, ⟨false, 636195767724847953⟩⟩, ⟨⟨false, 860081427148198837⟩, ⟨false, 860081427148208745⟩⟩, ⟨⟨false, 1019153075597493418⟩, ⟨false, 1019153075597506329⟩⟩, ⟨⟨false, 1105264341688958032⟩, ⟨false, 1105264341688972945⟩⟩, ⟨⟨false, 1140225710764598039⟩, ⟨false, 1140225710764613953⟩⟩, ⟨⟨false, 1150548907151804287⟩, ⟨false, 1150548907151820565⟩⟩, ⟨⟨false, 1152644527709456272⟩, ⟨false, 1152644527709472732⟩⟩, ⟨⟨false, 1152906320538071380⟩, ⟨false, 1152906320538087868⟩⟩, ⟨⟨false, 1152921504606839948⟩, ⟨false, 1152921504606856437⟩⟩] }

private theorem pc_b0_p44_49_eq :
    pc_b0_p44_49 = buildProbSlabCache spec_b0_p44.n ⟨358, 800⟩ ⟨359, 800⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p44_50 : ProbSlabCache :=
  { n := 14, pL := ⟨359, 800⟩, pU := ⟨360, 800⟩,
    massTbl := [(⟨false, 267225188909295⟩, ⟨false, 275854564487604⟩), (⟨false, 3060943072961004⟩, ⟨false, 3143866306382536⟩), (⟨false, 16278651797110885⟩, ⟨false, 16635401419373373⟩), (⟨false, 53275587699635392⟩, ⟨false, 54168790109342636⟩), (⟨false, 119870072324180178⟩, ⟨false, 121265619128001348⟩), (⟨false, 196151027439567200⟩, ⟨false, 197434726834252908⟩), (⟨false, 240730806403103016⟩, ⟨false, 241085261678560299⟩), (⟨false, 224294419028445480⟩, ⟨false, 225098935857451656⟩), (⟨false, 159765270696848817⟩, ⟨false, 161150374534311162⟩), (⟨false, 86705566409930468⟩, ⟨false, 87900204291443544⟩), (⟨false, 35291721475243233⟩, ⟨false, 35959174482863632⟩), (⟨false, 10447106171603556⟩, ⟨false, 10698597366802436⟩), (⟨false, 2126140088211867⟩, ⟨false, 2188349461391366⟩), (⟨false, 266277443456500⟩, ⟨false, 275456575559760⟩), (⟨false, 15483252705034⟩, ⟨false, 16098111558687⟩)],
    cumHiTbl := [⟨false, 275854564487604⟩, ⟨false, 3419720870870140⟩, ⟨false, 20055122290243513⟩, ⟨false, 74223912399586149⟩, ⟨false, 195489531527587497⟩, ⟨false, 392924258361840405⟩, ⟨false, 634009520040400704⟩, ⟨false, 858303939068849616⟩, ⟨false, 1018069209765701436⟩, ⟨false, 1104774776175633906⟩, ⟨false, 1140066497650878140⟩, ⟨false, 1150513603822482424⟩, ⟨false, 1152639743910694382⟩, ⟨false, 1152906021354150896⟩, ⟨false, 1152921504606855932⟩],
    cdfMidTbl := [⟨⟨false, 271508043635294⟩, ⟨false, 271508043635296⟩⟩, ⟨⟨false, 3373664646623800⟩, ⟨false, 3373664646623816⟩⟩, ⟨⟨false, 19829883584270561⟩, ⟨false, 19829883584270668⟩⟩, ⟨⟨false, 73550752670163661⟩, ⟨false, 73550752670164496⟩⟩, ⟨⟨false, 194117822363787214⟩, ⟨false, 194117822363789050⟩⟩, ⟨⟨false, 390911745427839528⟩, ⟨false, 390911745427843366⟩⟩, ⟨⟨false, 631822353855287487⟩, ⟨false, 631822353855294328⟩⟩, ⟨⟨false, 856521205756482015⟩, ⟨false, 856521205756492288⟩⟩, ⟨⟨false, 1016979395543474112⟩, ⟨false, 1016979395543487388⟩⟩, ⟨⟨false, 1104281278598220472⟩, ⟨false, 1104281278598235750⟩⟩, ⟨⟨false, 1139905599776632438⟩, ⟨false, 1139905599776648717⟩⟩, ⟨⟨false, 1150477836667470606⟩, ⟨false, 1150477836667487249⟩⟩, ⟨⟨false, 1152634885000192707⟩, ⟨false, 1152634885000209441⟩⟩, ⟨⟨false, 1152905716703890801⟩, ⟨false, 1152905716703907563⟩⟩, ⟨⟨false, 1152921504606838663⟩, ⟨false, 1152921504606855426⟩⟩] }

private theorem pc_b0_p44_50_eq :
    pc_b0_p44_50 = buildProbSlabCache spec_b0_p44.n ⟨359, 800⟩ ⟨360, 800⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p44_51 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14786809], [0, 0, 0, 14246605], [0, 0, 0, 13706402], [0, 0, 0, 13166198], [0, 0, 0, 12625994]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p44_51 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_49 spec_b0_p44 6
      { pL := ⟨358, 800⟩, pU := ⟨359, 800⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_52 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14803326], [0, 0, 0, 14265417], [0, 0, 0, 13727508], [0, 0, 0, 13189599], [0, 0, 0, 12651689]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p44_52 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_50 spec_b0_p44 6
      { pL := ⟨359, 800⟩, pU := ⟨360, 800⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_52 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_53 : SlimCountTreeJ := .split 0 t_b0_p44_51 t_b0_p44_52

private theorem ok_b0_p44_53 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_38 spec_b0_p44 6
      { pL := ⟨179, 400⟩, pU := ⟨180, 400⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_53 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨358, 800⟩, pU := ⟨359, 800⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨359, 800⟩, pU := ⟨360, 800⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p44_49_eq pc_b0_p44_50_eq ok_b0_p44_51 ok_b0_p44_52

private def t_b0_p44_54 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p44_54 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_38 spec_b0_p44 6
      { pL := ⟨179, 400⟩, pU := ⟨180, 400⟩, lamL := ⟨4843, 640000⟩, lamU := ⟨9686, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_55 : SlimCountTreeJ := .split 1 t_b0_p44_53 t_b0_p44_54

private theorem ok_b0_p44_55 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_38 spec_b0_p44 6
      { pL := ⟨179, 400⟩, pU := ⟨180, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_55 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨179, 400⟩, pU := ⟨180, 400⟩, lamL := ⟨0, 640000⟩, lamU := ⟨4843, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨179, 400⟩, pU := ⟨180, 400⟩, lamL := ⟨4843, 640000⟩, lamU := ⟨9686, 640000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_53 ok_b0_p44_54

private def t_b0_p44_56 : SlimCountTreeJ := .split 3 t_b0_p44_48 t_b0_p44_55

private theorem ok_b0_p44_56 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_38 spec_b0_p44 6
      { pL := ⟨179, 400⟩, pU := ⟨180, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨179, 400⟩, pU := ⟨180, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨179, 400⟩, pU := ⟨180, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_48 ok_b0_p44_55

private def t_b0_p44_57 : SlimCountTreeJ := .split 0 t_b0_p44_47 t_b0_p44_56

private theorem ok_b0_p44_57 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_14 spec_b0_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_57 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨178, 400⟩, pU := ⟨179, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨179, 400⟩, pU := ⟨180, 400⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p44_37_eq pc_b0_p44_38_eq ok_b0_p44_47 ok_b0_p44_56

private def t_b0_p44_58 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21542953], [0, 0, 0, 19370055], [0, 0, 0, 17197156], [0, 0, 0, 15024258], [0, 0, 0, 12851359]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21504023], [0, 0, 0, 19349390], [0, 0, 0, 17194757], [0, 0, 0, 15040124], [0, 0, 0, 12885491]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p44_58 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_14 spec_b0_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨4843, 320000⟩, lamU := ⟨9686, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_58 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_59 : SlimCountTreeJ := .split 1 t_b0_p44_57 t_b0_p44_58

private theorem ok_b0_p44_59 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_14 spec_b0_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨0, 320000⟩, lamU := ⟨4843, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨4843, 320000⟩, lamU := ⟨9686, 320000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_57 ok_b0_p44_58

private def t_b0_p44_60 : SlimCountTreeJ := .split 3 t_b0_p44_36 t_b0_p44_59

private theorem ok_b0_p44_60 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_14 spec_b0_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_60 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_36 ok_b0_p44_59

private def t_b0_p44_61 : SlimCountTreeJ := .split 0 t_b0_p44_35 t_b0_p44_60

private theorem ok_b0_p44_61 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_61 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p44_13_eq pc_b0_p44_14_eq ok_b0_p44_35 ok_b0_p44_60

private def t_b0_p44_62 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 30711528], [0, 0, 0, 28514721], [0, 0, 0, 26317915], [0, 0, 0, 24121108], [0, 0, 0, 21924302]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p44_62 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_13 spec_b0_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨4843, 160000⟩, lamU := ⟨9686, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_63 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 30503554], [0, 0, 0, 28342903], [0, 0, 0, 26182252], [0, 0, 0, 24021600], [0, 0, 0, 21860949]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p44_63 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_14 spec_b0_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨4843, 160000⟩, lamU := ⟨9686, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_63 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_64 : SlimCountTreeJ := .split 0 t_b0_p44_62 t_b0_p44_63

private theorem ok_b0_p44_64 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 160000⟩, lamU := ⟨9686, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_64 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨4843, 160000⟩, lamU := ⟨9686, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨4843, 160000⟩, lamU := ⟨9686, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p44_13_eq pc_b0_p44_14_eq ok_b0_p44_62 ok_b0_p44_63

private def t_b0_p44_65 : SlimCountTreeJ := .split 1 t_b0_p44_61 t_b0_p44_64

private theorem ok_b0_p44_65 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨4843, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_65 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 160000⟩, lamU := ⟨9686, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_61 ok_b0_p44_64

private def t_b0_p44_66 : SlimCountTreeJ := .split 3 t_b0_p44_12 t_b0_p44_65

private theorem ok_b0_p44_66 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨4843, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_66 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨4843, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨4843, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_12 ok_b0_p44_65

private def t_b0_p44_67 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 36027088809132452⟩), (false, ⟨false, 32675222344748499⟩), (false, ⟨false, 32570476517736500⟩), (false, ⟨false, 32544290060983500⟩), (true, ⟨false, 29320517428180418⟩), (true, ⟨false, 25968650963796465⟩), (true, ⟨false, 24292717731604488⟩), (true, ⟨false, 24187971904592489⟩), (true, ⟨false, 24161785447839489⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 24328055], [0, 0, 0, 23268638], [0, 0, 0, 22209221], [0, 0, 0, 21149805], [0, 0, 0, 20090388]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 26061550162585327⟩), (false, ⟨false, 25446357967377314⟩), (false, ⟨false, 25369458942976312⟩), (false, ⟨false, 25331009430775811⟩), (false, ⟨false, 25311784674675561⟩), (false, ⟨false, 25302172296625436⟩), (false, ⟨false, 25297366107600373⟩), (true, ⟨false, 18831106279320711⟩), (true, ⟨false, 17600721888904686⟩), (true, ⟨false, 17293125791300680⟩), (true, ⟨false, 17139327742498677⟩), (true, ⟨false, 17062428718097675⟩), (true, ⟨false, 17023979205897174⟩), (true, ⟨false, 17004754449796924⟩), (true, ⟨false, 16999948260771861⟩)], [], (.ownSingle 8)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩))))))

private theorem ok_b0_p44_67 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_67 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_68 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 21600805], [0, 0, 0, 20100356], [0, 0, 0, 18599908], [0, 0, 0, 17099459], [0, 0, 0, 15599011]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 21450741], [0, 0, 0, 19974987], [0, 0, 0, 18499233], [0, 0, 0, 17023479], [0, 0, 0, 15547725]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15686870], [0, 0, 0, 13568037], [0, 0, 0, 11449203], [0, 0, 0, 9330370], [0, 0, 0, 7211536]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22051555], [0, 0, 0, 19050658], [0, 0, 0, 16049761], [0, 0, 0, 13048864], [0, 0, 0, 10047968]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15543316], [0, 0, 0, 13459355], [0, 0, 0, 11375393], [0, 0, 0, 9291431], [0, 0, 0, 7207469]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 21847869], [0, 0, 0, 18896360], [0, 0, 0, 15944852], [0, 0, 0, 12993344], [0, 0, 0, 10041836]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)))))

private theorem ok_b0_p44_68 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_68 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_69 : SlimCountTreeJ := .split 3 t_b0_p44_67 t_b0_p44_68

private theorem ok_b0_p44_69 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_69 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_67 ok_b0_p44_68

private def t_b0_p44_70 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 27379532], [0, 0, 0, 25879084], [0, 0, 0, 24378635], [0, 0, 0, 22878187], [0, 0, 0, 21377738]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 46216057619957881⟩), (false, ⟨false, 46032660565910429⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19454908], [0, 0, 0, 18395491], [0, 0, 0, 17336075], [0, 0, 0, 16276658], [0, 0, 0, 15217241]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6, 8], 6, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19192917], [0, 0, 0, 18150936], [0, 0, 0, 17108955], [0, 0, 0, 16066975], [0, 0, 0, 15024994]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19372702], [0, 0, 0, 18324815], [0, 0, 0, 17276928], [0, 0, 0, 16229041], [0, 0, 0, 15181154]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19314016], [0, 0, 0, 18274937], [0, 0, 0, 17235859], [0, 0, 0, 16196781], [0, 0, 0, 15157702]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))))

private theorem ok_b0_p44_70 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨9686, 160000⟩, lamU := ⟨14529, 160000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_70 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_71 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 6, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17429578], [0, 0, 0, 16660415], [0, 0, 0, 15891252], [0, 0, 0, 15122089], [0, 0, 0, 14352926]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p44_71 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_13 spec_b0_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨14529, 160000⟩, lamU := ⟨19372, 160000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_71 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_72 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 22214754977347888⟩), (false, ⟨false, 19863835401061334⟩), (false, ⟨false, 18688375612918057⟩), (false, ⟨false, 18614909376159102⟩), (false, ⟨false, 18605726096564232⟩), (true, ⟨false, 32081579769704366⟩), (true, ⟨false, 29730660193417812⟩), (true, ⟨false, 28555200405274535⟩), (true, ⟨false, 28261335458238715⟩), (true, ⟨false, 28242968899048976⟩), (true, ⟨false, 28233785619454106⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 23969442], [0, 0, 0, 22927461], [0, 0, 0, 21885480], [0, 0, 0, 20843499], [0, 0, 0, 19801518]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 26995339188819914⟩), (false, ⟨false, 25421497383053968⟩), (false, ⟨false, 24634576480170995⟩), (false, ⟨false, 24437846254450251⟩), (false, ⟨false, 24413254976235158⟩), (true, ⟨false, 36862163981176392⟩), (true, ⟨false, 35288322175410446⟩), (true, ⟨false, 34501401272527473⟩), (true, ⟨false, 34304671046806729⟩), (true, ⟨false, 34206305933946357⟩), (true, ⟨false, 34157123377516171⟩), (true, ⟨false, 34132532099301078⟩), (true, ⟨false, 34120236460193532⟩), (true, ⟨false, 34114088640639759⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19716487], [0, 0, 0, 18674506], [0, 0, 0, 17632525], [0, 0, 0, 16590544], [0, 0, 0, 15548564]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 3751461836180991⟩), (false, ⟨false, 2813596377135743⟩), (false, ⟨false, 2344663647613119⟩), (false, ⟨false, 2110197282851807⟩), (false, ⟨false, 1992964100471151⟩), (true, ⟨false, 35209570882154815⟩), (true, ⟨false, 34271705423109567⟩), (true, ⟨false, 34037239058348255⟩), (true, ⟨false, 33920005875967599⟩), (true, ⟨false, 33861389284777271⟩), (true, ⟨false, 33846735136979689⟩), (true, ⟨false, 33839408063080898⟩), (true, ⟨false, 33835744526131502⟩), (true, ⟨false, 33833912757656804⟩)], [(true, ⟨false, 33685425025676617⟩), (true, ⟨false, 33648303092681570⟩), (true, ⟨false, 33639022609432808⟩), (true, ⟨false, 33634382367808427⟩), (true, ⟨false, 33633222307402332⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 18227006441918381⟩), (false, ⟨false, 17467547840171781⟩), (false, ⟨false, 17087818539298481⟩), (true, ⟨false, 48228934316882343⟩), (true, ⟨false, 46710017113389144⟩), (true, ⟨false, 46330287812515844⟩), (true, ⟨false, 46235355487297519⟩), (true, ⟨false, 46187889324688356⟩), (true, ⟨false, 46176022784036065⟩)], [(true, ⟨false, 46138499484590638⟩), (true, ⟨false, 46119737834867924⟩), (true, ⟨false, 46110357010006567⟩), (true, ⟨false, 46105666597575889⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 14188768], [0, 0, 0, 13432264], [0, 0, 0, 12675759], [0, 0, 0, 11919255], [0, 0, 0, 11162751]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6, 8], 7, true⟩))))

private theorem ok_b0_p44_72 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_14 spec_b0_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨14529, 160000⟩, lamU := ⟨19372, 160000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_72 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_73 : SlimCountTreeJ := .split 0 t_b0_p44_71 t_b0_p44_72

private theorem ok_b0_p44_73 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨14529, 160000⟩, lamU := ⟨19372, 160000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_73 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨14529, 160000⟩, lamU := ⟨19372, 160000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨14529, 160000⟩, lamU := ⟨19372, 160000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p44_13_eq pc_b0_p44_14_eq ok_b0_p44_71 ok_b0_p44_72

private def t_b0_p44_74 : SlimCountTreeJ := .split 1 t_b0_p44_70 t_b0_p44_73

private theorem ok_b0_p44_74 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨9686, 160000⟩, lamU := ⟨14529, 160000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨14529, 160000⟩, lamU := ⟨19372, 160000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_70 ok_b0_p44_73

private def t_b0_p44_75 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 15368440], [0, 0, 0, 13867991], [0, 0, 0, 12367543], [0, 0, 0, 10867094], [0, 0, 0, 9366646]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 15269142], [0, 0, 0, 13793388], [0, 0, 0, 12317634], [0, 0, 0, 10841880], [0, 0, 0, 9366126]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 21893138], [0, 0, 0, 20392690], [0, 0, 0, 18892242], [0, 0, 0, 17391793], [0, 0, 0, 15891345]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 21735925], [0, 0, 0, 20260171], [0, 0, 0, 18784417], [0, 0, 0, 17308663], [0, 0, 0, 15832909]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)))))

private theorem ok_b0_p44_75 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_75 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_76 : SlimCountTreeJ := .split 3 t_b0_p44_74 t_b0_p44_75

private theorem ok_b0_p44_76 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_76 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_74 ok_b0_p44_75

private def t_b0_p44_77 : SlimCountTreeJ := .split 2 t_b0_p44_69 t_b0_p44_76

private theorem ok_b0_p44_77 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_77 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_69 ok_b0_p44_76

private def t_b0_p44_78 : SlimCountTreeJ := .split 1 t_b0_p44_66 t_b0_p44_77

private theorem ok_b0_p44_78 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_78 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨4843, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_66 ok_b0_p44_77

private def t_b0_p44_79 : SlimCountTreeJ := .split 3 t_b0_p44_11 t_b0_p44_78

private theorem ok_b0_p44_79 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_11 ok_b0_p44_78

private def t_b0_p44_80 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p44_80 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_80 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_81 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 39548363971128056⟩), (false, ⟨false, 35596096362096503⟩), (false, ⟨false, 33619962557580726⟩), (false, ⟨false, 33125929106451782⟩), (false, ⟨false, 32878912380887310⟩), (false, ⟨false, 32848035290191751⟩), (false, ⟨false, 32832596744843971⟩), (false, ⟨false, 32828737108507026⟩), (true, ⟨false, 7904535218063106⟩), (true, ⟨false, 3952267609031553⟩), (true, ⟨false, 1976133804515776⟩), (true, ⟨false, 988066902257888⟩), (true, ⟨false, 864558539475652⟩), (true, ⟨false, 833681448780093⟩), (true, ⟨false, 825962176106203⟩)], [(false, ⟨false, 32236282930785988⟩), (false, ⟨false, 32088169386355728⟩), (false, ⟨false, 32014112614140598⟩), (false, ⟨false, 31977084228033033⟩), (false, ⟨false, 31958570034979251⟩), (false, ⟨false, 31949312938452360⟩), (false, ⟨false, 31944684390188914⟩), (false, ⟨false, 31942370116057191⟩), (false, ⟨false, 31941212978991330⟩), (false, ⟨false, 31940634410458399⟩), (false, ⟨false, 31940345126191934⟩), (true, ⟨false, 412981088053101⟩), (true, ⟨false, 206490544026550⟩), (true, ⟨false, 203264129276135⟩), (true, ⟨false, 202457525588531⟩), (true, ⟨false, 202054223744729⟩), (false, ⟨false, 31866216032910188⟩), (false, ⟨false, 31829151486269315⟩), (false, ⟨false, 31819885349609096⟩), (false, ⟨false, 31815252281278987⟩), (false, ⟨false, 31812935747113932⟩), (false, ⟨false, 31811777480031405⟩), (false, ⟨false, 31811198346490141⟩), (false, ⟨false, 31810908779719509⟩), (false, ⟨false, 31810763996334193⟩), (false, ⟨false, 31810691604641535⟩), (true, ⟨false, 176797445776637⟩), (true, ⟨false, 164169056792591⟩), (true, ⟨false, 161011959546579⟩), (true, ⟨false, 160222685235076⟩), (true, ⟨false, 159828048079324⟩), (true, ⟨false, 159630729501448⟩), (true, ⟨false, 159532070212510⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 28191745609674364⟩), (false, ⟨false, 24643815722525499⟩), (false, ⟨false, 23756833250738282⟩), (false, ⟨false, 23535087632791478⟩), (false, ⟨false, 23424214823818076⟩), (false, ⟨false, 23410355722696400⟩), (true, ⟨false, 19261153579516799⟩), (true, ⟨false, 15713223692367934⟩), (true, ⟨false, 14826241220580717⟩), (true, ⟨false, 14382749984687109⟩), (true, ⟨false, 14161004366740305⟩), (true, ⟨false, 14105567962253604⟩), (true, ⟨false, 14091708861131928⟩)], [(false, ⟨false, 23265701354738914⟩), (false, ⟨false, 23193374170760171⟩), (false, ⟨false, 23157210578770800⟩), (false, ⟨false, 23139128782776114⟩), (false, ⟨false, 23130087884778771⟩), (false, ⟨false, 23125567435780100⟩), (false, ⟨false, 23123307211280764⟩), (false, ⟨false, 23122177099031096⟩), (false, ⟨false, 23121612042906262⟩), (false, ⟨false, 23058308098920961⟩), (false, ⟨false, 23042482112924635⟩), (false, ⟨false, 23034569119926472⟩), (false, ⟨false, 23030612623427391⟩), (false, ⟨false, 23028634375177850⟩), (false, ⟨false, 23027645251053080⟩), (false, ⟨false, 23027150688990695⟩), (true, ⟨false, 14076658743507608⟩), (true, ⟨false, 14074777478804568⟩), (true, ⟨false, 14074307162628808⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 28233528227299390⟩), (false, ⟨false, 24835579323060851⟩), (false, ⟨false, 23136604870941582⟩), (false, ⟨false, 22287117644881947⟩), (false, ⟨false, 22234024693253219⟩), (false, ⟨false, 22207478217438855⟩), (false, ⟨false, 22194204979531673⟩), (false, ⟨false, 22190886670054877⟩), (true, ⟨false, 18731053039936878⟩), (true, ⟨false, 15333104135698339⟩), (true, ⟨false, 13634129683579070⟩), (true, ⟨false, 12784642457519435⟩), (true, ⟨false, 12572270651004526⟩), (true, ⟨false, 12565634032050935⟩), (true, ⟨false, 12562315722574139⟩)], [(false, ⟨false, 21814258544438595⟩), (false, ⟨false, 21625944481630454⟩), (false, ⟨false, 21578865965928418⟩), (false, ⟨false, 21555326708077400⟩), (false, ⟨false, 21543557079151891⟩), (false, ⟨false, 21537672264689137⟩), (false, ⟨false, 21534729857457760⟩), (false, ⟨false, 21533258653842071⟩), (false, ⟨false, 21532523052034227⟩), (false, ⟨false, 21532155251130305⟩), (false, ⟨false, 21531971350678344⟩), (true, ⟨false, 12248735477016970⟩), (true, ⟨false, 12091945354238385⟩), (true, ⟨false, 12013550292849093⟩), (true, ⟨false, 11974352762154447⟩), (true, ⟨false, 11954753996807124⟩), (true, ⟨false, 11944954614133462⟩), (true, ⟨false, 11940054922796631⟩), (true, ⟨false, 11937605077128216⟩), (true, ⟨false, 11936380154294008⟩), (true, ⟨false, 11935767692876904⟩), (true, ⟨false, 11935461462168352⟩), (true, ⟨false, 11935308346814076⟩), (false, ⟨false, 21484800884750328⟩), (false, ⟨false, 21461215651786320⟩), (false, ⟨false, 21449423035304316⟩), (false, ⟨false, 21443526727063314⟩), (false, ⟨false, 21440578572942813⟩), (false, ⟨false, 21439104495882563⟩), (false, ⟨false, 21438367457352438⟩), (false, ⟨false, 21437998938087375⟩), (false, ⟨false, 21437814678454844⟩), (false, ⟨false, 21437722548638578⟩), (false, ⟨false, 21437676483730445⟩), (false, ⟨false, 21437653451276379⟩), (true, ⟨false, 11935231789136938⟩), (true, ⟨false, 11935193510298369⟩), (true, ⟨false, 11935174370879085⟩), (true, ⟨false, 11935164801169443⟩), (true, ⟨false, 11935160016314622⟩), (true, ⟨false, 11935157623887211⟩), (true, ⟨false, 11935156427673506⟩), (true, ⟨false, 11935155829566653⟩), (true, ⟨false, 11935155530513227⟩), (true, ⟨false, 11935155380986514⟩), (true, ⟨false, 11935155306223157⟩), (true, ⟨false, 11935155268841479⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p44_81 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_81 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_82 : SlimCountTreeJ := .split 3 t_b0_p44_80 t_b0_p44_81

private theorem ok_b0_p44_82 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_82 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_80 ok_b0_p44_81

private def t_b0_p44_83 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 15501026359635072⟩), (false, ⟨false, 13024484638661692⟩), (false, ⟨false, 12405349208418347⟩), (false, ⟨false, 12095781493296674⟩), (false, ⟨false, 11940997635735838⟩), (false, ⟨false, 11902301671345629⟩), (false, ⟨false, 11882953689150524⟩), (false, ⟨false, 11880535191376136⟩), (true, ⟨false, 29283671052384902⟩), (true, ⟨false, 26807129331411522⟩), (true, ⟨false, 25568858470924832⟩), (true, ⟨false, 25491466542144413⟩)], [(false, ⟨false, 11713961157165158⟩), (false, ⟨false, 11672317648612413⟩), (false, ⟨false, 11651495894336041⟩), (false, ⟨false, 11641085017197855⟩), (false, ⟨false, 11635879578628762⟩), (false, ⟨false, 11633276859344215⟩), (false, ⟨false, 11631975499701942⟩), (false, ⟨false, 11631324819880805⟩), (false, ⟨false, 11630999479970237⟩), (true, ⟨false, 25455189075528592⟩), (true, ⟨false, 25437050342220681⟩), (true, ⟨false, 25427980975566726⟩), (true, ⟨false, 25423446292239748⟩), (true, ⟨false, 25421178950576259⟩), (true, ⟨false, 25420045279744515⟩), (true, ⟨false, 25419478444328643⟩), (true, ⟨false, 25419195026620707⟩), (false, ⟨false, 11622538100577409⟩), (false, ⟨false, 11618307410880995⟩), (false, ⟨false, 11616192066032788⟩), (false, ⟨false, 11615134393608684⟩), (false, ⟨false, 11614605557396632⟩), (false, ⟨false, 11614341139290606⟩), (true, ⟨false, 25410690281181780⟩), (true, ⟨false, 25408564094822048⟩), (true, ⟨false, 25407501001642182⟩), (true, ⟨false, 25406969455052249⟩), (true, ⟨false, 25406703681757283⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 16835127248220666⟩), (false, ⟨false, 15263331165587577⟩), (false, ⟨false, 14870382144929305⟩), (false, ⟨false, 14858102488033734⟩), (true, ⟨false, 30617771940970496⟩), (true, ⟨false, 29045975858337407⟩), (true, ⟨false, 28653026837679135⟩), (true, ⟨false, 28456552327349999⟩), (true, ⟨false, 28358315072185431⟩), (true, ⟨false, 28309196444603147⟩), (true, ⟨false, 28284637130812005⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 16906543006863906⟩), (false, ⟨false, 15359611057500718⟩), (false, ⟨false, 14586145082819124⟩), (false, ⟨false, 14392778589148725⟩), (false, ⟨false, 14380693183294325⟩), (false, ⟨false, 14377671831830725⟩), (true, ⟨false, 30058038260372362⟩), (true, ⟨false, 28511106311009174⟩), (true, ⟨false, 27737640336327580⟩), (true, ⟨false, 27350907348986783⟩), (true, ⟨false, 27254224102151583⟩), (true, ⟨false, 27230053290442783⟩), (true, ⟨false, 27227031938979183⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15394304], [0, 0, 0, 13310343], [0, 0, 0, 11226381], [0, 0, 0, 9142419], [0, 0, 0, 7369805]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))) .leafJointInward)) .leafJointInward))

private theorem ok_b0_p44_83 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_83 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_84 : SlimCountTreeJ := .split 2 t_b0_p44_82 t_b0_p44_83

private theorem ok_b0_p44_84 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_84 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_82 ok_b0_p44_83

private def t_b0_p44_85 : SlimCountTreeJ := .split 1 t_b0_p44_79 t_b0_p44_84

private theorem ok_b0_p44_85 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨4843, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_85 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_79 ok_b0_p44_84

private def t_b0_p44_86 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8789021], [0, 0, 0, 10006653], [0, 0, 0, 11594571], [0, 0, 0, 13182490], [0, 0, 0, 14770408]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p44_86 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_13 spec_b0_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_86 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_87 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8787254], [0, 0, 0, 9938533], [0, 0, 0, 11532259], [0, 0, 0, 13125984], [0, 0, 0, 14719709]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p44_87 :
    checkJointSubtreeFast sqN_b0_p44 pc_b0_p44_14 spec_b0_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_87 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_88 : SlimCountTreeJ := .split 0 t_b0_p44_86 t_b0_p44_87

private theorem ok_b0_p44_88 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_88 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p44_13_eq pc_b0_p44_14_eq ok_b0_p44_86 ok_b0_p44_87

private def t_b0_p44_89 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6445491], [0, 0, 0, 8344740], [0, 0, 0, 10587092], [0, 0, 0, 12829445], [0, 0, 0, 15071798]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6441717], [0, 0, 0, 8301252], [0, 0, 0, 10551805], [0, 0, 0, 12802358], [0, 0, 0, 15052911]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩))))

private theorem ok_b0_p44_89 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 160000⟩, lamU := ⟨9686, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_89 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_90 : SlimCountTreeJ := .split 1 t_b0_p44_88 t_b0_p44_89

private theorem ok_b0_p44_90 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨4843, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_90 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 160000⟩, lamU := ⟨4843, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 160000⟩, lamU := ⟨9686, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_88 ok_b0_p44_89

private def t_b0_p44_91 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p44_91 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨4843, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_91 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_92 : SlimCountTreeJ := .split 3 t_b0_p44_90 t_b0_p44_91

private theorem ok_b0_p44_92 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨4843, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_92 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨4843, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨4843, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_90 ok_b0_p44_91

private def t_b0_p44_93 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4915802], [0, 0, 0, 6240147], [0, 0, 0, 7868151], [0, 0, 0, 9496156], [0, 0, 0, 11124160]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4910179], [0, 0, 0, 6209188], [0, 0, 0, 7843146], [0, 0, 0, 9477104], [0, 0, 0, 11111061]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2953846], [0, 0, 0, 3622862], [0, 0, 0, 4541329], [0, 0, 0, 5459797], [0, 0, 0, 6378265]⟩) (.active ⟨[0, 0, 0, 216449], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2949150], [0, 0, 0, 3605743], [0, 0, 0, 4527569], [0, 0, 0, 5449396], [0, 0, 0, 6371222]⟩) (.active ⟨[0, 0, 0, 211403], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_b0_p44_93 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_93 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_94 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6892086], [0, 0, 0, 9132501], [0, 0, 0, 11372916], [0, 0, 0, 13613331], [0, 0, 0, 15853747]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_b0_p44_94 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_94 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_95 : SlimCountTreeJ := .split 2 t_b0_p44_93 t_b0_p44_94

private theorem ok_b0_p44_95 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_95 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_93 ok_b0_p44_94

private def t_b0_p44_96 : SlimCountTreeJ := .split 1 t_b0_p44_92 t_b0_p44_95

private theorem ok_b0_p44_96 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_96 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨4843, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 80000⟩, lamU := ⟨9686, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_92 ok_b0_p44_95

private def t_b0_p44_97 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p44_97 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_97 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_98 : SlimCountTreeJ := .split 3 t_b0_p44_96 t_b0_p44_97

private theorem ok_b0_p44_98 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_98 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_96 ok_b0_p44_97

private def t_b0_p44_99 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 39548363971128056⟩), (false, ⟨false, 35596096362096503⟩), (false, ⟨false, 33619962557580726⟩), (false, ⟨false, 33125929106451782⟩), (false, ⟨false, 32878912380887310⟩), (false, ⟨false, 32848035290191751⟩), (false, ⟨false, 32832596744843971⟩), (false, ⟨false, 32828737108507026⟩), (true, ⟨false, 7904535218063106⟩), (true, ⟨false, 3952267609031553⟩), (true, ⟨false, 1976133804515776⟩), (true, ⟨false, 988066902257888⟩), (true, ⟨false, 864558539475652⟩), (true, ⟨false, 833681448780093⟩), (true, ⟨false, 825962176106203⟩)], [(false, ⟨false, 32236282930785988⟩), (false, ⟨false, 32088169386355728⟩), (false, ⟨false, 32014112614140598⟩), (false, ⟨false, 31977084228033033⟩), (false, ⟨false, 31958570034979251⟩), (false, ⟨false, 31949312938452360⟩), (false, ⟨false, 31944684390188914⟩), (false, ⟨false, 31942370116057191⟩), (false, ⟨false, 31941212978991330⟩), (false, ⟨false, 31940634410458399⟩), (false, ⟨false, 31940345126191934⟩), (true, ⟨false, 412981088053101⟩), (true, ⟨false, 206490544026550⟩), (true, ⟨false, 203264129276135⟩), (true, ⟨false, 202457525588531⟩), (true, ⟨false, 202054223744729⟩), (false, ⟨false, 31866216032910188⟩), (false, ⟨false, 31829151486269315⟩), (false, ⟨false, 31819885349609096⟩), (false, ⟨false, 31815252281278987⟩), (false, ⟨false, 31812935747113932⟩), (false, ⟨false, 31811777480031405⟩), (false, ⟨false, 31811198346490141⟩), (false, ⟨false, 31810908779719509⟩), (false, ⟨false, 31810763996334193⟩), (false, ⟨false, 31810691604641535⟩), (true, ⟨false, 176797445776637⟩), (true, ⟨false, 164169056792591⟩), (true, ⟨false, 161011959546579⟩), (true, ⟨false, 160222685235076⟩), (true, ⟨false, 159828048079324⟩), (true, ⟨false, 159630729501448⟩), (true, ⟨false, 159532070212510⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 28191745609674364⟩), (false, ⟨false, 24643815722525499⟩), (false, ⟨false, 23756833250738282⟩), (false, ⟨false, 23535087632791478⟩), (false, ⟨false, 23424214823818076⟩), (false, ⟨false, 23410355722696400⟩), (true, ⟨false, 19261153579516799⟩), (true, ⟨false, 15713223692367934⟩), (true, ⟨false, 14826241220580717⟩), (true, ⟨false, 14382749984687109⟩), (true, ⟨false, 14161004366740305⟩), (true, ⟨false, 14105567962253604⟩), (true, ⟨false, 14091708861131928⟩)], [(false, ⟨false, 23265701354738914⟩), (false, ⟨false, 23193374170760171⟩), (false, ⟨false, 23157210578770800⟩), (false, ⟨false, 23139128782776114⟩), (false, ⟨false, 23130087884778771⟩), (false, ⟨false, 23125567435780100⟩), (false, ⟨false, 23123307211280764⟩), (false, ⟨false, 23122177099031096⟩), (false, ⟨false, 23121612042906262⟩), (false, ⟨false, 23058308098920961⟩), (false, ⟨false, 23042482112924635⟩), (false, ⟨false, 23034569119926472⟩), (false, ⟨false, 23030612623427391⟩), (false, ⟨false, 23028634375177850⟩), (false, ⟨false, 23027645251053080⟩), (false, ⟨false, 23027150688990695⟩), (true, ⟨false, 14076658743507608⟩), (true, ⟨false, 14074777478804568⟩), (true, ⟨false, 14074307162628808⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 28477687188276837⟩), (false, ⟨false, 24957658803549575⟩), (false, ⟨false, 23197644611185944⟩), (false, ⟨false, 22977642837140490⟩), (false, ⟨false, 22867641950117763⟩), (false, ⟨false, 22812641506606399⟩), (false, ⟨false, 22798891395728558⟩), (false, ⟨false, 22795453868009097⟩), (true, ⟨false, 18975212000914325⟩), (true, ⟨false, 15455183616187063⟩), (true, ⟨false, 13695169423823432⟩), (true, ⟨false, 13255165875732524⟩), (true, ⟨false, 13145164988709797⟩), (true, ⟨false, 13090164545198433⟩), (true, ⟨false, 13076414434320592⟩), (true, ⟨false, 13072976906601131⟩)], [(false, ⟨false, 22455998005712401⟩), (false, ⟨false, 22371134040138227⟩), (false, ⟨false, 22328702057351140⟩), (false, ⟨false, 22307486065957596⟩), (false, ⟨false, 22296878070260824⟩), (false, ⟨false, 22291574072412438⟩), (false, ⟨false, 22288922073488245⟩), (false, ⟨false, 22287596074026149⟩), (false, ⟨false, 22286933074295101⟩), (false, ⟨false, 22286601574429577⟩), (true, ⟨false, 12788521487815798⟩), (true, ⟨false, 12717407633119465⟩), (true, ⟨false, 12699629169445381⟩), (true, ⟨false, 12690739937608339⟩), (true, ⟨false, 12686295321689818⟩), (true, ⟨false, 12685184167710188⟩), (true, ⟨false, 12684628590720373⟩), (true, ⟨false, 12684350802225465⟩), (false, ⟨false, 22233540877204123⟩), (false, ⟨false, 22207010528591396⟩), (false, ⟨false, 22193745354285032⟩), (false, ⟨false, 22187112767131850⟩), (false, ⟨false, 22183796473555259⟩), (false, ⟨false, 22182138326766964⟩), (false, ⟨false, 22181309253372816⟩), (false, ⟨false, 22180894716675742⟩), (false, ⟨false, 22180687448327205⟩), (true, ⟨false, 12660938440639038⟩), (true, ⟨false, 12655085350242431⟩), (true, ⟨false, 12652158805044127⟩), (true, ⟨false, 12650695532444975⟩), (true, ⟨false, 12649963896145399⟩), (true, ⟨false, 12649598077995611⟩), (true, ⟨false, 12649415168920717⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 28454521980432489⟩), (false, ⟨false, 24946076199627401⟩), (false, ⟨false, 23191853309224857⟩), (false, ⟨false, 22753297586624221⟩), (false, ⟨false, 22739592720292951⟩), (true, ⟨false, 18952046793069977⟩), (true, ⟨false, 15443601012264889⟩), (true, ⟨false, 13689378121862345⟩), (true, ⟨false, 13250822399261709⟩), (true, ⟨false, 13031544537961391⟩), (true, ⟨false, 13024692104795756⟩)], [(false, ⟨false, 22414102144925291⟩), (false, ⟨false, 22251356857241461⟩), (false, ⟨false, 22210670535320503⟩), (false, ⟨false, 22190327374360024⟩), (false, ⟨false, 22180155793879785⟩), (false, ⟨false, 22175070003639665⟩), (false, ⟨false, 22172527108519605⟩), (false, ⟨false, 22171255660959575⟩), (false, ⟨false, 22170619937179560⟩), (false, ⟨false, 22170302075289553⟩), (true, ⟨false, 12752307886461767⟩), (true, ⟨false, 12684211831878269⟩), (true, ⟨false, 12650163804586520⟩), (true, ⟨false, 12633139790940646⟩), (true, ⟨false, 12624627784117709⟩), (true, ⟨false, 12620371780706240⟩), (true, ⟨false, 12618243779000506⟩), (true, ⟨false, 12617179778147639⟩), (true, ⟨false, 12616647777721205⟩), (true, ⟨false, 12616381777507988⟩), (false, ⟨false, 22124510096760350⟩), (false, ⟨false, 22101614107495749⟩), (false, ⟨false, 22090166112863448⟩), (false, ⟨false, 22087304114205373⟩), (false, ⟨false, 22085873114876335⟩), (false, ⟨false, 22085157615211816⟩), (false, ⟨false, 22084799865379557⟩), (false, ⟨false, 22084620990463427⟩), (true, ⟨false, 12595093447943982⟩), (true, ⟨false, 12584449283161979⟩), (true, ⟨false, 12579127200770977⟩), (true, ⟨false, 12576466159575476⟩), (true, ⟨false, 12575135638977726⟩), (true, ⟨false, 12574470378678851⟩), (true, ⟨false, 12574137748529413⟩), (true, ⟨false, 12573971433454694⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p44_99 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_99 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_100 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)

private theorem ok_b0_p44_100 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_100 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_101 : SlimCountTreeJ := .split 3 t_b0_p44_99 t_b0_p44_100

private theorem ok_b0_p44_101 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_101 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_99 ok_b0_p44_100

private def t_b0_p44_102 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 16835127248220666⟩), (false, ⟨false, 15263331165587577⟩), (false, ⟨false, 14870382144929305⟩), (false, ⟨false, 14858102488033734⟩), (true, ⟨false, 30617771940970496⟩), (true, ⟨false, 29045975858337407⟩), (true, ⟨false, 28653026837679135⟩), (true, ⟨false, 28456552327349999⟩), (true, ⟨false, 28358315072185431⟩), (true, ⟨false, 28309196444603147⟩), (true, ⟨false, 28284637130812005⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 17150701967841353⟩), (false, ⟨false, 15542730278233803⟩), (false, ⟨false, 15140737355831915⟩), (false, ⟨false, 14939740894630971⟩), (false, ⟨false, 14914616336980853⟩), (false, ⟨false, 14908335197568323⟩), (false, ⟨false, 14905194627862058⟩), (true, ⟨false, 30302197221349809⟩), (true, ⟨false, 28694225531742259⟩), (true, ⟨false, 27890239686938484⟩), (true, ⟨false, 27789741456338012⟩), (true, ⟨false, 27739492341037776⟩), (true, ⟨false, 27736351771331511⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)))) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 15851118221872113⟩), (false, ⟨false, 13199530569780213⟩), (false, ⟨false, 12868082113268725⟩), (false, ⟨false, 12702357885012981⟩), (false, ⟨false, 12692000120746997⟩), (true, ⟨false, 29633762914621943⟩), (true, ⟨false, 26982175262530043⟩), (true, ⟨false, 26319278349507068⟩), (true, ⟨false, 26236416235379196⟩), (true, ⟨false, 26231237353246204⟩)], [(false, ⟨false, 12624998333151413⟩), (false, ⟨false, 12591497439353621⟩), (false, ⟨false, 12574746992454725⟩), (false, ⟨false, 12572653186592363⟩), (false, ⟨false, 12571606283661182⟩), (false, ⟨false, 12571082832195591⟩), (false, ⟨false, 12570094970909210⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 17127536759997005⟩), (false, ⟨false, 15525356372350542⟩), (false, ⟨false, 15124811275438926⟩), (false, ⟨false, 14924538726983118⟩), (false, ⟨false, 14874470589869166⟩), (false, ⟨false, 14861953555590678⟩), (false, ⟨false, 14855695038451434⟩), (true, ⟨false, 30279032013505461⟩), (true, ⟨false, 28676851625858998⟩), (true, ⟨false, 27875761432035766⟩), (true, ⟨false, 27775625157807862⟩), (true, ⟨false, 27725557020693910⟩), (true, ⟨false, 27700522952136934⟩), (true, ⟨false, 27688005917858446⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p44_102 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_102 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_103 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)

private theorem ok_b0_p44_103 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_103 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_104 : SlimCountTreeJ := .split 3 t_b0_p44_102 t_b0_p44_103

private theorem ok_b0_p44_104 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_104 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_102 ok_b0_p44_103

private def t_b0_p44_105 : SlimCountTreeJ := .split 2 t_b0_p44_101 t_b0_p44_104

private theorem ok_b0_p44_105 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_105 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_101 ok_b0_p44_104

private def t_b0_p44_106 : SlimCountTreeJ := .split 1 t_b0_p44_98 t_b0_p44_105

private theorem ok_b0_p44_106 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨4843, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_106 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_98 ok_b0_p44_105

private def t_b0_p44_107 : SlimCountTreeJ := .split 3 t_b0_p44_85 t_b0_p44_106

private theorem ok_b0_p44_107 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      spec_b0_p44.rootBoxShift t_b0_p44_107 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨4843, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨4843, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_85 ok_b0_p44_106

private def t_b0_p44_108 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 25240265], [0, 0, 0, 23614064], [0, 0, 0, 21987862], [0, 0, 0, 20361660], [0, 0, 0, 18735459]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 11048391090394206⟩), (false, ⟨false, 9206992575328505⟩), (false, ⟨false, 8746642946562079⟩), (false, ⟨false, 8689099242966275⟩), (false, ⟨false, 8660327391168373⟩), (false, ⟨false, 8645941465269422⟩), (true, ⟨false, 38012484558371771⟩), (true, ⟨false, 37091785300838920⟩), (true, ⟨false, 36976697893647313⟩), (true, ⟨false, 36919154190051510⟩), (true, ⟨false, 36904768264152559⟩), (true, ⟨false, 36901171782677821⟩)], [(true, ⟨false, 36823538358344225⟩), (true, ⟨false, 36784721646177427⟩), (true, ⟨false, 36765313290094028⟩), (true, ⟨false, 36755609112052328⟩), (true, ⟨false, 36750757023031478⟩), (true, ⟨false, 36748330978521053⟩)], .fast⟩, [], [4], 2, true⟩))))))))

private theorem ok_b0_p44_108 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_108 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_109 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.ownSingle 7)⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p44_109 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_109 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_110 : SlimCountTreeJ := .split 3 t_b0_p44_108 t_b0_p44_109

private theorem ok_b0_p44_110 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_110 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_108 ok_b0_p44_109

private def t_b0_p44_111 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 3 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.ownSingle 9)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_b0_p44_111 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_111 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_112 : SlimCountTreeJ := .split 1 t_b0_p44_110 t_b0_p44_111

private theorem ok_b0_p44_112 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨4843, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_112 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨4843, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨4843, 40000⟩, lamU := ⟨9686, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_110 ok_b0_p44_111

private def t_b0_p44_113 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 12743452201389262⟩), (false, ⟨false, 12318670461342953⟩), (false, ⟨false, 12106279591319799⟩), (false, ⟨false, 12000084156308222⟩), (false, ⟨false, 11973535297555327⟩), (false, ⟨false, 11966898082867103⟩), (true, ⟨false, 12743452201389262⟩), (true, ⟨false, 12318670461342953⟩), (true, ⟨false, 12106279591319799⟩), (true, ⟨false, 12000084156308222⟩), (true, ⟨false, 11973535297555327⟩), (true, ⟨false, 11966898082867103⟩)], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_b0_p44_113 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨4843, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ } t_b0_p44_113 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_114 : SlimCountTreeJ := .split 3 t_b0_p44_112 t_b0_p44_113

private theorem ok_b0_p44_114 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 7
      spec_b0_p44.rootBoxShift t_b0_p44_114 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨4843, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨4843, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨41159, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_112 ok_b0_p44_113

private def t_b0_p44_115 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_115 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 8
      spec_b0_p44.rootBoxShift t_b0_p44_115 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_116 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_116 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 9
      spec_b0_p44.rootBoxShift t_b0_p44_116 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_117 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_117 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 10
      spec_b0_p44.rootBoxShift t_b0_p44_117 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_118 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_118 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 11
      spec_b0_p44.rootBoxShift t_b0_p44_118 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_119 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_119 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 12
      spec_b0_p44.rootBoxShift t_b0_p44_119 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_120 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_120 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 13
      spec_b0_p44.rootBoxShift t_b0_p44_120 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_121 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_121 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 14
      spec_b0_p44.rootBoxShift t_b0_p44_121 = true := by
  prawitz_kernel_rfl

private def roots_b0_p44 : List SlimCountTreeJ :=
  [t_b0_p44_1, t_b0_p44_2, t_b0_p44_3, t_b0_p44_4, t_b0_p44_5, t_b0_p44_6, t_b0_p44_107, t_b0_p44_114, t_b0_p44_115, t_b0_p44_116, t_b0_p44_117, t_b0_p44_118, t_b0_p44_119, t_b0_p44_120, t_b0_p44_121]

private theorem roots_b0_p44_ok :
    checkJointCountForestFast spec_b0_p44 roots_b0_p44 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p44_eq rc0_b0_p44_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p44_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p44_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p44_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p44_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p44_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p44_6
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p44_107
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p44_114
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p44_115
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p44_116
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p44_117
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p44_118
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p44_119
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p44_120
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_b0_p44_121
    (by decide))))))))))))))))

theorem b0_p44_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p44 P H) :
    Real.sqrt (spec_b0_p44.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p44.n H - gaussianCDF (H / Real.sqrt (spec_b0_p44.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p44_ok

end BerryEsseen.Data.Finite12To14.N14

end
