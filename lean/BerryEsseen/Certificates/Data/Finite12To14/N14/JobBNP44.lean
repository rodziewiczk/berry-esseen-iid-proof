module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p44 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨44, 100⟩, pU := ⟨45, 100⟩,
    lamMax := ⟨75783, 250000⟩, d0 := ⟨51853, 500000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨573463, 500000⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨21, 10⟩,
    outer0 := ⟨106783, 250000⟩, outer1 := ⟨521163, 1000000⟩,
    hMinus := ⟨167013, 100000⟩, hPlus := ⟨1527983, 1000000⟩,
    dCap := ⟨919013, 1000000⟩,
    bCharge := ⟨1027, 100000⟩, gCharge := ⟨4381341, 500000⟩, hCharge := ⟨59957, 20000⟩,
    gapA := ⟨660769, 1000000⟩, gapB := ⟨437249, 500000⟩,
    quads := [
    { a := ⟨false, 720173, 1000000⟩, fPlus := ⟨false, 41389, 125000⟩, fMinus := ⟨false, 467271, 1000000⟩, qBudget := ⟨525159, 1000000⟩ },
    { a := ⟨false, 380559, 500000⟩, fPlus := ⟨false, 41389, 125000⟩, fMinus := ⟨false, 467271, 1000000⟩, qBudget := ⟨36381, 62500⟩ },
    { a := ⟨false, 720419, 1000000⟩, fPlus := ⟨false, 331083, 1000000⟩, fMinus := ⟨false, 233703, 500000⟩, qBudget := ⟨525423, 1000000⟩ },
    { a := ⟨false, 190347, 250000⟩, fPlus := ⟨false, 331083, 1000000⟩, fMinus := ⟨false, 233703, 500000⟩, qBudget := ⟨582371, 1000000⟩ },
    { a := ⟨false, 32097, 50000⟩, fPlus := ⟨false, 330409, 1000000⟩, fMinus := ⟨false, 117623, 250000⟩, qBudget := ⟨531429, 1000000⟩ },
    { a := ⟨false, 679867, 1000000⟩, fPlus := ⟨false, 330409, 1000000⟩, fMinus := ⟨false, 117623, 250000⟩, qBudget := ⟨588633, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 46391, 1000000⟩, ⟨false, 162887, 1000000⟩)),
    useAlloc := false }

private def sqN_bn_p44 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_bn_p44_eq :
    sqN_bn_p44 = sqrtCheckedF (DInterval.ofNat spec_bn_p44.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p44 : ProbSlabCache :=
  { n := 14, pL := ⟨44, 100⟩, pU := ⟨45, 100⟩,
    massTbl := [(⟨false, 267225188909295⟩, ⟨false, 343899954154268⟩), (⟨false, 3060943072961004⟩, ⟨false, 3782899495696958⟩), (⟨false, 16278651797110885⟩, ⟨false, 19319808138738016⟩), (⟨false, 53275587699635392⟩, ⟨false, 60719397007462284⟩), (⟨false, 119870072324180178⟩, ⟨false, 131197268533981650⟩), (⟨false, 196151027439567200⟩, ⟨false, 206167136267684592⟩), (⟨false, 240730806403103016⟩, ⟨false, 242982696315487128⟩), (⟨false, 218188543630230888⟩, ⟨false, 225098935857451656⟩), (⟨false, 150004623745781805⟩, ⟨false, 161150374534311162⟩), (⟨false, 78573850533504326⟩, ⟨false, 87900204291443544⟩), (⟨false, 30868298423876914⟩, ⟨false, 35959174482863632⟩), (⟨false, 8819513835393352⟩, ⟨false, 10698597366802436⟩), (⟨false, 1732404503380824⟩, ⟨false, 2188349461391366⟩), (⟨false, 209411533375702⟩, ⟨false, 275456575559760⟩), (⟨false, 11752688097616⟩, ⟨false, 16098111558687⟩)],
    cumHiTbl := [⟨false, 343899954154268⟩, ⟨false, 4126799449851226⟩, ⟨false, 23446607588589242⟩, ⟨false, 84166004596051526⟩, ⟨false, 215363273130033176⟩, ⟨false, 421530409397717768⟩, ⟨false, 664513105713204896⟩, ⟨false, 882701649343439216⟩, ⟨false, 1032706273089224024⟩, ⟨false, 1111280123622730352⟩, ⟨false, 1142148422046608267⟩, ⟨false, 1150967935882001983⟩, ⟨false, 1152700340385382898⟩, ⟨false, 1152909751918758614⟩, ⟨false, 1152921504606856231⟩],
    cdfMidTbl := [⟨⟨false, 303320318648625⟩, ⟨false, 303320318648626⟩⟩, ⟨⟨false, 3708159210866521⟩, ⟨false, 3708159210866536⟩⟩, ⟨⟨false, 21453197941930074⟩, ⟨false, 21453197941930180⟩⟩, ⟨⟨false, 78365214052367926⟩, ⟨false, 78365214052368396⟩⟩, ⟨⟨false, 203853645971554262⟩, ⟨false, 203853645971555733⟩⟩, ⟨⟨false, 405087347607727468⟩, ⟨false, 405087347607730941⟩⟩, ⟨⟨false, 647111664440420863⟩, ⟨false, 647111664440427339⟩⟩, ⟨⟨false, 868889416801909615⟩, ⟨false, 868889416801919523⟩⟩, ⟨⟨false, 1024483493064530611⟩, ⟨false, 1024483493064543522⟩⟩, ⟨⟨false, 1107653900195902171⟩, ⟨false, 1107653900195917084⟩⟩, ⟨⟨false, 1140996991343163066⟩, ⟨false, 1140996991343178980⟩⟩, ⟨⟨false, 1150718646092077902⟩, ⟨false, 1150718646092094180⟩⟩, ⟨⟨false, 1152667356165621590⟩, ⟨false, 1152667356165637959⟩⟩, ⟨⟨false, 1152907737588414920⟩, ⟨false, 1152907737588431317⟩⟩, ⟨⟨false, 1152921504606837447⟩, ⟨false, 1152921504606853845⟩⟩] }

private theorem rc0_bn_p44_eq :
    rc0_bn_p44 = buildProbSlabCache spec_bn_p44.n
      spec_bn_p44.rootBoxShift.pL spec_bn_p44.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p44_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_1 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 0
      spec_bn_p44.rootBoxShift t_bn_p44_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_2 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 1
      spec_bn_p44.rootBoxShift t_bn_p44_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_3 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 2
      spec_bn_p44.rootBoxShift t_bn_p44_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_4 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 3
      spec_bn_p44.rootBoxShift t_bn_p44_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_5 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 4
      spec_bn_p44.rootBoxShift t_bn_p44_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_6 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 .leafRhoVarEmpty (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leafRhoFloor ⟨96903661, 1000000000⟩ ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩)))) (.slim (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)))

private theorem ok_bn_p44_6 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      spec_bn_p44.rootBoxShift t_bn_p44_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_7 : SlimCountTreeJ :=
  .leafRhoVarEmpty

private theorem ok_bn_p44_7 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨75783, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_8 : SlimCountTreeJ :=
  (.split 1 .leafRhoVarEmpty (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leafRhoFloor ⟨115948298, 1000000000⟩ ⟨⟨[(false, ⟨false, 34949534165169508⟩), (false, ⟨false, 33099234761423717⟩), (false, ⟨false, 32174085059550821⟩), (false, ⟨false, 32058441346816709⟩), (false, ⟨false, 32029530418633181⟩), (true, ⟨false, 25294852059654905⟩), (true, ⟨false, 21594253252163323⟩), (true, ⟨false, 21131678401226875⟩), (true, ⟨false, 21016034688492763⟩), (true, ⟨false, 20987123760309235⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41008687609538080⟩), (false, ⟨false, 35598856635248850⟩), (false, ⟨false, 32893941148104235⟩), (false, ⟨false, 31541483404531928⟩), (false, ⟨false, 30865254532745774⟩), (false, ⟨false, 30822990228259139⟩), (false, ⟨false, 30801858076015821⟩), (false, ⟨false, 30796575037954991⟩), (true, ⟨false, 10819661948578459⟩), (true, ⟨false, 5409830974289229⟩), (true, ⟨false, 2704915487144614⟩), (true, ⟨false, 1352457743572307⟩), (true, ⟨false, 676228871786153⟩), (true, ⟨false, 507171653839614⟩), (true, ⟨false, 464907349352979⟩), (true, ⟨false, 443775197109662⟩), (true, ⟨false, 433209120988003⟩), (true, ⟨false, 427926082927174⟩)], [(false, ⟨false, 30492800349457306⟩), (false, ⟨false, 30340913005208463⟩), (false, ⟨false, 30264969333084042⟩), (false, ⟨false, 30226997497021831⟩), (false, ⟨false, 30208011578990726⟩), (false, ⟨false, 30198518619975173⟩), (false, ⟨false, 30193772140467397⟩), (false, ⟨false, 30191398900713509⟩), (false, ⟨false, 30190212280836565⟩), (false, ⟨false, 30189618970898093⟩), (false, ⟨false, 30189322315928857⟩), (false, ⟨false, 30189173988444239⟩), (true, ⟨false, 213963041463587⟩), (true, ⟨false, 106981520731793⟩), (true, ⟨false, 53490760365896⟩), (true, ⟨false, 26745380182948⟩), (true, ⟨false, 13372690091474⟩), (true, ⟨false, 6686345045737⟩), (true, ⟨false, 3343172522868⟩), (true, ⟨false, 1671586261434⟩), (true, ⟨false, 835793130717⟩), (true, ⟨false, 417896565358⟩), (true, ⟨false, 208948282679⟩), (true, ⟨false, 104474141339⟩), (false, ⟨false, 30189099824701930⟩), (false, ⟨false, 30189062742830775⟩), (false, ⟨false, 30189044201895198⟩), (false, ⟨false, 30189034931427409⟩), (false, ⟨false, 30189030296193515⟩), (false, ⟨false, 30189027978576568⟩), (false, ⟨false, 30189026819768094⟩), (false, ⟨false, 30189026240363857⟩), (false, ⟨false, 30189025950661739⟩), (false, ⟨false, 30189025805810680⟩), (false, ⟨false, 30189025733385150⟩), (false, ⟨false, 30189025697172385⟩), (true, ⟨false, 52237070669⟩), (true, ⟨false, 26118535334⟩), (true, ⟨false, 13059267667⟩), (true, ⟨false, 6529633833⟩), (true, ⟨false, 3264816916⟩), (true, ⟨false, 1632408458⟩), (true, ⟨false, 816204229⟩), (true, ⟨false, 408102114⟩), (true, ⟨false, 204051057⟩), (true, ⟨false, 102025528⟩), (true, ⟨false, 51012764⟩), (true, ⟨false, 25506382⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 30950809614394547⟩), (false, ⟨false, 25538413360850479⟩), (false, ⟨false, 24185314297464462⟩), (false, ⟨false, 23847039531617957⟩), (false, ⟨false, 23804755185887144⟩), (false, ⟨false, 23794184099454440⟩), (true, ⟨false, 20877539943721991⟩), (true, ⟨false, 15465143690177923⟩), (true, ⟨false, 14112044626791906⟩), (true, ⟨false, 13435495095098897⟩), (true, ⟨false, 13266357712175645⟩), (true, ⟨false, 13255786625742941⟩), (true, ⟨false, 13250501082526589⟩)], [(false, ⟨false, 23679553880949814⟩), (false, ⟨false, 23622238771697501⟩), (false, ⟨false, 23593581217071344⟩), (false, ⟨false, 23579252439758266⟩), (false, ⟨false, 23572088051101727⟩), (false, ⟨false, 23568505856773457⟩), (false, ⟨false, 23566714759609322⟩), (false, ⟨false, 23565819211027255⟩), (false, ⟨false, 23538945757091935⟩), (false, ⟨false, 23532227393608105⟩), (false, ⟨false, 23528868211866190⟩), (false, ⟨false, 23527188620995232⟩), (false, ⟨false, 23526348825559753⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p44_8 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_9 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 20594082807454628⟩), (false, ⟨false, 16058054390678144⟩), (false, ⟨false, 13790040182289902⟩), (false, ⟨false, 13754602460283835⟩), (false, ⟨false, 13736883599280802⟩), (false, ⟨false, 13728024168779285⟩), (false, ⟨false, 13723594453528527⟩), (true, ⟨false, 33074345299529543⟩), (true, ⟨false, 28538316882753059⟩), (true, ⟨false, 26270302674364817⟩), (true, ⟨false, 26128551786340551⟩), (true, ⟨false, 26057676342328418⟩), (true, ⟨false, 26022238620322352⟩), (true, ⟨false, 26013379189820835⟩), (true, ⟨false, 26008949474570077⟩)], [(false, ⟨false, 13448398393575168⟩), (false, ⟨false, 13379599378586828⟩), (false, ⟨false, 13345199871092658⟩), (false, ⟨false, 13328000117345573⟩), (false, ⟨false, 13319400240472031⟩), (false, ⟨false, 13315100302035260⟩), (false, ⟨false, 13314025317426067⟩), (false, ⟨false, 13313487825121470⟩), (true, ⟨false, 25883533161532983⟩), (true, ⟨false, 25820825005014436⟩), (true, ⟨false, 25789470926755162⟩), (true, ⟨false, 25781632407190343⟩), (true, ⟨false, 25777713147407934⟩), (true, ⟨false, 25775753517516729⟩), (true, ⟨false, 25774773702571127⟩), (true, ⟨false, 25774283795098326⟩), (false, ⟨false, 13285496233696160⟩), (false, ⟨false, 13271500437983505⟩), (false, ⟨false, 13264502540127177⟩), (false, ⟨false, 13261003591199013⟩), (false, ⟨false, 13259254116734931⟩), (false, ⟨false, 13258816748118910⟩), (true, ⟨false, 25760440081589562⟩), (true, ⟨false, 25756979153212371⟩), (true, ⟨false, 25756113921118073⟩), (true, ⟨false, 25755681305070924⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 8832497704009655⟩), (false, ⟨false, 6624373278007241⟩), (false, ⟨false, 6072342171506637⟩), (false, ⟨false, 5796326618256335⟩), (false, ⟨false, 5658318841631184⟩), (false, ⟨false, 5623816897474896⟩), (false, ⟨false, 5606565925396752⟩), (false, ⟨false, 5597940439357680⟩), (true, ⟨false, 44835930402974517⟩), (true, ⟨false, 43731868189973310⟩), (true, ⟨false, 43179837083472706⟩), (true, ⟨false, 42903821530222404⟩), (true, ⟨false, 42834817641909828⟩), (true, ⟨false, 42830504898890292⟩)], [(true, ⟨false, 42403812886394952⟩), (true, ⟨false, 42350476384833034⟩), (true, ⟨false, 42323808134052075⟩), (true, ⟨false, 42310474008661596⟩), (true, ⟨false, 42303806945966356⟩), (true, ⟨false, 42300473414618736⟩), (true, ⟨false, 42298806648944926⟩), (true, ⟨false, 42286510996698871⟩), (true, ⟨false, 42283437083637357⟩), (true, ⟨false, 42281900127106600⟩)], (.ownSingle 4)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 20892931619251011⟩), (false, ⟨false, 18185450852851558⟩), (false, ⟨false, 17508580661251695⟩), (false, ⟨false, 17170145565451763⟩), (false, ⟨false, 17127841178476771⟩), (true, ⟨false, 30935417938865528⟩), (true, ⟨false, 28227937172466075⟩), (true, ⟨false, 27551066980866212⟩), (true, ⟨false, 27212631885066280⟩), (true, ⟨false, 27043414337166314⟩), (true, ⟨false, 27001109950191322⟩), (true, ⟨false, 26990533853447574⟩)], [], .fast⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 10660609116877283⟩), (false, ⟨false, 9328032977267622⟩), (false, ⟨false, 8994888942365207⟩), (false, ⟨false, 8828316924913999⟩), (false, ⟨false, 8745030916188395⟩), (false, ⟨false, 8724209414006994⟩), (false, ⟨false, 8713798662916293⟩), (false, ⟨false, 8708593287370943⟩), (true, ⟨false, 40982926911318508⟩), (true, ⟨false, 40816354893867300⟩), (true, ⟨false, 40733068885141696⟩), (true, ⟨false, 40712247382960295⟩), (true, ⟨false, 40701836631869594⟩)], [(true, ⟨false, 40539656650034775⟩), (true, ⟨false, 40458566659117366⟩), (true, ⟨false, 40418021663658661⟩), (true, ⟨false, 40412953539226323⟩), (true, ⟨false, 40410419477010154⟩)], (.ownSingle 5)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))))

private theorem ok_bn_p44_9 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_10 : SlimCountTreeJ := .split 2 t_bn_p44_8 t_bn_p44_9

private theorem ok_bn_p44_10 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_8 ok_bn_p44_9

private def t_bn_p44_11 : SlimCountTreeJ :=
  (.split 1 .leafRhoVarEmpty (.split 3 (.split 0 (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.leafRhoFloor ⟨121667799, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 0 (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩))) (.leafRhoFloor ⟨121667799, 1000000000⟩ ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p44_11 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_12 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))) (.leafRhoFloor ⟨102786203, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.leafRhoFloor ⟨96903661, 1000000000⟩ ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p44_12 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 2000000⟩, lamU := ⟨227349, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_12 = true := by
  prawitz_kernel_rfl

private def pc_bn_p44_13 : ProbSlabCache :=
  { n := 14, pL := ⟨88, 200⟩, pU := ⟨89, 200⟩,
    massTbl := [(⟨false, 303320318648625⟩, ⟨false, 343899954154268⟩), (⟨false, 3404838892217896⟩, ⟨false, 3782899495696958⟩), (⟨false, 17745038731063553⟩, ⟨false, 19319808138738016⟩), (⟨false, 56912016110437852⟩, ⟨false, 60719397007462284⟩), (⟨false, 125488431919186336⟩, ⟨false, 131197268533981650⟩), (⟨false, 201233701636173206⟩, ⟨false, 206167136267684592⟩), (⟨false, 242024316832693395⟩, ⟨false, 242982696315487128⟩), (⟨false, 218188543630230888⟩, ⟨false, 221777752361492184⟩), (⟨false, 150004623745781805⟩, ⟨false, 155594076262623999⟩), (⟨false, 78573850533504326⟩, ⟨false, 83170407131373562⟩), (⟨false, 30868298423876914⟩, ⟨false, 33343091147261896⟩), (⟨false, 8819513835393352⟩, ⟨false, 9721654748915200⟩), (⟨false, 1732404503380824⟩, ⟨false, 1948710073543779⟩), (⟨false, 209411533375702⟩, ⟨false, 240381422793358⟩), (⟨false, 11752688097616⟩, ⟨false, 13767018422528⟩)],
    cumHiTbl := [⟨false, 343899954154268⟩, ⟨false, 4126799449851226⟩, ⟨false, 23446607588589242⟩, ⟨false, 84166004596051526⟩, ⟨false, 215363273130033176⟩, ⟨false, 421530409397717768⟩, ⟨false, 664513105713204896⟩, ⟨false, 882701649343439216⟩, ⟨false, 1032706273089224024⟩, ⟨false, 1111280123622730352⟩, ⟨false, 1142148422046608267⟩, ⟨false, 1150967935882001983⟩, ⟨false, 1152700340385382898⟩, ⟨false, 1152909751918758614⟩, ⟨false, 1152921504606856231⟩],
    cdfMidTbl := [⟨⟨false, 323018907479635⟩, ⟨false, 323018907479637⟩⟩, ⟨⟨false, 3912439771760061⟩, ⟨false, 3912439771760091⟩⟩, ⟨⟨false, 22430954141063373⟩, ⟨false, 22430954141063494⟩⟩, ⟨⟨false, 81225161196968057⟩, ⟨false, 81225161196968542⟩⟩, ⟨⟨false, 209557359781997496⟩, ⟨false, 209557359781998982⟩⟩, ⟨⟨false, 413277531526841250⟩, ⟨false, 413277531526846740⟩⟩, ⟨⟨false, 655823296541443299⟩, ⟨false, 655823296541451792⟩⟩, ⟨⟨false, 875839185882042651⟩, ⟨false, 875839185882054576⟩⟩, ⟨⟨false, 1028641700956593993⟩, ⟨false, 1028641700956608921⟩⟩, ⟨⟨false, 1109496843462411673⟩, ⟨false, 1109496843462428603⟩⟩, ⟨⟨false, 1141585095084675510⟩, ⟨false, 1141585095084693441⟩⟩, ⟨⟨false, 1150846604317680994⟩, ⟨false, 1150846604317699289⟩⟩, ⟨⟨false, 1152684370163243732⟩, ⟨false, 1152684370163262118⟩⟩, ⟨⟨false, 1152908781722170672⟩, ⟨false, 1152908781722189086⟩⟩, ⟨⟨false, 1152921504606837574⟩, ⟨false, 1152921504606855989⟩⟩] }

private theorem pc_bn_p44_13_eq :
    pc_bn_p44_13 = buildProbSlabCache spec_bn_p44.n ⟨88, 200⟩ ⟨89, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p44_14 : ProbSlabCache :=
  { n := 14, pL := ⟨89, 200⟩, pU := ⟨90, 200⟩,
    massTbl := [(⟨false, 267225188909295⟩, ⟨false, 303320318648626⟩), (⟨false, 3060943072961004⟩, ⟨false, 3404838892217910⟩), (⟨false, 16278651797110885⟩, ⟨false, 17745038731063644⟩), (⟨false, 53275587699635392⟩, ⟨false, 56912016110438216⟩), (⟨false, 119870072324180178⟩, ⟨false, 125488431919187337⟩), (⟨false, 196151027439567200⟩, ⟨false, 201233701636175208⟩), (⟨false, 240730806403103016⟩, ⟨false, 242024316832696398⟩), (⟨false, 221777752361488752⟩, ⟨false, 225098935857451656⟩), (⟨false, 155594076262620996⟩, ⟨false, 161150374534311162⟩), (⟨false, 83170407131371560⟩, ⟨false, 87900204291443544⟩), (⟨false, 33343091147260895⟩, ⟨false, 35959174482863632⟩), (⟨false, 9721654748914836⟩, ⟨false, 10698597366802436⟩), (⟨false, 1948710073543688⟩, ⟨false, 2188349461391366⟩), (⟨false, 240381422793330⟩, ⟨false, 275456575559760⟩), (⟨false, 13767018422527⟩, ⟨false, 16098111558687⟩)],
    cumHiTbl := [⟨false, 303320318648626⟩, ⟨false, 3708159210866536⟩, ⟨false, 21453197941930180⟩, ⟨false, 78365214052368396⟩, ⟨false, 203853645971555733⟩, ⟨false, 405087347607730941⟩, ⟨false, 647111664440427339⟩, ⟨false, 868889416801919523⟩, ⟨false, 1024483493064543522⟩, ⟨false, 1107653900195917084⟩, ⟨false, 1140996991343178980⟩, ⟨false, 1150718646092094180⟩, ⟨false, 1152667356165637959⟩, ⟨false, 1152907737588431317⟩, ⟨false, 1152921504606853845⟩],
    cdfMidTbl := [⟨⟨false, 284742106007289⟩, ⟨false, 284742106007290⟩⟩, ⟨⟨false, 3513537208515271⟩, ⟨false, 3513537208515300⟩⟩, ⟨⟨false, 20512193777601463⟩, ⟨false, 20512193777601583⟩⟩, ⟨⟨false, 75584764381518511⟩, ⟨false, 75584764381518995⟩⟩, ⟨⟨false, 198252062480062710⟩, ⟨false, 198252062480064195⟩⟩, ⟨⟨false, 396961984286753004⟩, ⟨false, 396961984286756491⟩⟩, ⟨⟨false, 638381052183116361⟩, ⟨false, 638381052183122851⟩⟩, ⟨⟨false, 861853647676066593⟩, ⟨false, 861853647676076515⟩⟩, ⟨⟨false, 1020231001834812315⟩, ⟨false, 1020231001834828243⟩⟩, ⟨⟨false, 1105749995483124539⟩, ⟨false, 1105749995483142469⟩⟩, ⟨⟨false, 1140383253091830295⟩, ⟨false, 1140383253091849226⟩⟩, ⟨⟨false, 1150583751836311067⟩, ⟨false, 1150583751836330726⟩⟩, ⟨⟨false, 1152649237441811111⟩, ⟨false, 1152649237441830952⟩⟩, ⟨⟨false, 1152906614346360015⟩, ⟨false, 1152906614346379884⟩⟩, ⟨⟨false, 1152921504606836503⟩, ⟨false, 1152921504606856374⟩⟩] }

private theorem pc_bn_p44_14_eq :
    pc_bn_p44_14 = buildProbSlabCache spec_bn_p44.n ⟨89, 200⟩ ⟨90, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p44_15 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 26333268428296261⟩), (false, ⟨false, 24481863121496935⟩), (false, ⟨false, 24424006705659456⟩), (false, ⟨false, 24395078497740716⟩), (false, ⟨false, 24387846445761031⟩), (true, ⟨false, 38813530920371176⟩), (true, ⟨false, 36962125613571850⟩), (true, ⟨false, 36730699950221934⟩), (true, ⟨false, 36701771742303194⟩), (true, ⟨false, 36687307638343824⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 27472668072686955⟩), (false, ⟨false, 22893890060572462⟩), (false, ⟨false, 21749195557543839⟩), (false, ⟨false, 21176848306029527⟩), (false, ⟨false, 20890674680272371⟩), (false, ⟨false, 20747587867393793⟩), (false, ⟨false, 20729702015783970⟩), (false, ⟨false, 20720759089979059⟩), (true, ⟨false, 58868529716114972⟩), (true, ⟨false, 56579140710057725⟩), (true, ⟨false, 56006793458543413⟩), (true, ⟨false, 55720619832786257⟩), (true, ⟨false, 55577533019907679⟩), (true, ⟨false, 55505989613468390⟩), (true, ⟨false, 55470217910248746⟩), (true, ⟨false, 55452332058638924⟩), (true, ⟨false, 55443389132834013⟩)], [(true, ⟨false, 55437518154443044⟩)], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 12105726991076332⟩), (false, ⟨false, 10592511117191790⟩), (false, ⟨false, 10403359132956222⟩), (false, ⟨false, 10397448133448860⟩), (true, ⟨false, 54585005446604418⟩), (true, ⟨false, 51558573698835335⟩), (true, ⟨false, 50045357824950793⟩), (true, ⟨false, 49288749888008522⟩), (true, ⟨false, 48910445919537387⟩), (true, ⟨false, 48863157923478495⟩), (true, ⟨false, 48857246923971133⟩)], [(true, ⟨false, 48663015174533926⟩), (true, ⟨false, 48565899299815323⟩), (true, ⟨false, 48541620331135672⟩), (true, ⟨false, 48529480846795846⟩), (true, ⟨false, 48523411104625933⟩), (true, ⟨false, 48520376233540977⟩), (true, ⟨false, 48514470979012875⟩), (true, ⟨false, 48511518351748824⟩)], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10523324758863966⟩), (false, ⟨false, 7892493569147974⟩), (false, ⟨false, 7851386831808661⟩), (false, ⟨false, 7830833463139005⟩), (false, ⟨false, 7820556778804177⟩), (true, ⟨false, 46526757457828828⟩), (true, ⟨false, 45869049660399830⟩), (true, ⟨false, 45540195761685331⟩), (true, ⟨false, 45457982287006706⟩)], [(true, ⟨false, 45162527612380398⟩), (true, ⟨false, 45014800275067244⟩), (true, ⟨false, 44977868440738955⟩), (true, ⟨false, 44973251961447919⟩), (true, ⟨false, 44970943721802401⟩), (true, ⟨false, 44968754388056591⟩)], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p44_15 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_13 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨227349, 2000000⟩, lamU := ⟨303132, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_16 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24133613781453050⟩), (false, ⟨false, 21035254497571972⟩), (false, ⟨false, 20260664676601702⟩), (false, ⟨false, 19873369766116567⟩), (false, ⟨false, 19861266800163906⟩), (true, ⟨false, 35849847821003316⟩), (true, ⟨false, 32751488537122238⟩), (true, ⟨false, 31976898716151968⟩), (true, ⟨false, 31589603805666833⟩), (true, ⟨false, 31395956350424266⟩), (true, ⟨false, 31371750418518945⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 8767799175700572⟩), (false, ⟨false, 6575849381775429⟩), (false, ⟨false, 5479874484812857⟩), (false, ⟨false, 5445625269282776⟩), (true, ⟨false, 43952415203919079⟩), (true, ⟨false, 42856440306956507⟩), (true, ⟨false, 42308452858475221⟩), (true, ⟨false, 42034459134234578⟩), (true, ⟨false, 41897462272114257⟩), (true, ⟨false, 41863213056584176⟩), (true, ⟨false, 41858931904642916⟩)], [(true, ⟨false, 41441787162366390⟩), (true, ⟨false, 41337500976797258⟩), (true, ⟨false, 41311429430404975⟩), (true, ⟨false, 41308170487105939⟩), (true, ⟨false, 41306541015456421⟩)], .fast⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩)))))

private theorem ok_bn_p44_16 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_14 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨227349, 2000000⟩, lamU := ⟨303132, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_17 : SlimCountTreeJ := .split 0 t_bn_p44_15 t_bn_p44_16

private theorem ok_bn_p44_17 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨227349, 2000000⟩, lamU := ⟨303132, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_17 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨227349, 2000000⟩, lamU := ⟨303132, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨227349, 2000000⟩, lamU := ⟨303132, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p44_13_eq pc_bn_p44_14_eq ok_bn_p44_15 ok_bn_p44_16

private def t_bn_p44_18 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p44_18 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨227349, 2000000⟩, lamU := ⟨303132, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_18 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_19 : SlimCountTreeJ := .split 3 t_bn_p44_17 t_bn_p44_18

private theorem ok_bn_p44_19 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨227349, 2000000⟩, lamU := ⟨303132, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨227349, 2000000⟩, lamU := ⟨303132, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨227349, 2000000⟩, lamU := ⟨303132, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_17 ok_bn_p44_18

private def t_bn_p44_20 : SlimCountTreeJ := .split 1 t_bn_p44_12 t_bn_p44_19

private theorem ok_bn_p44_20 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 2000000⟩, lamU := ⟨227349, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨227349, 2000000⟩, lamU := ⟨303132, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_12 ok_bn_p44_19

private def t_bn_p44_21 : SlimCountTreeJ := .split 2 t_bn_p44_11 t_bn_p44_20

private theorem ok_bn_p44_21 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_11 ok_bn_p44_20

private def t_bn_p44_22 : SlimCountTreeJ := .split 3 t_bn_p44_10 t_bn_p44_21

private theorem ok_bn_p44_22 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_10 ok_bn_p44_21

private def t_bn_p44_23 : SlimCountTreeJ := .split 1 t_bn_p44_7 t_bn_p44_22

private theorem ok_bn_p44_23 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨75783, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨75783, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_7 ok_bn_p44_22

private def t_bn_p44_24 : SlimCountTreeJ :=
  .leafRhoVarEmpty

private theorem ok_bn_p44_24 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨75783, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_24 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_25 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.split 1 .leafRhoVarEmpty (.split 3 (.split 0 (.split 2 (.leafRhoFloor ⟨127664439, 1000000000⟩ ⟨⟨[(false, ⟨false, 51242146559509339⟩), (false, ⟨false, 48996177956530140⟩), (false, ⟨false, 47873193655040541⟩), (false, ⟨false, 47732820617354341⟩), (false, ⟨false, 47724047302498953⟩), (true, ⟨false, 17967748823833586⟩), (true, ⟨false, 13475811617875189⟩), (true, ⟨false, 11229843014895991⟩), (true, ⟨false, 11089469977209791⟩), (true, ⟨false, 11054376717788241⟩), (true, ⟨false, 11036830088077466⟩)], [(false, ⟨false, 47498271528017340⟩), (false, ⟨false, 47441827584396937⟩), (false, ⟨false, 47413605612586735⟩), (false, ⟨false, 47399494626681634⟩), (false, ⟨false, 47392439133729084⟩), (false, ⟨false, 47388911387252809⟩), (false, ⟨false, 47375127682514940⟩)], (.coupledZero 16)⟩, [], [6], 2, true⟩) (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩))) (.split 2 (.leafRhoFloor ⟨133021244, 1000000000⟩ ⟨⟨[(false, ⟨false, 51212010772068465⟩), (false, ⟨false, 47240763988619393⟩), (false, ⟨false, 45255140596894857⟩), (false, ⟨false, 44262328901032589⟩), (false, ⟨false, 43765923053101455⟩), (false, ⟨false, 43641821591118671⟩), (false, ⟨false, 43579770860127279⟩), (false, ⟨false, 43564258177379431⟩), (true, ⟨false, 15884987133796286⟩), (true, ⟨false, 7942493566898143⟩), (true, ⟨false, 6949681871035875⟩), (true, ⟨false, 6453276023104741⟩), (true, ⟨false, 6205073099139174⟩), (true, ⟨false, 6080971637156390⟩)], [(false, ⟨false, 43049431018685227⟩), (false, ⟨false, 42920724229011676⟩), (false, ⟨false, 42856370834174900⟩), (false, ⟨false, 42840282485465706⟩), (false, ⟨false, 42832238311111109⟩), (false, ⟨false, 42828216223933810⟩), (false, ⟨false, 42826205180345161⟩), (false, ⟨false, 42822543470607820⟩), (false, ⟨false, 42820712615739150⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩)))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p44_25 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_25 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_26 : SlimCountTreeJ := .split 1 t_bn_p44_24 t_bn_p44_25

private theorem ok_bn_p44_26 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨75783, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨75783, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_24 ok_bn_p44_25

private def t_bn_p44_27 : SlimCountTreeJ := .split 3 t_bn_p44_23 t_bn_p44_26

private theorem ok_bn_p44_27 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨75783, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨75783, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨75783, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_23 ok_bn_p44_26

private def t_bn_p44_28 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p44_28 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 1000000⟩, lamU := ⟨227349, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_29 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))

private theorem ok_bn_p44_29 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 1000000⟩, lamU := ⟨227349, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_29 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_30 : SlimCountTreeJ := .split 3 t_bn_p44_28 t_bn_p44_29

private theorem ok_bn_p44_30 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 1000000⟩, lamU := ⟨227349, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 1000000⟩, lamU := ⟨227349, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 1000000⟩, lamU := ⟨227349, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_28 ok_bn_p44_29

private def t_bn_p44_31 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p44_31 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨227349, 1000000⟩, lamU := ⟨303132, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_31 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_32 : SlimCountTreeJ := .split 1 t_bn_p44_30 t_bn_p44_31

private theorem ok_bn_p44_32 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 1000000⟩, lamU := ⟨227349, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨227349, 1000000⟩, lamU := ⟨303132, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_30 ok_bn_p44_31

private def t_bn_p44_33 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p44_33 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 1000000⟩, lamU := ⟨227349, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_34 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 21830499271977049⟩), (false, ⟨false, 17438039236966786⟩), (false, ⟨false, 15241809219461654⟩), (false, ⟨false, 14692751715085371⟩), (false, ⟨false, 14658435621061853⟩), (false, ⟨false, 14641277574050094⟩), (false, ⟨false, 14632698550544214⟩), (true, ⟨false, 35919818554606566⟩), (true, ⟨false, 31527358519596303⟩), (true, ⟨false, 29331128502091171⟩), (true, ⟨false, 28782070997714888⟩), (true, ⟨false, 28644806621620817⟩), (true, ⟨false, 28576174433573781⟩), (true, ⟨false, 28559016386562022⟩)], [(false, ⟨false, 14235918713397291⟩), (false, ⟨false, 14037528794823829⟩), (false, ⟨false, 13938333835537098⟩), (false, ⟨false, 13888736355893733⟩), (false, ⟨false, 13863937616072050⟩), (false, ⟨false, 13857737931116629⟩), (false, ⟨false, 13854638088638919⟩), (false, ⟨false, 13853863128019491⟩), (false, ⟨false, 13853475647709777⟩), (true, ⟨false, 28202986911068026⟩), (true, ⟨false, 28024972173321028⟩), (true, ⟨false, 27935964804447529⟩), (true, ⟨false, 27891461120010780⟩), (true, ⟨false, 27869209277792405⟩), (true, ⟨false, 27858083356683218⟩), (true, ⟨false, 27852520396128624⟩), (true, ⟨false, 27849738915851327⟩), (true, ⟨false, 27848348175712679⟩), (true, ⟨false, 27847652805643355⟩), (true, ⟨false, 27847305120608693⟩), (false, ⟨false, 13752488591990620⟩), (false, ⟨false, 13701995064131041⟩), (false, ⟨false, 13676748300201252⟩), (false, ⟨false, 13664124918236357⟩), (false, ⟨false, 13657813227253910⟩), (false, ⟨false, 13656235304508298⟩), (false, ⟨false, 13655446343135492⟩), (false, ⟨false, 13655249102792290⟩), (true, ⟨false, 27758254291105861⟩), (true, ⟨false, 27735991583730153⟩), (true, ⟨false, 27730425906886226⟩), (true, ⟨false, 27729034487675244⟩), (true, ⟨false, 27728338778069753⟩), (true, ⟨false, 27727990923267007⟩), (true, ⟨false, 27727816995865634⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 8523985049852277⟩), (false, ⟨false, 6392988787389207⟩), (false, ⟨false, 5860239721773439⟩), (false, ⟨false, 5793646088571468⟩), (false, ⟨false, 5776997680270975⟩), (true, ⟨false, 49226332776731339⟩), (true, ⟨false, 48160834645499804⟩), (true, ⟨false, 47894460112691920⟩), (true, ⟨false, 47861163296090934⟩), (true, ⟨false, 47844514887790441⟩), (true, ⟨false, 47836190683640195⟩)], [(true, ⟨false, 47390325498842624⟩), (true, ⟨false, 47278859202643231⟩), (true, ⟨false, 47264925915618306⟩), (true, ⟨false, 47257959272105844⟩), (true, ⟨false, 47254475950349613⟩), (true, ⟨false, 47252734289471497⟩), (true, ⟨false, 47249535858532731⟩), (true, ⟨false, 47247936643063348⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6385540812505072⟩), (false, ⟨false, 3192770406252536⟩), (false, ⟨false, 2394577804689402⟩), (false, ⟨false, 2195029654298618⟩), (false, ⟨false, 2095255579103226⟩), (false, ⟨false, 2082783819703802⟩), (false, ⟨false, 2076547940004090⟩), (false, ⟨false, 2073430000154234⟩), (true, ⟨false, 46301692803167659⟩), (true, ⟨false, 43108922396915123⟩), (true, ⟨false, 42709826096133556⟩), (true, ⟨false, 42610052020938164⟩), (true, ⟨false, 42560164983340468⟩), (true, ⟨false, 42535221464541620⟩)], [(false, ⟨false, 2057231328278029⟩), (true, ⟨false, 42207837780306740⟩), (true, ⟨false, 42044145938189300⟩), (true, ⟨false, 41962300017130580⟩), (true, ⟨false, 41941838536865900⟩), (true, ⟨false, 41931607796733560⟩), (true, ⟨false, 41926492426667390⟩), (true, ⟨false, 41923934741634305⟩), (true, ⟨false, 41922655899117762⟩), (true, ⟨false, 41922016477859491⟩), (false, ⟨false, 1928654370260652⟩), (true, ⟨false, 41918098773782934⟩), (true, ⟨false, 41916139921744656⟩), (true, ⟨false, 41915650208735086⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 22846512960103214⟩), (false, ⟨false, 17946046081029868⟩), (false, ⟨false, 17333487721145699⟩), (false, ⟨false, 17027208541203615⟩), (false, ⟨false, 16950638746218094⟩), (false, ⟨false, 16912353848725333⟩), (false, ⟨false, 16893211399978953⟩), (false, ⟨false, 16888425787792358⟩), (true, ⟨false, 36935832242732731⟩), (true, ⟨false, 32035365363659385⟩), (true, ⟨false, 30810248643891048⟩), (true, ⟨false, 30733678848905527⟩), (true, ⟨false, 30714536400159146⟩), (true, ⟨false, 30704965175785956⟩)], [(false, ⟨false, 16768336831984988⟩), (false, ⟨false, 16708292354081303⟩), (false, ⟨false, 16678270115129460⟩), (false, ⟨false, 16663258995653539⟩), (false, ⟨false, 16655753435915578⟩), (false, ⟨false, 16652000656046598⟩), (false, ⟨false, 16650124266112108⟩), (false, ⟨false, 16649186071144863⟩), (false, ⟨false, 16621032892479329⟩), (false, ⟨false, 16606956303146562⟩), (false, ⟨false, 16599918008480178⟩), (false, ⟨false, 16596398861146986⟩), (false, ⟨false, 16594639287480390⟩), (false, ⟨false, 16593759500647092⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 23124591694906432⟩), (false, ⟨false, 18199461942460260⟩), (false, ⟨false, 16968179504348717⟩), (false, ⟨false, 16891224351966745⟩), (false, ⟨false, 16852746775775759⟩), (false, ⟨false, 16833507987680266⟩), (true, ⟨false, 36461027498667401⟩), (true, ⟨false, 31535897746221229⟩), (true, ⟨false, 30304615308109686⟩), (true, ⟨false, 29996794698581800⟩), (true, ⟨false, 29958317122390814⟩), (true, ⟨false, 29939078334295321⟩)], [(false, ⟨false, 16611059500326129⟩), (false, ⟨false, 16555447378487595⟩), (false, ⟨false, 16527641317568328⟩), (false, ⟨false, 16513738287108694⟩), (false, ⟨false, 16506786771878877⟩), (false, ⟨false, 16503311014263969⟩), (false, ⟨false, 16501573135456515⟩), (false, ⟨false, 16500704196052788⟩), (true, ⟨false, 29887073485224691⟩), (true, ⟨false, 29861071060689376⟩), (true, ⟨false, 29854570454555547⟩), (true, ⟨false, 29852945303022090⟩), (true, ⟨false, 29852132727255361⟩), (false, ⟨false, 16475498164755610⟩), (false, ⟨false, 16472347410843462⟩), (false, ⟨false, 16470772033887388⟩), (false, ⟨false, 16469984345409351⟩), (true, ⟨false, 29845801936760282⟩), (true, ⟨false, 29844219239136512⟩), (true, ⟨false, 29843427890324627⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))))) .leafJointInward)

private theorem ok_bn_p44_34 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 1000000⟩, lamU := ⟨227349, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_35 : SlimCountTreeJ := .split 3 t_bn_p44_33 t_bn_p44_34

private theorem ok_bn_p44_35 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 1000000⟩, lamU := ⟨227349, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 1000000⟩, lamU := ⟨227349, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 1000000⟩, lamU := ⟨227349, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_33 ok_bn_p44_34

private def t_bn_p44_36 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p44_36 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨227349, 1000000⟩, lamU := ⟨303132, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_36 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_37 : SlimCountTreeJ := .split 1 t_bn_p44_35 t_bn_p44_36

private theorem ok_bn_p44_37 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 1000000⟩, lamU := ⟨227349, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨227349, 1000000⟩, lamU := ⟨303132, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_35 ok_bn_p44_36

private def t_bn_p44_38 : SlimCountTreeJ := .split 2 t_bn_p44_32 t_bn_p44_37

private theorem ok_bn_p44_38 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_32 ok_bn_p44_37

private def t_bn_p44_39 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p44_39 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_40 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 22846512960103214⟩), (false, ⟨false, 17946046081029868⟩), (false, ⟨false, 17333487721145699⟩), (false, ⟨false, 17027208541203615⟩), (false, ⟨false, 16950638746218094⟩), (false, ⟨false, 16912353848725333⟩), (false, ⟨false, 16893211399978953⟩), (false, ⟨false, 16888425787792358⟩), (true, ⟨false, 36935832242732731⟩), (true, ⟨false, 32035365363659385⟩), (true, ⟨false, 30810248643891048⟩), (true, ⟨false, 30733678848905527⟩), (true, ⟨false, 30714536400159146⟩), (true, ⟨false, 30704965175785956⟩)], [(false, ⟨false, 16768336831984988⟩), (false, ⟨false, 16708292354081303⟩), (false, ⟨false, 16678270115129460⟩), (false, ⟨false, 16663258995653539⟩), (false, ⟨false, 16655753435915578⟩), (false, ⟨false, 16652000656046598⟩), (false, ⟨false, 16650124266112108⟩), (false, ⟨false, 16649186071144863⟩), (false, ⟨false, 16621032892479329⟩), (false, ⟨false, 16606956303146562⟩), (false, ⟨false, 16599918008480178⟩), (false, ⟨false, 16596398861146986⟩), (false, ⟨false, 16594639287480390⟩), (false, ⟨false, 16593759500647092⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 23222954699537488⟩), (false, ⟨false, 18248643444775788⟩), (false, ⟨false, 17626854537930575⟩), (false, ⟨false, 17315960084507969⟩), (false, ⟨false, 17160512857796666⟩), (false, ⟨false, 17082789244441014⟩), (false, ⟨false, 17043927437763188⟩), (true, ⟨false, 36559390503298457⟩), (true, ⟨false, 31585079248536757⟩), (true, ⟨false, 30341501434846332⟩), (true, ⟨false, 30186054208135028⟩), (true, ⟨false, 30147192401457202⟩)], [(false, ⟨false, 16808327734778869⟩), (false, ⟨false, 16778877771905829⟩), (false, ⟨false, 16764152790469309⟩), (false, ⟨false, 16756790299751049⟩), (false, ⟨false, 16753109054391919⟩), (false, ⟨false, 16751268431712354⟩), (false, ⟨false, 16750348120372571⟩), (true, ⟨false, 30133378243614693⟩), (true, ⟨false, 30126471164693439⟩), (true, ⟨false, 30123017625232812⟩), (true, ⟨false, 30121290855502498⟩), (true, ⟨false, 30120427470637341⟩), (false, ⟨false, 16743559026758589⟩), (false, ⟨false, 16740164479951598⟩), (false, ⟨false, 16738467206548103⟩), (false, ⟨false, 16737618569846355⟩), (true, ⟨false, 30117000068804467⟩), (true, ⟨false, 30115286367888030⟩), (true, ⟨false, 30114429517429812⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 21292709105095602⟩), (false, ⟨false, 17169144153526062⟩), (false, ⟨false, 15107361677741292⟩), (false, ⟨false, 14076470439848907⟩), (false, ⟨false, 13561024820902715⟩), (false, ⟨false, 13432163416166167⟩), (false, ⟨false, 13367732713797893⟩), (false, ⟨false, 13359678876001858⟩), (false, ⟨false, 13355651957103841⟩), (true, ⟨false, 35382028387725119⟩), (true, ⟨false, 31258463436155579⟩), (true, ⟨false, 29196680960370809⟩), (true, ⟨false, 28165789722478424⟩), (true, ⟨false, 27650344103532232⟩), (true, ⟨false, 27521482698795684⟩), (true, ⟨false, 27457051996427410⟩), (true, ⟨false, 27424836645243273⟩), (true, ⟨false, 27408728969651204⟩), (true, ⟨false, 27404702050753187⟩)], [(false, ⟨false, 13200615579530182⟩), (false, ⟨false, 13123097390743352⟩), (false, ⟨false, 13084338296349937⟩), (false, ⟨false, 13064958749153230⟩), (false, ⟨false, 13055268975554876⟩), (false, ⟨false, 13050424088755699⟩), (false, ⟨false, 13048001645356111⟩), (false, ⟨false, 13046790423656317⟩), (false, ⟨false, 13046184812806420⟩), (false, ⟨false, 13045882007381471⟩), (false, ⟨false, 13045730604668997⟩), (false, ⟨false, 13045654903312760⟩), (true, ⟨false, 27269800267669613⟩), (true, ⟨false, 27202349376127826⟩), (true, ⟨false, 27168623930356933⟩), (true, ⟨false, 27151761207471486⟩), (true, ⟨false, 27143329846028763⟩), (true, ⟨false, 27139114165307401⟩), (true, ⟨false, 27137006324946720⟩), (true, ⟨false, 27135952404766380⟩), (true, ⟨false, 27135425444676210⟩), (true, ⟨false, 27135161964631125⟩), (true, ⟨false, 27135030224608582⟩), (true, ⟨false, 27134964354597311⟩), (false, ⟨false, 13045617052634641⟩), (false, ⟨false, 13045598127295582⟩), (false, ⟨false, 13045588664626052⟩), (false, ⟨false, 13045583933291287⟩), (false, ⟨false, 13045581567623905⟩), (false, ⟨false, 13045580384790214⟩), (false, ⟨false, 13045579793373368⟩), (false, ⟨false, 13045579497664945⟩), (false, ⟨false, 13045579349810734⟩), (false, ⟨false, 13045579275883628⟩), (false, ⟨false, 13045579238920075⟩), (false, ⟨false, 13045579220438299⟩), (true, ⟨false, 27134931419591675⟩), (true, ⟨false, 27134914952088857⟩), (true, ⟨false, 27134906718337448⟩), (true, ⟨false, 27134902601461744⟩), (true, ⟨false, 27134900543023892⟩), (true, ⟨false, 27134899513804966⟩), (true, ⟨false, 27134898999195503⟩), (true, ⟨false, 27134898741890771⟩), (true, ⟨false, 27134898613238405⟩), (true, ⟨false, 27134898548912222⟩), (true, ⟨false, 27134898516749131⟩), (true, ⟨false, 27134898500667585⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7986194882970830⟩), (false, ⟨false, 5989646162228122⟩), (false, ⟨false, 4991371801856768⟩), (false, ⟨false, 4866587506810348⟩), (false, ⟨false, 4850989469929545⟩), (false, ⟨false, 4843190451489144⟩), (false, ⟨false, 4839290942268943⟩), (true, ⟨false, 48688542609849892⟩), (true, ⟨false, 47690268249478538⟩), (true, ⟨false, 47191131069292861⟩), (true, ⟨false, 46941562479200022⟩), (true, ⟨false, 46816778184153603⟩), (true, ⟨false, 46754386036630393⟩), (true, ⟨false, 46723189962868788⟩), (true, ⟨false, 46707591925987986⟩), (true, ⟨false, 46703692416767785⟩)], [(true, ⟨false, 46328608373649739⟩), (true, ⟨false, 46234837362870227⟩), (true, ⟨false, 46187951857480471⟩), (true, ⟨false, 46164509104785593⟩), (true, ⟨false, 46152787728438154⟩), (true, ⟨false, 46146927040264435⟩), (true, ⟨false, 46143996696177575⟩), (true, ⟨false, 46142531524134145⟩), (true, ⟨false, 46121280806176117⟩), (true, ⟨false, 46110655447197103⟩), (true, ⟨false, 46109327277324726⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 23090909123461590⟩), (false, ⟨false, 18182620656737839⟩), (false, ⟨false, 16955548540056901⟩), (false, ⟨false, 16802164525471783⟩), (false, ⟨false, 16763818521825503⟩), (false, ⟨false, 16759025271369718⟩), (true, ⟨false, 36427344927222559⟩), (true, ⟨false, 31519056460498808⟩), (true, ⟨false, 30291984343817870⟩), (true, ⟨false, 29985216314647635⟩), (true, ⟨false, 29908524307355076⟩), (true, ⟨false, 29870178303708797⟩)], [(false, ⟨false, 16541231953784991⟩), (false, ⟨false, 16432335294992627⟩), (false, ⟨false, 16418723212643581⟩), (false, ⟨false, 16411917171469058⟩), (false, ⟨false, 16408514150881797⟩), (false, ⟨false, 16406812640588166⟩), (false, ⟨false, 16405961885441351⟩), (true, ⟨false, 29819250017616082⟩), (true, ⟨false, 29793785874569724⟩), (true, ⟨false, 29781053803046545⟩), (true, ⟨false, 29774687767284956⟩), (true, ⟨false, 29771504749404161⟩), (true, ⟨false, 29769913240463764⟩), (true, ⟨false, 29769117485993565⟩), (false, ⟨false, 16393728956943588⟩), (false, ⟨false, 16387612492694706⟩), (false, ⟨false, 16384554260570265⟩), (false, ⟨false, 16383025144508045⟩), (false, ⟨false, 16382260586476935⟩), (true, ⟨false, 29756780183289586⟩), (true, ⟨false, 29753695857613591⟩), (true, ⟨false, 29752153694775593⟩), (true, ⟨false, 29751382613356594⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9801051030010781⟩), (false, ⟨false, 8575919651259433⟩), (false, ⟨false, 8269636806571596⟩), (false, ⟨false, 8116495384227677⟩), (false, ⟨false, 8039924673055718⟩), (false, ⟨false, 8020781995262728⟩), (true, ⟨false, 54617728535678759⟩), (true, ⟨false, 52167465778176063⟩), (true, ⟨false, 50942334399424715⟩), (true, ⟨false, 50329768710049041⟩), (true, ⟨false, 50023485865361204⟩), (true, ⟨false, 49870344443017286⟩), (true, ⟨false, 49793773731845327⟩), (true, ⟨false, 49774631054052337⟩), (true, ⟨false, 49765059715155842⟩)], [(true, ⟨false, 49457281348765427⟩), (true, ⟨false, 49303392165570220⟩), (true, ⟨false, 49226447573972616⟩), (true, ⟨false, 49207211426073215⟩), (true, ⟨false, 49197593352123514⟩), (true, ⟨false, 49192784315148664⟩)], .fast⟩, [], [6], 4, true⟩))))) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 3, true⟩))) .leafJointInward))

private theorem ok_bn_p44_40 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 1000000⟩, lamU := ⟨227349, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_41 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p44_41 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨227349, 1000000⟩, lamU := ⟨303132, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_41 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_42 : SlimCountTreeJ := .split 1 t_bn_p44_40 t_bn_p44_41

private theorem ok_bn_p44_42 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_42 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨151566, 1000000⟩, lamU := ⟨227349, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨227349, 1000000⟩, lamU := ⟨303132, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_40 ok_bn_p44_41

private def t_bn_p44_43 : SlimCountTreeJ := .split 2 t_bn_p44_39 t_bn_p44_42

private theorem ok_bn_p44_43 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_39 ok_bn_p44_42

private def t_bn_p44_44 : SlimCountTreeJ := .split 3 t_bn_p44_38 t_bn_p44_43

private theorem ok_bn_p44_44 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_38 ok_bn_p44_43

private def t_bn_p44_45 : SlimCountTreeJ := .split 1 t_bn_p44_27 t_bn_p44_44

private theorem ok_bn_p44_45 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      spec_bn_p44.rootBoxShift t_bn_p44_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨75783, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_27 ok_bn_p44_44

private def t_bn_p44_46 : SlimCountTreeJ :=
  .leafRhoVarEmpty

private theorem ok_bn_p44_46 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨75783, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_46 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_47 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))) (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18676513039729126⟩), (false, ⟨false, 14276267651536701⟩), (false, ⟨false, 13726236978012648⟩), (false, ⟨false, 13588729309631634⟩), (false, ⟨false, 13554352392536380⟩), (false, ⟨false, 13537163933988753⟩), (false, ⟨false, 13532866819351846⟩), (true, ⟨false, 29373880890079056⟩), (true, ⟨false, 24973635501886631⟩), (true, ⟨false, 24423604828362578⟩), (true, ⟨false, 24148589491600551⟩), (true, ⟨false, 24011081823219538⟩), (true, ⟨false, 24002487593945724⟩), (true, ⟨false, 23998190479308817⟩)], [(false, ⟨false, 13531081250720982⟩), (false, ⟨false, 13530188466405550⟩), (false, ⟨false, 13529296335984880⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 8595154379633434⟩), (false, ⟨false, 6446365784725075⟩), (false, ⟨false, 6177767210361530⟩), (false, ⟨false, 6110617566770643⟩), (false, ⟨false, 6093830155872921⟩), (false, ⟨false, 6085436450424060⟩), (false, ⟨false, 6081239597699630⟩), (true, ⟨false, 39455239550174748⟩), (true, ⟨false, 38380845252720568⟩), (true, ⟨false, 38246545965538795⟩), (true, ⟨false, 38212971143743352⟩), (true, ⟨false, 38196183732845630⟩), (true, ⟨false, 38187790027396769⟩), (true, ⟨false, 38183593174672339⟩)], [(true, ⟨false, 37954733549543244⟩), (true, ⟨false, 37840303736978696⟩), (true, ⟨false, 37783088830696422⟩), (true, ⟨false, 37768785104125853⟩), (true, ⟨false, 37765209172483211⟩)], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 23845125764591891⟩), (false, ⟨false, 22983743438908222⟩), (false, ⟨false, 22553052276066388⟩), (false, ⟨false, 22445379485355929⟩), (false, ⟨false, 22391543090000700⟩), (false, ⟨false, 22364624892323085⟩), (false, ⟨false, 22357895342903681⟩), (true, ⟨false, 33887612084206408⟩), (true, ⟨false, 33026229758522739⟩), (true, ⟨false, 32595538595680905⟩), (true, ⟨false, 32380193014259988⟩), (true, ⟨false, 32326356618904758⟩)], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 7537652044937124⟩), (false, ⟨false, 3768826022468562⟩), (false, ⟨false, 3533274396064276⟩), (false, ⟨false, 3415498582862133⟩), (false, ⟨false, 3386054629561597⟩), (false, ⟨false, 3371332652911329⟩), (false, ⟨false, 3363971664586195⟩), (false, ⟨false, 3360291170423628⟩), (true, ⟨false, 42722268073155631⟩), (true, ⟨false, 40837855061921350⟩), (true, ⟨false, 39895648556304209⟩), (true, ⟨false, 39424545303495639⟩), (true, ⟨false, 39365657396894567⟩), (true, ⟨false, 39350935420244299⟩), (true, ⟨false, 39347254926081732⟩)], [(true, ⟨false, 39087089994965280⟩), (true, ⟨false, 38957007529407054⟩), (true, ⟨false, 38891966296627941⟩), (true, ⟨false, 38859445680238384⟩), (true, ⟨false, 38843185372043606⟩), (true, ⟨false, 38835055217946217⟩), (true, ⟨false, 38830990140897522⟩), (true, ⟨false, 38828957602373175⟩), (true, ⟨false, 38827941333111001⟩), (true, ⟨false, 38799477854166528⟩), (true, ⟨false, 38792361984430409⟩), (true, ⟨false, 38788804049562350⟩), (true, ⟨false, 38787025082128320⟩), (true, ⟨false, 38786135598411305⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))))) (.leafRhoFloor ⟨96903661, 1000000000⟩ ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩))

private theorem ok_bn_p44_47 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_47 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_48 : SlimCountTreeJ := .split 1 t_bn_p44_46 t_bn_p44_47

private theorem ok_bn_p44_48 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨75783, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_48 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨75783, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 1000000⟩, lamU := ⟨151566, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_46 ok_bn_p44_47

private def t_bn_p44_49 : SlimCountTreeJ :=
  (.leafRhoFloor ⟨96903661, 1000000000⟩ ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)

private theorem ok_bn_p44_49 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨75783, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_50 : SlimCountTreeJ := .split 3 t_bn_p44_48 t_bn_p44_49

private theorem ok_bn_p44_50 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨75783, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨75783, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨75783, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_48 ok_bn_p44_49

private def t_bn_p44_51 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_bn_p44_51 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_51 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_52 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6156408504975351⟩), (false, ⟨false, 3078204252487675⟩), (false, ⟨false, 2308653189365756⟩), (false, ⟨false, 1923877657804796⟩), (false, ⟨false, 1731489892024316⟩), (false, ⟨false, 1683392950579196⟩), (false, ⟨false, 1677380832898556⟩), (true, ⟨false, 46072560495637938⟩), (true, ⟨false, 42994356243150262⟩), (true, ⟨false, 42224805180028343⟩), (true, ⟨false, 42128611297138103⟩), (true, ⟨false, 42080514355692983⟩), (true, ⟨false, 42056465884970423⟩), (true, ⟨false, 42044441649609143⟩), (true, ⟨false, 42038429531928503⟩)], [(false, ⟨false, 1624962681870476⟩), (false, ⟨false, 1598753606356436⟩), (false, ⟨false, 1585649068599416⟩), (false, ⟨false, 1579096799720906⟩), (false, ⟨false, 1577458732501278⟩), (true, ⟨false, 41773144839270263⟩), (true, ⟨false, 41640502492941143⟩), (true, ⟨false, 41574181319776583⟩), (true, ⟨false, 41541020733194303⟩), (true, ⟨false, 41524440439903163⟩), (true, ⟨false, 41516150293257593⟩), (true, ⟨false, 41512005219934808⟩), (true, ⟨false, 41509932683273416⟩), (true, ⟨false, 41508896414942720⟩), (true, ⟨false, 41508378280777372⟩), (false, ⟨false, 1478867561719948⟩), (false, ⟨false, 1466543665372281⟩), (false, ⟨false, 1465003178328822⟩), (false, ⟨false, 1464618056567957⟩), (true, ⟨false, 41458621209211284⟩), (true, ⟨false, 41433742673428240⟩), (true, ⟨false, 41421303405536718⟩), (true, ⟨false, 41418193588563837⟩), (true, ⟨false, 41416638680077397⟩), (true, ⟨false, 41415861225834177⟩), (true, ⟨false, 41415472498712567⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩))) (.split 0 (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_bn_p44_52 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_52 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_53 : SlimCountTreeJ := .split 2 t_bn_p44_51 t_bn_p44_52

private theorem ok_bn_p44_53 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_53 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_51 ok_bn_p44_52

private def t_bn_p44_54 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_54 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_54 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_55 : SlimCountTreeJ := .split 3 t_bn_p44_53 t_bn_p44_54

private theorem ok_bn_p44_55 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ } t_bn_p44_55 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_53 ok_bn_p44_54

private def t_bn_p44_56 : SlimCountTreeJ := .split 1 t_bn_p44_50 t_bn_p44_55

private theorem ok_bn_p44_56 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 7
      spec_bn_p44.rootBoxShift t_bn_p44_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨75783, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨75783, 500000⟩, lamU := ⟨151566, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨51853, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_50 ok_bn_p44_55

private def t_bn_p44_57 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_57 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 8
      spec_bn_p44.rootBoxShift t_bn_p44_57 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_58 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_58 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 9
      spec_bn_p44.rootBoxShift t_bn_p44_58 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_59 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_59 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 10
      spec_bn_p44.rootBoxShift t_bn_p44_59 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_60 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_60 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 11
      spec_bn_p44.rootBoxShift t_bn_p44_60 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_61 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_61 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 12
      spec_bn_p44.rootBoxShift t_bn_p44_61 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_62 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_62 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 13
      spec_bn_p44.rootBoxShift t_bn_p44_62 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_63 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_63 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 14
      spec_bn_p44.rootBoxShift t_bn_p44_63 = true := by
  prawitz_kernel_rfl

private def roots_bn_p44 : List SlimCountTreeJ :=
  [t_bn_p44_1, t_bn_p44_2, t_bn_p44_3, t_bn_p44_4, t_bn_p44_5, t_bn_p44_6, t_bn_p44_45, t_bn_p44_56, t_bn_p44_57, t_bn_p44_58, t_bn_p44_59, t_bn_p44_60, t_bn_p44_61, t_bn_p44_62, t_bn_p44_63]

private theorem roots_bn_p44_ok :
    checkJointCountForestFast spec_bn_p44 roots_bn_p44 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p44_eq rc0_bn_p44_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p44_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p44_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p44_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p44_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p44_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p44_6
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p44_45
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p44_56
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p44_57
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p44_58
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p44_59
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p44_60
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p44_61
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p44_62
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_bn_p44_63
    (by decide))))))))))))))))

theorem bn_p44_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p44 P H) :
    Real.sqrt (spec_bn_p44.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p44.n H - gaussianCDF (H / Real.sqrt (spec_bn_p44.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p44_ok

end BerryEsseen.Data.Finite12To14.N14

end
