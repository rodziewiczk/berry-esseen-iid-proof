module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_b0_p48 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨48, 100⟩, pU := ⟨49, 100⟩,
    lamMax := ⟨107237, 500000⟩, d0 := ⟨43963, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨72, 40⟩, rPos := ⟨76, 40⟩,
    outer0 := ⟨87577, 200000⟩, outer1 := ⟨229439, 500000⟩,
    hMinus := ⟨12320799, 10000000⟩, hPlus := ⟨9474329, 10000000⟩,
    dCap := ⟨9373807, 10000000⟩,
    bCharge := ⟨86821, 1000000⟩, gCharge := ⟨4836797, 500000⟩, hCharge := ⟨3965799, 1000000⟩,
    gapA := ⟨769197, 1000000⟩, gapB := ⟨908451, 1000000⟩,
    quads := [
    { a := ⟨false, 613913, 1000000⟩, fPlus := ⟨false, 629819, 2000000⟩, fMinus := ⟨false, 2227203, 5000000⟩, qBudget := ⟨2879341, 5000000⟩ },
    { a := ⟨false, 3069733, 5000000⟩, fPlus := ⟨false, 787311, 2500000⟩, fMinus := ⟨false, 4454703, 10000000⟩, qBudget := ⟨2879541, 5000000⟩ },
    { a := ⟨false, 641447, 1250000⟩, fPlus := ⟨false, 3176293, 10000000⟩, fMinus := ⟨false, 2261043, 5000000⟩, qBudget := ⟨2924841, 5000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 19753, 1000000⟩, ⟨false, 38707, 500000⟩)),
    useAlloc := true }

private def specTight_b0_p48 : FiniteCountSpec :=
  { spec_b0_p48 with rhoLo := ⟨1000600140, 1000000000⟩, thetaHiOpt := (some ⟨42375960, 1000000000⟩) }

private theorem tight_b0_p48_ok :
    checkScalarTightSpec spec_b0_p48 ⟨1000600140, 1000000000⟩ ⟨1000600140, 1000000000⟩
      (some ⟨42375960, 1000000000⟩) [⟨11295010, 1000000000⟩, ⟨11052608, 1000000000⟩, ⟨11045305, 1000000000⟩, ⟨11045085, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p48 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_b0_p48_eq :
    sqN_b0_p48 = sqrtCheckedF (DInterval.ofNat specTight_b0_p48.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p48 : ProbSlabCache :=
  { n := 11, pL := ⟨48, 100⟩, pU := ⟨49, 100⟩,
    massTbl := [(⟨false, 699957508996025⟩, ⟨false, 866635589296824⟩), (⟨false, 7397590144095239⟩, ⟨false, 8799684445167748⟩), (⟨false, 35537442849084990⟩, ⟨false, 40613928208466525⟩), (⟨false, 102431452917950805⟩, ⟨false, 112469339654215005⟩), (⟨false, 196829066391356520⟩, ⟨false, 207635703977012190⟩), (⟨false, 264754391263667844⟩, ⟨false, 268329217447216002⟩), (⟨false, 247688508412814238⟩, ⟨false, 254371866116073552⟩), (⟨false, 163311104448009210⟩, ⟨false, 174568927726717260⟩), (⟨false, 75374355899081250⟩, ⟨false, 83861543711854260⟩), (⟨false, 23192109507409590⟩, ⟨false, 26857618574384730⟩), (⟨false, 4281620216752538⟩, ⟨false, 5160875726058239⟩), (⟨false, 359296801405807⟩, ⟨false, 450771676607583⟩)],
    cumHiTbl := [⟨false, 866635589296824⟩, ⟨false, 9666320034464572⟩, ⟨false, 50280248242931097⟩, ⟨false, 162749587897146102⟩, ⟨false, 370385291874158292⟩, ⟨false, 638714509321374294⟩, ⟨false, 886403017734188994⟩, ⟨false, 1049714122182198534⟩, ⟨false, 1125088478081279949⟩, ⟨false, 1148280587588689649⟩, ⟨false, 1152562207805442209⟩, ⟨false, 1152921504606848018⟩],
    cdfMidTbl := [⟨⟨false, 779254393048528⟩, ⟨false, 779254393048530⟩⟩, ⟨⟨false, 8851724658900762⟩, ⟨false, 8851724658900775⟩⟩, ⟨⟨false, 46862871056360272⟩, ⟨false, 46862871056360395⟩⟩, ⟨⟨false, 154253585635590607⟩, ⟨false, 154253585635590895⟩⟩, ⟨⟨false, 356523475231422577⟩, ⟨false, 356523475231423195⟩⟩, ⟨⟨false, 623205523844179585⟩, ⟨false, 623205523844180665⟩⟩, ⟨⟨false, 874352695838717635⟩, ⟨false, 874352695838719177⟩⟩, ⟨⟨false, 1043293581299675905⟩, ⟨false, 1043293581299677777⟩⟩, ⟨⟨false, 1122843415715758210⟩, ⟨false, 1122843415715760247⟩⟩, ⟨⟨false, 1147815370208832590⟩, ⟨false, 1147815370208834682⟩⟩, ⟨⟨false, 1152518825715295138⟩, ⟨false, 1152518825715297252⟩⟩, ⟨⟨false, 1152921504606845771⟩, ⟨false, 1152921504606847887⟩⟩] }

private theorem rc0_b0_p48_eq :
    rc0_b0_p48 = buildProbSlabCache specTight_b0_p48.n
      specTight_b0_p48.rootBoxShift.pL specTight_b0_p48.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p48_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_1 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 0
      specTight_b0_p48.rootBoxShift t_b0_p48_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_2 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 1
      specTight_b0_p48.rootBoxShift t_b0_p48_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_3 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 2
      specTight_b0_p48.rootBoxShift t_b0_p48_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_4 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 3
      specTight_b0_p48.rootBoxShift t_b0_p48_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_5 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 4
      specTight_b0_p48.rootBoxShift t_b0_p48_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_6 : SlimCountTree1011 :=
  (.split 1 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_6 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_7 : SlimCountTree1011 :=
  (.split 1 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68826223716581745⟩), (true, ⟨false, 60064556202899872⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 50551636464189901⟩), (true, ⟨false, 34710772251105309⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61118316634402970⟩), (true, ⟨false, 44740839963396410⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(true, ⟨false, 19945501548098927⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 30047041438681994⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p48_7 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨107237, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_7 = true := by
  prawitz_kernel_rfl

private def pc_b0_p48_8 : ProbSlabCache :=
  { n := 11, pL := ⟨96, 200⟩, pU := ⟨97, 200⟩,
    massTbl := [(⟨false, 779254393048528⟩, ⟨false, 866635589296824⟩), (⟨false, 8072470265852234⟩, ⟨false, 8799684445167748⟩), (⟨false, 38011146397459510⟩, ⟨false, 40613928208466525⟩), (⟨false, 107390714579230335⟩, ⟨false, 112469339654215005⟩), (⟨false, 202269889595831970⟩, ⟨false, 207635703977012190⟩), (⟨false, 266682048612757008⟩, ⟨false, 268329217447216002⟩), (⟨false, 247688508412814238⟩, ⟨false, 251147171994538512⟩), (⟨false, 163311104448009210⟩, ⟨false, 168940885460958600⟩), (⟨false, 75374355899081250⟩, ⟨false, 79549834416082470⟩), (⟨false, 23192109507409590⟩, ⟨false, 24971954493074435⟩), (⟨false, 4281620216752538⟩, ⟨false, 4703455506462570⟩), (⟨false, 359296801405807⟩, ⟨false, 402678891550635⟩)],
    cumHiTbl := [⟨false, 866635589296824⟩, ⟨false, 9666320034464572⟩, ⟨false, 50280248242931097⟩, ⟨false, 162749587897146102⟩, ⟨false, 370385291874158292⟩, ⟨false, 638714509321374294⟩, ⟨false, 886403017734188994⟩, ⟨false, 1049714122182198534⟩, ⟨false, 1125088478081279949⟩, ⟨false, 1148280587588689649⟩, ⟨false, 1152562207805442209⟩, ⟨false, 1152921504606848018⟩],
    cdfMidTbl := [⟨⟨false, 821889884318394⟩, ⟨false, 821889884318396⟩⟩, ⟨⟨false, 9251224301748111⟩, ⟨false, 9251224301748124⟩⟩, ⟨⟨false, 48547396827446991⟩, ⟨false, 48547396827447114⟩⟩, ⟨⟨false, 158462777950054161⟩, ⟨false, 158462777950054449⟩⟩, ⟨⟨false, 363425759173852761⟩, ⟨false, 363425759173853709⟩⟩, ⟨⟨false, 630966810027333165⟩, ⟨false, 630966810027334575⟩⟩, ⟨⟨false, 880413297054974145⟩, ⟨false, 880413297054976017⟩⟩, ⟨⟨false, 1046538804288703155⟩, ⟨false, 1046538804288705687⟩⟩, ⟨⟨false, 1123983787129547895⟩, ⟨false, 1123983787129550592⟩⟩, ⟨⟨false, 1148052839767684830⟩, ⟨false, 1148052839767687582⟩⟩, ⟨⟨false, 1152541078568806015⟩, ⟨false, 1152541078568808778⟩⟩, ⟨⟨false, 1152921504606845711⟩, ⟨false, 1152921504606848476⟩⟩] }

private theorem pc_b0_p48_8_eq :
    pc_b0_p48_8 = buildProbSlabCache specTight_b0_p48.n ⟨96, 200⟩ ⟨97, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p48_9 : ProbSlabCache :=
  { n := 11, pL := ⟨97, 200⟩, pU := ⟨98, 200⟩,
    massTbl := [(⟨false, 699957508996025⟩, ⟨false, 779254393048530⟩), (⟨false, 7397590144095239⟩, ⟨false, 8072470265852245⟩), (⟨false, 35537442849084990⟩, ⟨false, 38011146397459620⟩), (⟨false, 102431452917950805⟩, ⟨false, 107390714579230500⟩), (⟨false, 196829066391356520⟩, ⟨false, 202269889595832300⟩), (⟨false, 264754391263667844⟩, ⟨false, 266682048612757470⟩), (⟨false, 251147171994538050⟩, ⟨false, 254371866116073552⟩), (⟨false, 168940885460958270⟩, ⟨false, 174568927726717260⟩), (⟨false, 79549834416082305⟩, ⟨false, 83861543711854260⟩), (⟨false, 24971954493074380⟩, ⟨false, 26857618574384730⟩), (⟨false, 4703455506462548⟩, ⟨false, 5160875726058239⟩), (⟨false, 402678891550633⟩, ⟨false, 450771676607583⟩)],
    cumHiTbl := [⟨false, 779254393048530⟩, ⟨false, 8851724658900775⟩, ⟨false, 46862871056360395⟩, ⟨false, 154253585635590895⟩, ⟨false, 356523475231423195⟩, ⟨false, 623205523844180665⟩, ⟨false, 874352695838719177⟩, ⟨false, 1043293581299677777⟩, ⟨false, 1122843415715760247⟩, ⟨false, 1147815370208834682⟩, ⟨false, 1152518825715297252⟩, ⟨false, 1152921504606847887⟩],
    cdfMidTbl := [⟨⟨false, 738639122893947⟩, ⟨false, 738639122893949⟩⟩, ⟨⟨false, 8467326530735490⟩, ⟨false, 8467326530735514⟩⟩, ⟨⟨false, 45225717860713555⟩, ⟨false, 45225717860713689⟩⟩, ⟨⟨false, 150121615070650960⟩, ⟨false, 150121615070651424⟩⟩, ⟨⟨false, 349679663421263560⟩, ⟨false, 349679663421264684⟩⟩, ⟨⟨false, 615432576590615938⟩, ⟨false, 615432576590617986⟩⟩, ⟨⟨false, 868221933020000020⟩, ⟨false, 868221933020002530⟩⟩, ⟨⟨false, 1039977767527769620⟩, ⟨false, 1039977767527772460⟩⟩, ⟨⟨false, 1121666518086343075⟩, ⟨false, 1121666518086346080⟩⟩, ⟨⟨false, 1147567829239061450⟩, ⟨false, 1147567829239064565⟩⟩, ⟨⟨false, 1152495395751042013⟩, ⟨false, 1152495395751045150⟩⟩, ⟨⟨false, 1152921504606845211⟩, ⟨false, 1152921504606848350⟩⟩] }

private theorem pc_b0_p48_9_eq :
    pc_b0_p48_9 = buildProbSlabCache specTight_b0_p48.n ⟨97, 200⟩ ⟨98, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p48_10 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83934038206501476⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76562859875038962⟩), (true, ⟨false, 67600352780018235⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))

private theorem ok_b0_p48_10 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_8 specTight_b0_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_10 = true := by
  prawitz_kernel_rfl

private def pc_b0_p48_11 : ProbSlabCache :=
  { n := 11, pL := ⟨192, 400⟩, pU := ⟨193, 400⟩,
    massTbl := [(⟨false, 821889884318394⟩, ⟨false, 866635589296824⟩), (⟨false, 8429334417429717⟩, ⟨false, 8799684445167748⟩), (⟨false, 39296172525698880⟩, ⟨false, 40613928208466525⟩), (⟨false, 109915381122607170⟩, ⟨false, 112469339654215005⟩), (⟨false, 204962981223798600⟩, ⟨false, 207635703977012190⟩), (⟨false, 267541050853480404⟩, ⟨false, 268329217447216002⟩), (⟨false, 247688508412814238⟩, ⟨false, 249446487027641442⟩), (⟨false, 163311104448009210⟩, ⟨false, 166125507233729670⟩), (⟨false, 75374355899081250⟩, ⟨false, 77444982840844905⟩), (⟨false, 23192109507409590⟩, ⟨false, 24069052638136990⟩), (⟨false, 4281620216752538⟩, ⟨false, 4488238801121196⟩), (⟨false, 359296801405807⟩, ⟨false, 380426038039698⟩)],
    cumHiTbl := [⟨false, 866635589296824⟩, ⟨false, 9666320034464572⟩, ⟨false, 50280248242931097⟩, ⟨false, 162749587897146102⟩, ⟨false, 370385291874158292⟩, ⟨false, 638714509321374294⟩, ⟨false, 886403017734188994⟩, ⟨false, 1049714122182198534⟩, ⟨false, 1125088478081279949⟩, ⟨false, 1148280587588689649⟩, ⟨false, 1152562207805442209⟩, ⟨false, 1152921504606848018⟩],
    cdfMidTbl := [⟨⟨false, 843993198453119⟩, ⟨false, 843993198453121⟩⟩, ⟨⟨false, 9456791259775915⟩, ⟨false, 9456791259775928⟩⟩, ⟨⟨false, 49407722026152710⟩, ⟨false, 49407722026152833⟩⟩, ⟨⟨false, 160596457050647255⟩, ⟨false, 160596457050647543⟩⟩, ⟨⟨false, 366898447337058725⟩, ⟨false, 366898447337059343⟩⟩, ⟨⟨false, 634842478094590931⟩, ⟨false, 634842478094592011⟩⟩, ⟨⟨false, 883417060845554477⟩, ⟨false, 883417060845556019⟩⟩, ⟨⟨false, 1048135157849204777⟩, ⟨false, 1048135157849206979⟩⟩, ⟨⟨false, 1124540540194271552⟩, ⟨false, 1124540540194273919⟩⟩, ⟨⟨false, 1148167907425476927⟩, ⟨false, 1148167907425479349⟩⟩, ⟨⟨false, 1152551780381628286⟩, ⟨false, 1152551780381630730⟩⟩, ⟨⟨false, 1152921504606845870⟩, ⟨false, 1152921504606848316⟩⟩] }

private theorem pc_b0_p48_11_eq :
    pc_b0_p48_11 = buildProbSlabCache specTight_b0_p48.n ⟨192, 400⟩ ⟨193, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p48_12 : ProbSlabCache :=
  { n := 11, pL := ⟨193, 400⟩, pU := ⟨194, 400⟩,
    massTbl := [(⟨false, 779254393048528⟩, ⟨false, 821889884318396⟩), (⟨false, 8072470265852234⟩, ⟨false, 8429334417429728⟩), (⟨false, 38011146397459510⟩, ⟨false, 39296172525698990⟩), (⟨false, 107390714579230335⟩, ⟨false, 109915381122607335⟩), (⟨false, 202269889595831970⟩, ⟨false, 204962981223799260⟩), (⟨false, 266682048612757008⟩, ⟨false, 267541050853480866⟩), (⟨false, 249446487027640980⟩, ⟨false, 251147171994538512⟩), (⟨false, 166125507233729010⟩, ⟨false, 168940885460958600⟩), (⟨false, 77444982840844740⟩, ⟨false, 79549834416082470⟩), (⟨false, 24069052638136935⟩, ⟨false, 24971954493074435⟩), (⟨false, 4488238801121185⟩, ⟨false, 4703455506462570⟩), (⟨false, 380426038039696⟩, ⟨false, 402678891550635⟩)],
    cumHiTbl := [⟨false, 821889884318396⟩, ⟨false, 9251224301748124⟩, ⟨false, 48547396827447114⟩, ⟨false, 158462777950054449⟩, ⟨false, 363425759173853709⟩, ⟨false, 630966810027334575⟩, ⟨false, 880413297054976017⟩, ⟨false, 1046538804288705687⟩, ⟨false, 1123983787129550592⟩, ⟨false, 1148052839767687582⟩, ⟨false, 1152541078568808778⟩, ⟨false, 1152921504606848476⟩],
    cdfMidTbl := [⟨⟨false, 800314068212668⟩, ⟨false, 800314068212669⟩⟩, ⟨⟨false, 9049556170830888⟩, ⟨false, 9049556170830911⟩⟩, ⟨⟨false, 47699152947020408⟩, ⟨false, 47699152947020486⟩⟩, ⟨⟨false, 156348503690739578⟩, ⟨false, 156348503690739821⟩⟩, ⟨⟨false, 359967383777031578⟩, ⟨false, 359967383777032151⟩⟩, ⟨⟨false, 627087745110574064⟩, ⟨false, 627087745110575099⟩⟩, ⟨⟨false, 877391812510285928⟩, ⟨false, 877391812510287425⟩⟩, ⟨⟨false, 1044924974190826298⟩, ⟨false, 1044924974190828125⟩⟩, ⟨⟨false, 1123418114106527468⟩, ⟨false, 1123418114106529460⟩⟩, ⟨⟨false, 1147935341828380818⟩, ⟨false, 1147935341828382920⟩⟩, ⟨⟨false, 1152530095885696669⟩, ⟨false, 1152530095885698793⟩⟩, ⟨⟨false, 1152921504606845962⟩, ⟨false, 1152921504606848088⟩⟩] }

private theorem pc_b0_p48_12_eq :
    pc_b0_p48_12 = buildProbSlabCache specTight_b0_p48.n ⟨193, 400⟩ ⟨194, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p48_13 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 86020479067203754⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82347922619726600⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 2 (.split 4 (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 60968412116848633⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 57238222076031616⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 60968412116848633⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 57434216216754010⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 35372771331607415⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 31880691163003228⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87890069440679580⟩), (true, ⟨false, 11005664344655085⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84365738369573056⟩), (true, ⟨false, 7703959979013438⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 35372771331607415⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 32033736212862474⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87890069440679580⟩), (true, ⟨false, 11005664344655085⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83967592924427725⟩), (true, ⟨false, 7822444353639093⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 4 (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 60968412116848633⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 57625876895772227⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 60968412116848633⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 57813200836646661⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 35372771331607415⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 32183588704698924⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87890069440679580⟩), (true, ⟨false, 11005664344655085⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83570003558707260⟩), (true, ⟨false, 7933684554231713⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 35372771331607415⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 32330263963464209⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87890069440679580⟩), (true, ⟨false, 11005664344655085⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83172953024889314⟩), (true, ⟨false, 8037899306682012⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))) (.leaf ⟨⟨[(false, ⟨false, 84616892914265597⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p48_13 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_11 specTight_b0_p48 5
      { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_14 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 82603197977346824⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78917287506540786⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 2 (.split 4 (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 58226303116526775⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 54498094721044008⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 58226303116526775⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 54696865855076981⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 32699018720783825⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 29207317424442326⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85068433580366454⟩), (true, ⟨false, 8390904122959153⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81532912633054579⟩), (true, ⟨false, 5088275622242315⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 32699018720783825⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 29363257649600837⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85068433580366454⟩), (true, ⟨false, 8390904122959153⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81147764604924217⟩), (true, ⟨false, 5208296198909581⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 4 (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 58226303116526775⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 54891273860609373⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 58226303116526775⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 55081319825644307⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 32699018720783825⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 29515886399791173⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85068433580366454⟩), (true, ⟨false, 8390904122959153⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80763088129862382⟩), (true, ⟨false, 5318183884852823⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 32699018720783825⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 29665222242065480⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85068433580366454⟩), (true, ⟨false, 8390904122959153⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80378865747961148⟩), (true, ⟨false, 5418397851825779⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))) (.leaf ⟨⟨[(false, ⟨false, 81781939666883624⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p48_14 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_12 specTight_b0_p48 5
      { pL := ⟨193, 400⟩, pU := ⟨194, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_15 : SlimCountTree1011 := .split 0 t_b0_p48_13 t_b0_p48_14

private theorem ok_b0_p48_15 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_8 specTight_b0_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_15 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨193, 400⟩, pU := ⟨194, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p48_11_eq pc_b0_p48_12_eq ok_b0_p48_13 ok_b0_p48_14

private def t_b0_p48_16 : SlimCountTree1011 :=
  (.leaf ⟨⟨[(false, ⟨false, 81769499751744999⟩), (true, ⟨false, 72687460832637857⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)

private theorem ok_b0_p48_16 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_8 specTight_b0_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨107237, 4000000⟩, lamU := ⟨214474, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_17 : SlimCountTree1011 := .split 1 t_b0_p48_15 t_b0_p48_16

private theorem ok_b0_p48_17 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_8 specTight_b0_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_17 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨107237, 4000000⟩, lamU := ⟨214474, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_15 ok_b0_p48_16

private def t_b0_p48_18 : SlimCountTree1011 := .split 3 t_b0_p48_10 t_b0_p48_17

private theorem ok_b0_p48_18 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_8 specTight_b0_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_18 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_10 ok_b0_p48_17

private def t_b0_p48_19 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75371235050776442⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67935353700699637⟩), (true, ⟨false, 59058004216654094⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 78641822136010040⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74942278445391577⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 2 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 82100306639861979⟩), (true, ⟨false, 29884768841529280⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82100306639861979⟩), (true, ⟨false, 29884768841529280⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 54944278303070732⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 51618861953540907⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 54944278303070732⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 51811119118854006⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 29497877180713898⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 26322553204181802⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81692400276223391⟩), (true, ⟨false, 5259621587230798⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77403167023175554⟩), (true, ⟨false, 2167609398329706⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 29497877180713898⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 26473981640293246⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81692400276223391⟩), (true, ⟨false, 5259621587230798⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77032116723896449⟩), (true, ⟨false, 2241076289346554⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))) (.leaf ⟨⟨[(false, ⟨false, 78391293818177723⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70435452733705758⟩), (true, ⟨false, 65787795387557732⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 78178598534324566⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 78178598759459959⟩), (true, ⟨false, 26163776571319342⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78178598759459959⟩), (true, ⟨false, 26163776571319342⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 74456018828251230⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 75492069652919722⟩), (true, ⟨false, 66442337268885247⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p48_19 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_9 specTight_b0_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_20 : SlimCountTree1011 := .split 0 t_b0_p48_18 t_b0_p48_19

private theorem ok_b0_p48_20 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_20 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p48_8_eq pc_b0_p48_9_eq ok_b0_p48_18 ok_b0_p48_19

private def t_b0_p48_21 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74244579474663496⟩), (true, ⟨false, 57233555966924453⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1673391], [0, 0, 0, 3438695], [0, 0, 0, 5203998]⟩) (.active ⟨[0, 0, 0, 4998189], [0, 0, 0, 3232886], [0, 0, 0, 1467582], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(true, ⟨false, 37428593978002647⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 42249279294471349⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p48_21 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨107237, 2000000⟩, lamU := ⟨214474, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_22 : SlimCountTree1011 := .split 1 t_b0_p48_20 t_b0_p48_21

private theorem ok_b0_p48_22 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨107237, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_22 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨107237, 2000000⟩, lamU := ⟨214474, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_20 ok_b0_p48_21

private def t_b0_p48_23 : SlimCountTree1011 := .split 3 t_b0_p48_7 t_b0_p48_22

private theorem ok_b0_p48_23 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨107237, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_23 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨107237, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨107237, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_7 ok_b0_p48_22

private def t_b0_p48_24 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 25868275918270664⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11696398], [0, 0, 0, 10134316], [0, 0, 0, 8572235], [0, 0, 0, 7010154], [0, 0, 0, 5557703]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)

private theorem ok_b0_p48_24 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨107237, 1000000⟩, lamU := ⟨214474, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_25 : SlimCountTree1011 := .split 1 t_b0_p48_23 t_b0_p48_24

private theorem ok_b0_p48_25 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_25 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨107237, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨107237, 1000000⟩, lamU := ⟨214474, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_23 ok_b0_p48_24

private def t_b0_p48_26 : SlimCountTree1011 := .split 3 t_b0_p48_6 t_b0_p48_25

private theorem ok_b0_p48_26 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_26 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_6 ok_b0_p48_25

private def t_b0_p48_27 : SlimCountTree1011 :=
  (.split 1 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_27 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_27 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_28 : SlimCountTree1011 :=
  (.split 1 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63384978111805518⟩), (true, ⟨false, 71432692787262973⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 41489643358207971⟩), (true, ⟨false, 48349271381908959⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17795412], [0, 0, 0, 16213805], [0, 0, 0, 14632198], [0, 0, 0, 13050591], [0, 0, 0, 11468983]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24401653833149362⟩), (true, ⟨false, 34045587881858989⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36709947371708943⟩), (true, ⟨false, 59236462329299566⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14512715], [0, 0, 0, 13721912], [0, 0, 0, 12931108], [0, 0, 0, 12140304], [0, 0, 0, 11349501]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 18462561756850663⟩), (true, ⟨false, 49622907578547255⟩)], [(true, ⟨false, 49607021334258731⟩), (true, ⟨false, 49605675731914106⟩), (true, ⟨false, 49605561536879875⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 17839267], [0, 0, 0, 16257660], [0, 0, 0, 14676052], [0, 0, 0, 13094445], [0, 0, 0, 11512838]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 31367727686491223⟩), (true, ⟨false, 37684729053296128⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 27064652369753916⟩), (true, ⟨false, 48544722539845684⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p48_28 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨107237, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_29 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83934038206501476⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 66309563699130903⟩), (true, ⟨false, 70042450901387725⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63532926774997967⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11132815], [0, 0, 0, 10342011], [0, 0, 0, 9551208], [0, 0, 0, 8760404], [0, 0, 0, 7969600]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p48_29 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_8 specTight_b0_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_30 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 86020479067203754⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79239917892937947⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 2 (.split 4 (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 60968412116848633⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 57996185056848591⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 60968412116848633⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 58174826898985934⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 35372771331607415⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 32473772838304368⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87890069440679580⟩), (true, ⟨false, 11005664344655085⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82776424076103628⟩), (true, ⟨false, 8135266120191147⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 35372771331607415⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 32614128726386317⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87890069440679580⟩), (true, ⟨false, 11005664344655085⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82380398510707903⟩), (true, ⟨false, 8225926064875952⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 4 (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 60968412116848633⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 58349123019477939⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 60968412116848633⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 58519068414700781⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 35372771331607415⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 32751342253603845⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87890069440679580⟩), (true, ⟨false, 11005664344655085⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81984858939717908⟩), (true, ⟨false, 8309987387802882⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 35372771331607415⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 32885422183050162⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87890069440679580⟩), (true, ⟨false, 11005664344655085⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81589787069505989⟩), (true, ⟨false, 8387529072828796⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))) (.leaf ⟨⟨[(false, ⟨false, 81490354360847467⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p48_30 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_11 specTight_b0_p48 5
      { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_31 : SlimCountTree1011 :=
  (.split 3 (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73667344131919326⟩), (true, ⟨false, 25666888357703894⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 72192716509524025⟩), (true, ⟨false, 26178691247173208⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 2 (.split 4 (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 58226303116526775⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 55266999999046284⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 58226303116526775⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 55448311068491531⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 32699018720783825⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 29811281185169016⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85068433580366454⟩), (true, ⟨false, 8390904122959153⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79995079824514735⟩), (true, ⟨false, 5509276773564267⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 32699018720783825⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 29954078849247188⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85068433580366454⟩), (true, ⟨false, 8390904122959153⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79611712340355061⟩), (true, ⟨false, 5591057032904392⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 4 (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 58226303116526775⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 55625253228434783⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 58226303116526775⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 55797820056473581⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 32699018720783825⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 30093628716053066⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85068433580366454⟩), (true, ⟨false, 8390904122959153⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79228745022470950⟩), (true, ⟨false, 5664350270208997⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 32699018720783825⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 30229942375955950⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85068433580366454⟩), (true, ⟨false, 8390904122959153⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78846159944590334⟩), (true, ⟨false, 5730877658919087⟩)], [(true, ⟨false, 5727956779861465⟩), (true, ⟨false, 5727840173130745⟩), (true, ⟨false, 5727835455133938⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))) (.leaf ⟨⟨[(false, ⟨false, 78756688007530911⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p48_31 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_12 specTight_b0_p48 5
      { pL := ⟨193, 400⟩, pU := ⟨194, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_32 : SlimCountTree1011 := .split 0 t_b0_p48_30 t_b0_p48_31

private theorem ok_b0_p48_32 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_8 specTight_b0_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_32 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨193, 400⟩, pU := ⟨194, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p48_11_eq pc_b0_p48_12_eq ok_b0_p48_30 ok_b0_p48_31

private def t_b0_p48_33 : SlimCountTree1011 :=
  (.leaf ⟨⟨[(false, ⟨false, 75923936417962441⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)

private theorem ok_b0_p48_33 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_8 specTight_b0_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨107237, 4000000⟩, lamU := ⟨214474, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_34 : SlimCountTree1011 := .split 1 t_b0_p48_32 t_b0_p48_33

private theorem ok_b0_p48_34 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_8 specTight_b0_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_34 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨107237, 4000000⟩, lamU := ⟨214474, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_32 ok_b0_p48_33

private def t_b0_p48_35 : SlimCountTree1011 := .split 3 t_b0_p48_29 t_b0_p48_34

private theorem ok_b0_p48_35 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_8 specTight_b0_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_35 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_29 ok_b0_p48_34

private def t_b0_p48_36 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75371235050776442⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 58102748729686143⟩), (true, ⟨false, 61579977425046768⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 55532065294947735⟩), (true, ⟨false, 67404584428866376⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11071998], [0, 0, 0, 10294963], [0, 0, 0, 9517928], [0, 0, 0, 8740893], [0, 0, 0, 7963857]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p48_36 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_9 specTight_b0_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_36 = true := by
  prawitz_kernel_rfl

private def pc_b0_p48_37 : ProbSlabCache :=
  { n := 11, pL := ⟨194, 400⟩, pU := ⟨195, 400⟩,
    massTbl := [(⟨false, 738639122893947⟩, ⟨false, 779254393048530⟩), (⟨false, 7728687407841543⟩, ⟨false, 8072470265852245⟩), (⟨false, 36758391329978065⟩, ⟨false, 38011146397459620⟩), (⟨false, 104895897209937405⟩, ⟨false, 107390714579230500⟩), (⟨false, 199558048350612600⟩, ⟨false, 202269889595832300⟩), (⟨false, 265752913169352378⟩, ⟨false, 266682048612757470⟩), (⟨false, 251147171994538050⟩, ⟨false, 252789356429384544⟩), (⟨false, 168940885460958270⟩, ⟨false, 171755834507769930⟩), (⟨false, 79549834416082305⟩, ⟨false, 81688750558573620⟩), (⟨false, 24971954493074380⟩, ⟨false, 25901311152718485⟩), (⟨false, 4703455506462548⟩, ⟨false, 4927566511980585⟩), (⟨false, 402678891550633⟩, ⟨false, 426108855803200⟩)],
    cumHiTbl := [⟨false, 779254393048530⟩, ⟨false, 8851724658900775⟩, ⟨false, 46862871056360395⟩, ⟨false, 154253585635590895⟩, ⟨false, 356523475231423195⟩, ⟨false, 623205523844180665⟩, ⟨false, 874352695838719177⟩, ⟨false, 1043293581299677777⟩, ⟨false, 1122843415715760247⟩, ⟨false, 1147815370208834682⟩, ⟨false, 1152518825715297252⟩, ⟨false, 1152921504606847887⟩],
    cdfMidTbl := [⟨⟨false, 758699719611481⟩, ⟨false, 758699719611483⟩⟩, ⟨⟨false, 8657668333279437⟩, ⟨false, 8657668333279450⟩⟩, ⟨⟨false, 46038432210613182⟩, ⟨false, 46038432210613250⟩⟩, ⟨⟨false, 152177973438954957⟩, ⟨false, 152177973438955190⟩⟩, ⟨⟨false, 353094185301850167⟩, ⟨false, 353094185301850730⟩⟩, ⟨⟨false, 619320387200956539⟩, ⟨false, 619320387200957564⟩⟩, ⟨⟨false, 871296038146825851⟩, ⟨false, 871296038146827800⟩⟩, ⟨⟨false, 1041644540437307751⟩, ⟨false, 1041644540437310030⟩⟩, ⟨⟨false, 1122259585925139111⟩, ⟨false, 1122259585925141555⟩⟩, ⟨⟨false, 1147692880892508466⟩, ⟨false, 1147692880892510965⟩⟩, ⟨⟨false, 1152507261302390058⟩, ⟨false, 1152507261302392579⟩⟩, ⟨⟨false, 1152921504606845696⟩, ⟨false, 1152921504606848218⟩⟩] }

private theorem pc_b0_p48_37_eq :
    pc_b0_p48_37 = buildProbSlabCache specTight_b0_p48.n ⟨194, 400⟩ ⟨195, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p48_38 : ProbSlabCache :=
  { n := 11, pL := ⟨195, 400⟩, pU := ⟨196, 400⟩,
    massTbl := [(⟨false, 699957508996025⟩, ⟨false, 738639122893949⟩), (⟨false, 7397590144095239⟩, ⟨false, 7728687407841565⟩), (⟨false, 35537442849084990⟩, ⟨false, 36758391329978175⟩), (⟨false, 102431452917950805⟩, ⟨false, 104895897209937735⟩), (⟨false, 196829066391356520⟩, ⟨false, 199558048350613260⟩), (⟨false, 264754391263667844⟩, ⟨false, 265752913169353302⟩), (⟨false, 252789356429384082⟩, ⟨false, 254371866116073552⟩), (⟨false, 171755834507769600⟩, ⟨false, 174568927726717260⟩), (⟨false, 81688750558573455⟩, ⟨false, 83861543711854260⟩), (⟨false, 25901311152718375⟩, ⟨false, 26857618574384730⟩), (⟨false, 4927566511980563⟩, ⟨false, 5160875726058239⟩), (⟨false, 426108855803198⟩, ⟨false, 450771676607583⟩)],
    cumHiTbl := [⟨false, 738639122893949⟩, ⟨false, 8467326530735514⟩, ⟨false, 45225717860713689⟩, ⟨false, 150121615070651424⟩, ⟨false, 349679663421264684⟩, ⟨false, 615432576590617986⟩, ⟨false, 868221933020002530⟩, ⟨false, 1039977767527772460⟩, ⟨false, 1121666518086346080⟩, ⟨false, 1147567829239064565⟩, ⟨false, 1152495395751045150⟩, ⟨false, 1152921504606848350⟩],
    cdfMidTbl := [⟨⟨false, 719061888482260⟩, ⟨false, 719061888482261⟩⟩, ⟨⟨false, 8280639351470523⟩, ⟨false, 8280639351470546⟩⟩, ⟨⟨false, 44424609865265293⟩, ⟨false, 44424609865265371⟩⟩, ⟨⟨false, 148084456840036138⟩, ⟨false, 148084456840036381⟩⟩, ⟨⟨false, 346280056679329018⟩, ⟨false, 346280056679329591⟩⟩, ⟨⟨false, 611542333823653786⟩, ⟨false, 611542333823654821⟩⟩, ⟨⟨false, 865130476521529156⟩, ⟨false, 865130476521530653⟩⟩, ⟨⟨false, 1038293179621196206⟩, ⟨false, 1038293179621198033⟩⟩, ⟨⟨false, 1121064104941452676⟩, ⟨false, 1121064104941454668⟩⟩, ⟨⟨false, 1147440169978307011⟩, ⟨false, 1147440169978309058⟩⟩, ⟨⟨false, 1152483222022028296⟩, ⟨false, 1152483222022030365⟩⟩, ⟨⟨false, 1152921504606846039⟩, ⟨false, 1152921504606848109⟩⟩] }

private theorem pc_b0_p48_38_eq :
    pc_b0_p48_38 = buildProbSlabCache specTight_b0_p48.n ⟨195, 400⟩ ⟨196, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p48_39 : SlimCountTree1011 :=
  (.split 3 (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69796554076897975⟩), (true, ⟨false, 21925495483059636⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68374356172954909⟩), (true, ⟨false, 22434617595792337⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 2 (.split 4 (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 54944278303070732⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 51998973943615917⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 54944278303070732⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 52182427131031996⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 29497877180713898⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 26621967752441432⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81692400276223391⟩), (true, ⟨false, 5259621587230798⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76661407062561248⟩), (true, ⟨false, 2294943191185294⟩)], [(true, ⟨false, 2292797342271348⟩), (true, ⟨false, 2292634207510369⟩), (true, ⟨false, 2292621901465432⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 29497877180713898⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 26766531120641435⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81692400276223391⟩), (true, ⟨false, 5259621587230798⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76291019850968907⟩), (true, ⟨false, 2328649725063116⟩)], [(true, ⟨false, 2323146683442314⟩), (true, ⟨false, 2322513679263527⟩), (true, ⟨false, 2322440668620030⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 4 (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 54944278303070732⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 52361474058000907⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 54944278303070732⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 52536114665442419⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 29497877180713898⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75920936082445151⟩), (true, ⟨false, 26907690146682232⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81692400276223391⟩), (true, ⟨false, 5259621587230798⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76028832379033460⟩), (true, ⟨false, 2458914311396531⟩)], [(false, ⟨false, 76028832160546271⟩), (true, ⟨false, 2458914092909342⟩), (false, ⟨false, 76028832160546220⟩), (true, ⟨false, 2458914092909291⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 29497877180713898⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75551137335008800⟩), (true, ⟨false, 27045461708378092⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81692400276223391⟩), (true, ⟨false, 5259621587230798⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76028832372926680⟩), (true, ⟨false, 2868733320774631⟩)], [(false, ⟨false, 76028832160546269⟩), (true, ⟨false, 2868733108394220⟩), (false, ⟨false, 76028832160546220⟩), (true, ⟨false, 2868733108394171⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))) (.leaf ⟨⟨[(false, ⟨false, 75470037338918420⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p48_39 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_37 specTight_b0_p48 5
      { pL := ⟨194, 400⟩, pU := ⟨195, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_39 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_40 : SlimCountTree1011 :=
  (.split 3 (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65396960333881261⟩), (true, ⟨false, 17670596368503722⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64028126628794807⟩), (true, ⟨false, 18168147832713678⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 2 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 51132547733835784⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 48387235918333891⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 78178598759459959⟩), (true, ⟨false, 26163776571319342⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 25778830008047746⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 72429145705089947⟩), (true, ⟨false, 23060436535245888⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 78178598529521079⟩), (true, ⟨false, 1997405855137028⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 4 (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 51132547733835784⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 48567839233141405⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 4 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(true, ⟨false, 51132547733835784⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 48743990621012839⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 25778830008047746⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 72072213128416126⟩), (true, ⟨false, 23202299819295516⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 78178598529521079⟩), (true, ⟨false, 1997405855137028⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 4 (.split 1 (.leaf ⟨⟨[(true, ⟨false, 25778830008047746⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71715454265817761⟩), (true, ⟨false, 23340545408799043⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 78178598529521079⟩), (true, ⟨false, 1997405855137028⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.leaf ⟨⟨[(false, ⟨false, 71641154994401102⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p48_40 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_38 specTight_b0_p48 5
      { pL := ⟨195, 400⟩, pU := ⟨196, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_40 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_41 : SlimCountTree1011 := .split 0 t_b0_p48_39 t_b0_p48_40

private theorem ok_b0_p48_41 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_9 specTight_b0_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_41 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨194, 400⟩, pU := ⟨195, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨195, 400⟩, pU := ⟨196, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p48_37_eq pc_b0_p48_38_eq ok_b0_p48_39 ok_b0_p48_40

private def t_b0_p48_42 : SlimCountTree1011 :=
  (.leaf ⟨⟨[(false, ⟨false, 70047885180867908⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)

private theorem ok_b0_p48_42 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_9 specTight_b0_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨107237, 4000000⟩, lamU := ⟨214474, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_42 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_43 : SlimCountTree1011 := .split 1 t_b0_p48_41 t_b0_p48_42

private theorem ok_b0_p48_43 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_9 specTight_b0_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_43 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨107237, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨107237, 4000000⟩, lamU := ⟨214474, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_41 ok_b0_p48_42

private def t_b0_p48_44 : SlimCountTree1011 := .split 3 t_b0_p48_36 t_b0_p48_43

private theorem ok_b0_p48_44 :
    checkSlimSubtree1011Fast sqN_b0_p48 pc_b0_p48_9 specTight_b0_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_44 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_36 ok_b0_p48_43

private def t_b0_p48_45 : SlimCountTree1011 := .split 0 t_b0_p48_35 t_b0_p48_44

private theorem ok_b0_p48_45 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_45 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p48_8_eq pc_b0_p48_9_eq ok_b0_p48_35 ok_b0_p48_44

private def t_b0_p48_46 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 54090836030431533⟩), (true, ⟨false, 61157803449249977⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36992243097083665⟩), (true, ⟨false, 46863219073015970⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 49093132484490282⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 30560924389144892⟩), (true, ⟨false, 63059834485692549⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 57689064832860341⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11277422], [0, 0, 0, 9723351], [0, 0, 0, 8169281], [0, 0, 0, 6615210], [0, 0, 0, 5639857]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p48_46 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨107237, 2000000⟩, lamU := ⟨214474, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_46 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_47 : SlimCountTree1011 := .split 1 t_b0_p48_45 t_b0_p48_46

private theorem ok_b0_p48_47 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨107237, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_47 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨107237, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨107237, 2000000⟩, lamU := ⟨214474, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_45 ok_b0_p48_46

private def t_b0_p48_48 : SlimCountTree1011 := .split 3 t_b0_p48_28 t_b0_p48_47

private theorem ok_b0_p48_48 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨107237, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_48 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨107237, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨107237, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_28 ok_b0_p48_47

private def t_b0_p48_49 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)

private theorem ok_b0_p48_49 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨107237, 1000000⟩, lamU := ⟨214474, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_49 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_50 : SlimCountTree1011 := .split 1 t_b0_p48_48 t_b0_p48_49

private theorem ok_b0_p48_50 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_50 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨107237, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨107237, 1000000⟩, lamU := ⟨214474, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_48 ok_b0_p48_49

private def t_b0_p48_51 : SlimCountTree1011 := .split 3 t_b0_p48_27 t_b0_p48_50

private theorem ok_b0_p48_51 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_51 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_27 ok_b0_p48_50

private def t_b0_p48_52 : SlimCountTree1011 := .split 2 t_b0_p48_26 t_b0_p48_51

private theorem ok_b0_p48_52 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_52 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_26 ok_b0_p48_51

private def t_b0_p48_53 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 1 (.split 3 (.split 1 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 89580861407322530⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82183148514514122⟩), (true, ⟨false, 73118594338638961⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74407233643434290⟩), (true, ⟨false, 57388458660610134⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 42327719484528561⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 94345313287864627⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(true, ⟨false, 25943774523398271⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 25943774523398271⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .emptyThetaVar⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.split 1 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 89580861407322530⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76527331006169616⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 94345313287864627⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p48_53 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ } t_b0_p48_53 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_54 : SlimCountTree1011 := .split 3 t_b0_p48_52 t_b0_p48_53

private theorem ok_b0_p48_54 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      specTight_b0_p48.rootBoxShift t_b0_p48_54 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨107237, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨43963, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_52 ok_b0_p48_53

private def t_b0_p48_55 : SlimCountTree1011 :=
  (.split 3 (.split 2 (.split 3 (.split 1 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68026010042940362⟩), (true, ⟨false, 51624077467152773⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(true, ⟨false, 38216353743974268⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 86307522968207074⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 69176674252287285⟩), (true, ⟨false, 69176675094030688⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_55 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 6
      specTight_b0_p48.rootBoxShift t_b0_p48_55 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_56 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_56 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 7
      specTight_b0_p48.rootBoxShift t_b0_p48_56 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_57 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_57 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 8
      specTight_b0_p48.rootBoxShift t_b0_p48_57 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_58 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_58 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 9
      specTight_b0_p48.rootBoxShift t_b0_p48_58 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_59 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_59 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 10
      specTight_b0_p48.rootBoxShift t_b0_p48_59 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_60 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_60 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 11
      specTight_b0_p48.rootBoxShift t_b0_p48_60 = true := by
  prawitz_kernel_rfl

private def roots_b0_p48 : List SlimCountTree1011 :=
  [t_b0_p48_1, t_b0_p48_2, t_b0_p48_3, t_b0_p48_4, t_b0_p48_5, t_b0_p48_54, t_b0_p48_55, t_b0_p48_56, t_b0_p48_57, t_b0_p48_58, t_b0_p48_59, t_b0_p48_60]

private theorem roots_b0_p48_ok :
    checkSlimCountForest1011Fast specTight_b0_p48 roots_b0_p48 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p48_eq rc0_b0_p48_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p48_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p48_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p48_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p48_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p48_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p48_54
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p48_55
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p48_56
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p48_57
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p48_58
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p48_59
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p48_60
    (by decide)))))))))))))

theorem b0_p48_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p48 P H) :
    Real.sqrt (spec_b0_p48.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p48.n H - gaussianCDF (H / Real.sqrt (spec_b0_p48.n : ℝ))) ≤
      spec_b0_p48.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p48) (checkScalarTightSpec_sound tight_b0_p48_ok hyp) roots_b0_p48_ok

theorem b0_p48_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p48 P H) :
    Real.sqrt (spec_b0_p48.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p48.n H - gaussianCDF (H / Real.sqrt (spec_b0_p48.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p48) (checkScalarTightSpec_sound tight_b0_p48_ok hyp) (by prawitz_kernel_rfl) roots_b0_p48_ok

end BerryEsseen.Data.Compact10To11.N11

end
