module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_bn_p48 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨48, 100⟩, pU := ⟨49, 100⟩,
    lamMax := ⟨83631, 125000⟩, d0 := ⟨16299, 62500⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨2, 1⟩, rPos := ⟨21, 10⟩,
    outer0 := ⟨293873, 500000⟩, outer1 := ⟨305567, 500000⟩,
    hMinus := ⟨28062, 15625⟩, hPlus := ⟨28062, 15625⟩,
    dCap := ⟨56759, 40000⟩,
    bCharge := ⟨37829, 500000⟩, gCharge := ⟨5151067, 1000000⟩, hCharge := ⟨501951, 250000⟩,
    gapA := ⟨2969, 6250⟩, gapB := ⟨126031, 250000⟩,
    quads := [
    { a := ⟨false, 7887, 10000⟩, fPlus := ⟨false, 710897, 1000000⟩, fMinus := ⟨false, 656213, 1000000⟩, qBudget := ⟨395643, 1000000⟩ },
    { a := ⟨false, 104237, 125000⟩, fPlus := ⟨false, 710897, 1000000⟩, fMinus := ⟨false, 656213, 1000000⟩, qBudget := ⟨56927, 125000⟩ },
    { a := ⟨false, 31559, 40000⟩, fPlus := ⟨false, 711011, 1000000⟩, fMinus := ⟨false, 5251, 8000⟩, qBudget := ⟨395907, 1000000⟩ },
    { a := ⟨false, 417099, 500000⟩, fPlus := ⟨false, 711011, 1000000⟩, fMinus := ⟨false, 5251, 8000⟩, qBudget := ⟨113923, 250000⟩ },
    { a := ⟨false, 729163, 1000000⟩, fPlus := ⟨false, 356797, 500000⟩, fMinus := ⟨false, 16501, 25000⟩, qBudget := ⟨401913, 1000000⟩ },
    { a := ⟨false, 154397, 200000⟩, fPlus := ⟨false, 356797, 500000⟩, fMinus := ⟨false, 16501, 25000⟩, qBudget := ⟨461971, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 21137, 200000⟩, ⟨false, 39573, 250000⟩)),
    useAlloc := true }

private def specTight_bn_p48 : FiniteCountSpec :=
  { spec_bn_p48 with rhoLo := ⟨11, 10⟩, thetaHiOpt := (some ⟨92990738, 1000000000⟩) }

private theorem tight_bn_p48_ok :
    checkScalarTightSpec spec_bn_p48 ⟨1000600140, 1000000000⟩ ⟨11, 10⟩
      (some ⟨92990738, 1000000000⟩) [⟨28235518, 1000000000⟩, ⟨25796112, 1000000000⟩, ⟨25605135, 1000000000⟩, ⟨25590133, 1000000000⟩] = true := by
  decide +kernel

private def sqN_bn_p48 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_bn_p48_eq :
    sqN_bn_p48 = sqrtCheckedF (DInterval.ofNat specTight_bn_p48.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p48 : ProbSlabCache :=
  { n := 11, pL := ⟨48, 100⟩, pU := ⟨49, 100⟩,
    massTbl := [(⟨false, 699957508996025⟩, ⟨false, 866635589296824⟩), (⟨false, 7397590144095239⟩, ⟨false, 8799684445167748⟩), (⟨false, 35537442849084990⟩, ⟨false, 40613928208466525⟩), (⟨false, 102431452917950805⟩, ⟨false, 112469339654215005⟩), (⟨false, 196829066391356520⟩, ⟨false, 207635703977012190⟩), (⟨false, 264754391263667844⟩, ⟨false, 268329217447216002⟩), (⟨false, 247688508412814238⟩, ⟨false, 254371866116073552⟩), (⟨false, 163311104448009210⟩, ⟨false, 174568927726717260⟩), (⟨false, 75374355899081250⟩, ⟨false, 83861543711854260⟩), (⟨false, 23192109507409590⟩, ⟨false, 26857618574384730⟩), (⟨false, 4281620216752538⟩, ⟨false, 5160875726058239⟩), (⟨false, 359296801405807⟩, ⟨false, 450771676607583⟩)],
    cumHiTbl := [⟨false, 866635589296824⟩, ⟨false, 9666320034464572⟩, ⟨false, 50280248242931097⟩, ⟨false, 162749587897146102⟩, ⟨false, 370385291874158292⟩, ⟨false, 638714509321374294⟩, ⟨false, 886403017734188994⟩, ⟨false, 1049714122182198534⟩, ⟨false, 1125088478081279949⟩, ⟨false, 1148280587588689649⟩, ⟨false, 1152562207805442209⟩, ⟨false, 1152921504606848018⟩],
    cdfMidTbl := [⟨⟨false, 779254393048528⟩, ⟨false, 779254393048530⟩⟩, ⟨⟨false, 8851724658900762⟩, ⟨false, 8851724658900775⟩⟩, ⟨⟨false, 46862871056360272⟩, ⟨false, 46862871056360395⟩⟩, ⟨⟨false, 154253585635590607⟩, ⟨false, 154253585635590895⟩⟩, ⟨⟨false, 356523475231422577⟩, ⟨false, 356523475231423195⟩⟩, ⟨⟨false, 623205523844179585⟩, ⟨false, 623205523844180665⟩⟩, ⟨⟨false, 874352695838717635⟩, ⟨false, 874352695838719177⟩⟩, ⟨⟨false, 1043293581299675905⟩, ⟨false, 1043293581299677777⟩⟩, ⟨⟨false, 1122843415715758210⟩, ⟨false, 1122843415715760247⟩⟩, ⟨⟨false, 1147815370208832590⟩, ⟨false, 1147815370208834682⟩⟩, ⟨⟨false, 1152518825715295138⟩, ⟨false, 1152518825715297252⟩⟩, ⟨⟨false, 1152921504606845771⟩, ⟨false, 1152921504606847887⟩⟩] }

private theorem rc0_bn_p48_eq :
    rc0_bn_p48 = buildProbSlabCache specTight_bn_p48.n
      specTight_bn_p48.rootBoxShift.pL specTight_bn_p48.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p48_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p48_1 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 0
      specTight_bn_p48.rootBoxShift t_bn_p48_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p48_2 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 1
      specTight_bn_p48.rootBoxShift t_bn_p48_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p48_3 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 2
      specTight_bn_p48.rootBoxShift t_bn_p48_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p48_4 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 3
      specTight_bn_p48.rootBoxShift t_bn_p48_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_5 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 127427923295140861⟩), (true, ⟨false, 127427923295140861⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 131994664055241331⟩), (true, ⟨false, 131994664055241331⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p48_5 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 4
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨83631, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_6 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p48_6 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 4
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_7 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 108354041450567407⟩), (true, ⟨false, 108354041450567407⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 71550860929691844⟩), (true, ⟨false, 31577401362289553⟩)], [(false, ⟨false, 71267562324466919⟩), (false, ⟨false, 71225267278145437⟩), (false, ⟨false, 71218930054398508⟩)], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52318124762427892⟩), (true, ⟨false, 91652601494658085⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 57702553347190440⟩), (true, ⟨false, 19461126342989092⟩)], [(false, ⟨false, 56562336398389915⟩), (false, ⟨false, 56338888671655604⟩), (false, ⟨false, 56294358439530234⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41506586014833399⟩), (true, ⟨false, 78789492972356079⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 13899824815900115⟩), (true, ⟨false, 56401887940871974⟩)], [(true, ⟨false, 54256963545481270⟩), (true, ⟨false, 53862060350417093⟩), (true, ⟨false, 53787011105243156⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 57094823577733714⟩), (true, ⟨false, 12801695748443978⟩)], [(false, ⟨false, 54731927825951013⟩), (false, ⟨false, 54034718391766883⟩), (false, ⟨false, 53820315713919900⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 35477562491546101⟩), (true, ⟨false, 81417805721482144⟩)], [(true, ⟨false, 81087794998615391⟩), (true, ⟨false, 81047535946116701⟩), (true, ⟨false, 81042607117931173⟩)], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 17465215037742487⟩), (true, ⟨false, 64751048688059160⟩)], [(true, ⟨false, 62881976858097657⟩), (true, ⟨false, 62543270746031894⟩), (true, ⟨false, 62480506860972642⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 28608035998224573⟩), (true, ⟨false, 77746493462318437⟩)], [(true, ⟨false, 76673408560377269⟩), (true, ⟨false, 76514776628248268⟩), (true, ⟨false, 76491120056605566⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 39628800623508631⟩), (true, ⟨false, 839013006560692⟩)], [(false, ⟨false, 38030449404466649⟩), (true, ⟨false, 200036287⟩), (false, ⟨false, 38030449023390022⟩), (true, ⟨false, 46⟩), (false, ⟨false, 38030449023389933⟩), (true, ⟨false, 0⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 25139339402200723⟩), (true, ⟨false, 69028028254652850⟩)], [(true, ⟨false, 68083238954857345⟩), (true, ⟨false, 67948609109754586⟩), (true, ⟨false, 67929248796944015⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 18461811146012290⟩), (true, ⟨false, 65186124854294491⟩)], [(true, ⟨false, 63458492725238866⟩), (true, ⟨false, 63150492009015504⟩), (true, ⟨false, 63094458541564470⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))))

private theorem ok_bn_p48_7 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 4
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_8 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1153094031759215⟩), (true, ⟨false, 46918635895629742⟩)], [(false, ⟨false, 274919039⟩), (true, ⟨false, 45303716900655892⟩), (false, ⟨false, 64⟩), (true, ⟨false, 45303716515629200⟩), (false, ⟨false, 0⟩), (true, ⟨false, 45303716515629110⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 10882409626512025⟩), (true, ⟨false, 60574521871460286⟩)], [(true, ⟨false, 57774858154543037⟩), (false, ⟨false, 10345624509646431⟩), (true, ⟨false, 57131010122656356⟩), (false, ⟨false, 10198110148789561⟩), (true, ⟨false, 56976788152877321⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 21918965472441736⟩), (true, ⟨false, 73930927594172525⟩)], [(true, ⟨false, 71995277782762634⟩), (true, ⟨false, 71647671953975118⟩), (true, ⟨false, 71584065924680028⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward) (.leaf ⟨⟨[(false, ⟨false, 13199928491502910⟩), (true, ⟨false, 62502234848416586⟩)], [(true, ⟨false, 59728979999932984⟩), (true, ⟨false, 59121587669069753⟩), (false, ⟨false, 13106320905345287⟩), (true, ⟨false, 58983428855936073⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) .leafJointInward))

private theorem ok_bn_p48_8 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 4
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_9 : SlimCountTree1011 := .split 1 t_bn_p48_7 t_bn_p48_8

private theorem ok_bn_p48_9 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 4
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_9 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_7 ok_bn_p48_8

private def t_bn_p48_10 : SlimCountTree1011 := .split 3 t_bn_p48_6 t_bn_p48_9

private theorem ok_bn_p48_10 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 4
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_10 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_6 ok_bn_p48_9

private def t_bn_p48_11 : SlimCountTree1011 := .split 1 t_bn_p48_5 t_bn_p48_10

private theorem ok_bn_p48_11 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 4
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨83631, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_11 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨83631, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_5 ok_bn_p48_10

private def t_bn_p48_12 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p48_12 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 4
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 250000⟩, lamU := ⟨167262, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_12 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_13 : SlimCountTree1011 := .split 1 t_bn_p48_11 t_bn_p48_12

private theorem ok_bn_p48_13 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 4
      specTight_bn_p48.rootBoxShift t_bn_p48_13 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨83631, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 250000⟩, lamU := ⟨167262, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_11 ok_bn_p48_12

private def t_bn_p48_14 : SlimCountTree1011 :=
  .leafRhoVariance

private theorem ok_bn_p48_14 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨83631, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_14 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_15 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 156654278244914831⟩), (true, ⟨false, 156654278244914831⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 158841614703784039⟩), (true, ⟨false, 158841614703784039⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 151398864505674201⟩), (true, ⟨false, 151398864505674201⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 153724422512256741⟩), (true, ⟨false, 153724422512256741⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p48_15 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 2000000⟩, lamU := ⟨250893, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_16 : SlimCountTree1011 :=
  (.split 0 (.leaf ⟨⟨[(false, ⟨false, 152534555044763050⟩), (true, ⟨false, 152534555044763050⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 142425016693578197⟩), (true, ⟨false, 142425016693578197⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))

private theorem ok_bn_p48_16 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_17 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 157404210718933968⟩), (true, ⟨false, 157404210718933968⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 161048504963529535⟩), (true, ⟨false, 161048504963529535⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 103554479754858928⟩), (true, ⟨false, 62414961434712332⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105478230629146035⟩), (true, ⟨false, 63752348017542475⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62283224377030451⟩), (true, ⟨false, 12169482925783910⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56149067834996768⟩), (true, ⟨false, 37172710526950799⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 103734600665753014⟩), (true, ⟨false, 62105903901171561⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100348618998385509⟩), (true, ⟨false, 56888631945857428⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 81656293076795943⟩), (true, ⟨false, 120532937945858702⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 82723486004066146⟩), (true, ⟨false, 122318148820269477⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78654343624222702⟩), (true, ⟨false, 120354634876644680⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 83150699626067186⟩), (true, ⟨false, 122271717714845253⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 149131728450237577⟩), (true, ⟨false, 149131728450237577⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 156070199699886075⟩), (true, ⟨false, 156070199699886075⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 94879003855423241⟩), (true, ⟨false, 54669793237281030⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 100124941507805944⟩), (true, ⟨false, 58855080076863078⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 96701493706499840⟩), (true, ⟨false, 53644727287495693⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 96058610379098362⟩), (true, ⟨false, 55212773733518261⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92590495723251820⟩), (true, ⟨false, 50011392656118607⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 75295916036697556⟩), (true, ⟨false, 112915858562250048⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81339660615218376⟩), (true, ⟨false, 119690595073402681⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_17 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_17 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_18 : SlimCountTree1011 := .split 3 t_bn_p48_16 t_bn_p48_17

private theorem ok_bn_p48_18 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_18 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_16 ok_bn_p48_17

private def t_bn_p48_19 : SlimCountTree1011 := .split 1 t_bn_p48_15 t_bn_p48_18

private theorem ok_bn_p48_19 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 1000000⟩, lamU := ⟨167262, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_19 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 2000000⟩, lamU := ⟨250893, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_15 ok_bn_p48_18

private def pc_bn_p48_20 : ProbSlabCache :=
  { n := 11, pL := ⟨96, 200⟩, pU := ⟨97, 200⟩,
    massTbl := [(⟨false, 779254393048528⟩, ⟨false, 866635589296824⟩), (⟨false, 8072470265852234⟩, ⟨false, 8799684445167748⟩), (⟨false, 38011146397459510⟩, ⟨false, 40613928208466525⟩), (⟨false, 107390714579230335⟩, ⟨false, 112469339654215005⟩), (⟨false, 202269889595831970⟩, ⟨false, 207635703977012190⟩), (⟨false, 266682048612757008⟩, ⟨false, 268329217447216002⟩), (⟨false, 247688508412814238⟩, ⟨false, 251147171994538512⟩), (⟨false, 163311104448009210⟩, ⟨false, 168940885460958600⟩), (⟨false, 75374355899081250⟩, ⟨false, 79549834416082470⟩), (⟨false, 23192109507409590⟩, ⟨false, 24971954493074435⟩), (⟨false, 4281620216752538⟩, ⟨false, 4703455506462570⟩), (⟨false, 359296801405807⟩, ⟨false, 402678891550635⟩)],
    cumHiTbl := [⟨false, 866635589296824⟩, ⟨false, 9666320034464572⟩, ⟨false, 50280248242931097⟩, ⟨false, 162749587897146102⟩, ⟨false, 370385291874158292⟩, ⟨false, 638714509321374294⟩, ⟨false, 886403017734188994⟩, ⟨false, 1049714122182198534⟩, ⟨false, 1125088478081279949⟩, ⟨false, 1148280587588689649⟩, ⟨false, 1152562207805442209⟩, ⟨false, 1152921504606848018⟩],
    cdfMidTbl := [⟨⟨false, 821889884318394⟩, ⟨false, 821889884318396⟩⟩, ⟨⟨false, 9251224301748111⟩, ⟨false, 9251224301748124⟩⟩, ⟨⟨false, 48547396827446991⟩, ⟨false, 48547396827447114⟩⟩, ⟨⟨false, 158462777950054161⟩, ⟨false, 158462777950054449⟩⟩, ⟨⟨false, 363425759173852761⟩, ⟨false, 363425759173853709⟩⟩, ⟨⟨false, 630966810027333165⟩, ⟨false, 630966810027334575⟩⟩, ⟨⟨false, 880413297054974145⟩, ⟨false, 880413297054976017⟩⟩, ⟨⟨false, 1046538804288703155⟩, ⟨false, 1046538804288705687⟩⟩, ⟨⟨false, 1123983787129547895⟩, ⟨false, 1123983787129550592⟩⟩, ⟨⟨false, 1148052839767684830⟩, ⟨false, 1148052839767687582⟩⟩, ⟨⟨false, 1152541078568806015⟩, ⟨false, 1152541078568808778⟩⟩, ⟨⟨false, 1152921504606845711⟩, ⟨false, 1152921504606848476⟩⟩] }

private theorem pc_bn_p48_20_eq :
    pc_bn_p48_20 = buildProbSlabCache specTight_bn_p48.n ⟨96, 200⟩ ⟨97, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p48_21 : ProbSlabCache :=
  { n := 11, pL := ⟨97, 200⟩, pU := ⟨98, 200⟩,
    massTbl := [(⟨false, 699957508996025⟩, ⟨false, 779254393048530⟩), (⟨false, 7397590144095239⟩, ⟨false, 8072470265852245⟩), (⟨false, 35537442849084990⟩, ⟨false, 38011146397459620⟩), (⟨false, 102431452917950805⟩, ⟨false, 107390714579230500⟩), (⟨false, 196829066391356520⟩, ⟨false, 202269889595832300⟩), (⟨false, 264754391263667844⟩, ⟨false, 266682048612757470⟩), (⟨false, 251147171994538050⟩, ⟨false, 254371866116073552⟩), (⟨false, 168940885460958270⟩, ⟨false, 174568927726717260⟩), (⟨false, 79549834416082305⟩, ⟨false, 83861543711854260⟩), (⟨false, 24971954493074380⟩, ⟨false, 26857618574384730⟩), (⟨false, 4703455506462548⟩, ⟨false, 5160875726058239⟩), (⟨false, 402678891550633⟩, ⟨false, 450771676607583⟩)],
    cumHiTbl := [⟨false, 779254393048530⟩, ⟨false, 8851724658900775⟩, ⟨false, 46862871056360395⟩, ⟨false, 154253585635590895⟩, ⟨false, 356523475231423195⟩, ⟨false, 623205523844180665⟩, ⟨false, 874352695838719177⟩, ⟨false, 1043293581299677777⟩, ⟨false, 1122843415715760247⟩, ⟨false, 1147815370208834682⟩, ⟨false, 1152518825715297252⟩, ⟨false, 1152921504606847887⟩],
    cdfMidTbl := [⟨⟨false, 738639122893947⟩, ⟨false, 738639122893949⟩⟩, ⟨⟨false, 8467326530735490⟩, ⟨false, 8467326530735514⟩⟩, ⟨⟨false, 45225717860713555⟩, ⟨false, 45225717860713689⟩⟩, ⟨⟨false, 150121615070650960⟩, ⟨false, 150121615070651424⟩⟩, ⟨⟨false, 349679663421263560⟩, ⟨false, 349679663421264684⟩⟩, ⟨⟨false, 615432576590615938⟩, ⟨false, 615432576590617986⟩⟩, ⟨⟨false, 868221933020000020⟩, ⟨false, 868221933020002530⟩⟩, ⟨⟨false, 1039977767527769620⟩, ⟨false, 1039977767527772460⟩⟩, ⟨⟨false, 1121666518086343075⟩, ⟨false, 1121666518086346080⟩⟩, ⟨⟨false, 1147567829239061450⟩, ⟨false, 1147567829239064565⟩⟩, ⟨⟨false, 1152495395751042013⟩, ⟨false, 1152495395751045150⟩⟩, ⟨⟨false, 1152921504606845211⟩, ⟨false, 1152921504606848350⟩⟩] }

private theorem pc_bn_p48_21_eq :
    pc_bn_p48_21 = buildProbSlabCache specTight_bn_p48.n ⟨97, 200⟩ ⟨98, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p48_22 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 156654278244914831⟩), (true, ⟨false, 156654278244914831⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 156654278244914831⟩), (true, ⟨false, 156654278244914831⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 119279023556198906⟩), (true, ⟨false, 86462788073322946⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100795716139284074⟩), (true, ⟨false, 130934275934397644⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 117823049308542377⟩), (true, ⟨false, 84836897982879425⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100228245331830905⟩), (true, ⟨false, 130124795133195461⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 119279023556198906⟩), (true, ⟨false, 86462788073322946⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100795716139284074⟩), (true, ⟨false, 130934275934397644⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 117823049308542377⟩), (true, ⟨false, 84836897982879425⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100228245331830905⟩), (true, ⟨false, 130124795133195461⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_22 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨167262, 2000000⟩, lamU := ⟨250893, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_22 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_23 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[(false, ⟨false, 154594226113779072⟩), (true, ⟨false, 154594226113779072⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 116357563220752401⟩), (true, ⟨false, 83225740847686988⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99615931640460173⟩), (true, ⟨false, 129271303652256740⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 114774466016464435⟩), (true, ⟨false, 81532060315399901⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 98857586403736954⟩), (true, ⟨false, 128263753811762334⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 116357563220752401⟩), (true, ⟨false, 83225740847686988⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99615931640460173⟩), (true, ⟨false, 129271303652256740⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 114883483524114122⟩), (true, ⟨false, 81629990584485055⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 98959086269885077⟩), (true, ⟨false, 128374075906076707⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_23 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨167262, 2000000⟩, lamU := ⟨250893, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_24 : SlimCountTree1011 := .split 0 t_bn_p48_22 t_bn_p48_23

private theorem ok_bn_p48_24 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 2000000⟩, lamU := ⟨250893, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_24 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨167262, 2000000⟩, lamU := ⟨250893, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨167262, 2000000⟩, lamU := ⟨250893, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_22 ok_bn_p48_23

private def t_bn_p48_25 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 156654278244914831⟩), (true, ⟨false, 156654278244914831⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 119562834077524536⟩), (true, ⟨false, 86783236859671422⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101376794426486694⟩), (true, ⟨false, 131327802811415535⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 158841614703784039⟩), (true, ⟨false, 158841614703784039⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 154594226113779072⟩), (true, ⟨false, 154594226113779072⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 156769820330329007⟩), (true, ⟨false, 156769820330329007⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 156769820330329007⟩), (true, ⟨false, 156769820330329007⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p48_25 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 2000000⟩, lamU := ⟨250893, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_25 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_26 : SlimCountTree1011 := .split 3 t_bn_p48_24 t_bn_p48_25

private theorem ok_bn_p48_26 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 2000000⟩, lamU := ⟨250893, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_26 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 2000000⟩, lamU := ⟨250893, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 2000000⟩, lamU := ⟨250893, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_24 ok_bn_p48_25

private def t_bn_p48_27 : SlimCountTree1011 :=
  (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 113474220802442505⟩), (true, ⟨false, 76032301007210104⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 91046529762588923⟩), (true, ⟨false, 126149906955641355⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 91046529762588923⟩), (true, ⟨false, 126149906955641355⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 86853672336699447⟩), (true, ⟨false, 124249404696984523⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 86853672336699447⟩), (true, ⟨false, 124249404696984523⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 90550716402878472⟩), (true, ⟨false, 125375489610193419⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90550716402878472⟩), (true, ⟨false, 125375489610193419⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 86390137752278728⟩), (true, ⟨false, 123491454779418233⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 86390137752278728⟩), (true, ⟨false, 123491454779418233⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 113474220802442505⟩), (true, ⟨false, 76032301007210104⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 91046529762588923⟩), (true, ⟨false, 126149906955641355⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 86853672336699447⟩), (true, ⟨false, 124249404696984523⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 90550716402878472⟩), (true, ⟨false, 125375489610193419⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 86390137752278728⟩), (true, ⟨false, 123491454779418233⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_27 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨501786, 4000000⟩, lamU := ⟨585417, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_27 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_28 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 106555503320456798⟩), (true, ⟨false, 64916728674144603⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 105266050142311508⟩), (true, ⟨false, 63662405481761493⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 106929866585283382⟩), (true, ⟨false, 65317427662095802⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55457688383629099⟩), (true, ⟨false, 70465486675330013⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 46616694692557538⟩), (true, ⟨false, 100059036432237332⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 46616694692557538⟩), (true, ⟨false, 100059036432237332⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49102565485208039⟩), (true, ⟨false, 64709429318335645⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 40395763751903385⟩), (true, ⟨false, 96027198876482800⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40395763751903385⟩), (true, ⟨false, 96027198876482800⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 54900961229492206⟩), (true, ⟨false, 69545718881470875⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 46419800885530409⟩), (true, ⟨false, 99444838760559370⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 46419800885530409⟩), (true, ⟨false, 99444838760559370⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 48561625122284536⟩), (true, ⟨false, 63785493147443883⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 40240221907953715⟩), (true, ⟨false, 95438085306237659⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40240221907953715⟩), (true, ⟨false, 95438085306237659⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55457688383629099⟩), (true, ⟨false, 70465486675330013⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 46616694692557538⟩), (true, ⟨false, 100059036432237332⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49102565485208039⟩), (true, ⟨false, 64709429318335645⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40395763751903385⟩), (true, ⟨false, 96027198876482800⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 54900961229492206⟩), (true, ⟨false, 69545718881470875⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 46419800885530409⟩), (true, ⟨false, 99444838760559370⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 48561625122284536⟩), (true, ⟨false, 63785493147443883⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40240221907953715⟩), (true, ⟨false, 95438085306237659⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p48_28 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨585417, 4000000⟩, lamU := ⟨669048, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_29 : SlimCountTree1011 := .split 1 t_bn_p48_27 t_bn_p48_28

private theorem ok_bn_p48_29 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_29 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨501786, 4000000⟩, lamU := ⟨585417, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨585417, 4000000⟩, lamU := ⟨669048, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_27 ok_bn_p48_28

private def t_bn_p48_30 : SlimCountTree1011 :=
  (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 110939690254668473⟩), (true, ⟨false, 73526284836718200⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 89722960322815918⟩), (true, ⟨false, 124239776428166354⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90009696953712585⟩), (true, ⟨false, 124556619216998097⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 85661538994518194⟩), (true, ⟨false, 122444050295059212⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85881228570273943⟩), (true, ⟨false, 122688785002061667⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 89388490168373226⟩), (true, ⟨false, 123654590077816155⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 83102757984959314⟩), (true, ⟨false, 119365318343981561⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85327254345066920⟩), (true, ⟨false, 121841654254306555⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 110939690254668473⟩), (true, ⟨false, 73526284836718200⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 90009696953712585⟩), (true, ⟨false, 124556619216998097⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85881228570273943⟩), (true, ⟨false, 122688785002061667⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 89423775732830729⟩), (true, ⟨false, 123693565401439579⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85327254345066920⟩), (true, ⟨false, 121841654254306555⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_30 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨501786, 4000000⟩, lamU := ⟨585417, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_30 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_31 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 103932173920995306⟩), (true, ⟨false, 62366471510784208⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102553996662298771⟩), (true, ⟨false, 61029077632655263⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 104283812667997471⟩), (true, ⟨false, 62745084428196254⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 54296793357202824⟩), (true, ⟨false, 68579655416942422⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 4 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 46031307636278465⟩), (true, ⟨false, 98608735696177685⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 46176350764339407⟩), (true, ⟨false, 98783231553262539⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 150331741468229657⟩), (true, ⟨false, 41643226845054136⟩)], [(false, ⟨false, 150331740828696141⟩), (true, ⟨false, 41643226205520620⟩), (false, ⟨false, 150331740828695990⟩), (true, ⟨false, 41643226205520469⟩)], (.emptyJointCubics [0, 1, 1])⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47972101229185642⟩), (true, ⟨false, 62813991262462391⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 39954484576566512⟩), (true, ⟨false, 94698404943953450⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40037961872282236⟩), (true, ⟨false, 94800709714660461⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 53645375503609745⟩), (true, ⟨false, 67567330419361393⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45886654830958040⟩), (true, ⟨false, 98074427137599961⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47334105239763278⟩), (true, ⟨false, 61794859393973008⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 37854636370635970⟩), (true, ⟨false, 91742607186352475⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39789300045537401⟩), (true, ⟨false, 94115268529789876⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 54296793357202824⟩), (true, ⟨false, 68579655416942422⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 46176349757397582⟩), (true, ⟨false, 98783231553262539⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47972101229185642⟩), (true, ⟨false, 62813991262462391⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40037961872282236⟩), (true, ⟨false, 94800709714660461⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81290720114353469⟩), (true, ⟨false, 119959033208649926⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47334105239763278⟩), (true, ⟨false, 61794859393973008⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39789300045537401⟩), (true, ⟨false, 94115268529789876⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p48_31 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨585417, 4000000⟩, lamU := ⟨669048, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_31 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_32 : SlimCountTree1011 := .split 1 t_bn_p48_30 t_bn_p48_31

private theorem ok_bn_p48_32 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_32 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨501786, 4000000⟩, lamU := ⟨585417, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨585417, 4000000⟩, lamU := ⟨669048, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_30 ok_bn_p48_31

private def t_bn_p48_33 : SlimCountTree1011 := .split 0 t_bn_p48_29 t_bn_p48_32

private theorem ok_bn_p48_33 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_33 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_29 ok_bn_p48_32

private def t_bn_p48_34 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 113474220802442505⟩), (true, ⟨false, 76032301007210104⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92901416635054091⟩), (true, ⟨false, 127684815660848786⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 113474220802442505⟩), (true, ⟨false, 76032301007210104⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92901416635054091⟩), (true, ⟨false, 127684815660848786⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 106929866585283382⟩), (true, ⟨false, 65317427662095802⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105478230629146035⟩), (true, ⟨false, 63752348017542475⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102052093690375433⟩), (true, ⟨false, 58485594094462418⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 105266050142311508⟩), (true, ⟨false, 63662405481761493⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 82723486004066146⟩), (true, ⟨false, 122318148820269477⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78654343624222702⟩), (true, ⟨false, 120354634876644680⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 82291322097123235⟩), (true, ⟨false, 121576697723453693⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78252683142009118⟩), (true, ⟨false, 119629716312799545⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 83931368788205596⟩), (true, ⟨false, 123401433509130911⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83494494079989271⟩), (true, ⟨false, 122657953780410414⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_34 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_35 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 110939690254668473⟩), (true, ⟨false, 73526284836718200⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 91816541310784148⟩), (true, ⟨false, 126053658112607590⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 110939690254668473⟩), (true, ⟨false, 73526284836718200⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 91816541310784148⟩), (true, ⟨false, 126053658112607590⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 104283812667997471⟩), (true, ⟨false, 62745084428196254⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 103932173920995306⟩), (true, ⟨false, 62366471510784208⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102553996662298771⟩), (true, ⟨false, 61029077632655263⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81813632511379378⟩), (true, ⟨false, 120790239955241373⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77805348929130409⟩), (true, ⟨false, 118859485867377885⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 82484485198193425⟩), (true, ⟨false, 121036049027024027⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 83012096024410861⟩), (true, ⟨false, 121869402443507396⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82484485198193425⟩), (true, ⟨false, 121036049027024027⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_35 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_35 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_36 : SlimCountTree1011 := .split 0 t_bn_p48_34 t_bn_p48_35

private theorem ok_bn_p48_36 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_36 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_34 ok_bn_p48_35

private def t_bn_p48_37 : SlimCountTree1011 := .split 3 t_bn_p48_33 t_bn_p48_36

private theorem ok_bn_p48_37 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_37 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_33 ok_bn_p48_36

private def t_bn_p48_38 : SlimCountTree1011 := .split 1 t_bn_p48_26 t_bn_p48_37

private theorem ok_bn_p48_38 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 1000000⟩, lamU := ⟨167262, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_38 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 2000000⟩, lamU := ⟨250893, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 2000000⟩, lamU := ⟨334524, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_26 ok_bn_p48_37

private def t_bn_p48_39 : SlimCountTree1011 := .split 3 t_bn_p48_19 t_bn_p48_38

private theorem ok_bn_p48_39 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 1000000⟩, lamU := ⟨167262, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_39 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 1000000⟩, lamU := ⟨167262, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 1000000⟩, lamU := ⟨167262, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_19 ok_bn_p48_38

private def t_bn_p48_40 : SlimCountTree1011 := .split 1 t_bn_p48_14 t_bn_p48_39

private theorem ok_bn_p48_40 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨83631, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_40 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨83631, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 1000000⟩, lamU := ⟨167262, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_14 ok_bn_p48_39

private def t_bn_p48_41 : SlimCountTree1011 :=
  (.split 1 .leafRhoVariance (.split 3 (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 158841614639900906⟩), (true, ⟨false, 158841614639900906⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 156769821277961222⟩), (true, ⟨false, 156769821277961222⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 113474220802442505⟩), (true, ⟨false, 76032301007210104⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92901416635054091⟩), (true, ⟨false, 127684815660848786⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 161048504963529535⟩), (true, ⟨false, 161048504963529535⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 106929866585283382⟩), (true, ⟨false, 65317427662095802⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84678966353169965⟩), (true, ⟨false, 123927136287083867⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 110939690254668473⟩), (true, ⟨false, 73526284836718200⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 91816541310784148⟩), (true, ⟨false, 126053658112607590⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 158964739542147739⟩), (true, ⟨false, 158964739542147739⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 104283812667997471⟩), (true, ⟨false, 62745084428196254⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83719304690642526⟩), (true, ⟨false, 122360554901204214⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 163422375402017299⟩), (true, ⟨false, 163422375402017299⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 163422375402017299⟩), (true, ⟨false, 163422375402017299⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_41 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨83631, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_41 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_42 : SlimCountTree1011 := .split 3 t_bn_p48_40 t_bn_p48_41

private theorem ok_bn_p48_42 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨83631, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_42 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨83631, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨83631, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_40 ok_bn_p48_41

private def t_bn_p48_43 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 80372974246623181⟩), (true, ⟨false, 38556156391189407⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89694287442329040⟩), (true, ⟨false, 46271962335549232⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 73039453609786351⟩), (true, ⟨false, 28872323743576865⟩)], [(false, ⟨false, 72817739271496225⟩), (false, ⟨false, 72778598687192135⟩), (false, ⟨false, 72771674059573871⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 59609743319855534⟩), (true, ⟨false, 100553192870853407⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67664709628069429⟩), (true, ⟨false, 109737682859900956⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 52238294087028476⟩), (true, ⟨false, 96617341326138192⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60185695006831722⟩), (true, ⟨false, 105851961123402125⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 67786480061739781⟩), (true, ⟨false, 27856880348689725⟩)], [(false, ⟨false, 67628962717300067⟩), (false, ⟨false, 67603878077662014⟩), (false, ⟨false, 67599884724639038⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78887251035331672⟩), (true, ⟨false, 37028988208866615⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 60640721381657710⟩), (true, ⟨false, 18240679609628784⟩)], [(false, ⟨false, 59539022619332943⟩), (false, ⟨false, 59291798322741917⟩), (false, ⟨false, 59235431758913871⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 71125788148234397⟩), (true, ⟨false, 26817216318367785⟩)], [(false, ⟨false, 70709023346409881⟩), (false, ⟨false, 70632312620687759⟩), (false, ⟨false, 70618137817349564⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65208558664694931⟩), (true, ⟨false, 21707590937099399⟩)], [(false, ⟨false, 64365551557012921⟩), (false, ⟨false, 64192295405381394⟩), (false, ⟨false, 64156308150179363⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 59889296370636810⟩), (true, ⟨false, 100343090038367747⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 43142697973574268⟩), (true, ⟨false, 85450587247279620⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52612839334301683⟩), (true, ⟨false, 96475796037161083⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_43 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_43 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_44 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 51527376456003571⟩), (true, ⟨false, 3186515651111687⟩)], [(false, ⟨false, 50059365236201145⟩), (false, ⟨false, 49362919159504572⟩), (true, ⟨false, 3164987336996744⟩), (false, ⟨false, 49020938702710173⟩), (true, ⟨false, 3001331470934613⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 46589690411591475⟩), (true, ⟨false, 28574729394871029⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 42497116620475898⟩), (true, ⟨false, 24859751369785343⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55612596842567992⟩), (true, ⟨false, 5700242155628874⟩)], [(false, ⟨false, 54480442799706001⟩), (false, ⟨false, 54004897922385653⟩), (false, ⟨false, 53800542016022895⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 49885459294845092⟩), (true, ⟨false, 31366450236535613⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 53420795347457875⟩), (true, ⟨false, 4105105946596772⟩)], [(false, ⟨false, 52055055155385911⟩), (false, ⟨false, 51441198716864234⟩), (false, ⟨false, 51156913478551173⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 48593769791269102⟩), (true, ⟨false, 29944807661579153⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_44 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_44 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_45 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[(false, ⟨false, 73858416446219566⟩), (true, ⟨false, 116803729032576280⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 42094762315645050⟩), (true, ⟨false, 58219403517437079⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 42644677143598389⟩), (true, ⟨false, 58796798220144404⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 35482300525505357⟩), (true, ⟨false, 52251244468895826⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 33778899779626691⟩), (true, ⟨false, 91212990739478704⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34277978816194901⟩), (true, ⟨false, 91838026213770265⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 27826232239883302⟩), (true, ⟨false, 86905498007428453⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 28260046643714658⟩), (true, ⟨false, 87462372813312205⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 39427498058128918⟩), (true, ⟨false, 55044934734340003⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41830545864909032⟩), (true, ⟨false, 57565925972816012⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 32807599692750205⟩), (true, ⟨false, 49147085410853058⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 33398052381429141⟩), (true, ⟨false, 49685309958188933⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 33905326408901293⟩), (true, ⟨false, 90951936826351519⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 25844785520043556⟩), (true, ⟨false, 83915073138979083⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 27988223960412132⟩), (true, ⟨false, 86672630823452046⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p48_45 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_45 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_46 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 27562365517124596⟩), (true, ⟨false, 45159167957693807⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 21154941308419474⟩), (true, ⟨false, 80740832274042174⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 24143818901015893⟩), (true, ⟨false, 41415063111310644⟩)], [(false, ⟨false, 24067201006210298⟩), (false, ⟨false, 24046352316799164⟩), (false, ⟨false, 24040658706429975⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 18836235912723711⟩), (true, ⟨false, 77373331141453535⟩)], [(true, ⟨false, 77229771353120497⟩), (true, ⟨false, 77200278070444029⟩), (true, ⟨false, 77194207800318268⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_bn_p48_46 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_46 = true := by
  prawitz_kernel_rfl

private def pc_bn_p48_47 : ProbSlabCache :=
  { n := 11, pL := ⟨192, 400⟩, pU := ⟨193, 400⟩,
    massTbl := [(⟨false, 821889884318394⟩, ⟨false, 866635589296824⟩), (⟨false, 8429334417429717⟩, ⟨false, 8799684445167748⟩), (⟨false, 39296172525698880⟩, ⟨false, 40613928208466525⟩), (⟨false, 109915381122607170⟩, ⟨false, 112469339654215005⟩), (⟨false, 204962981223798600⟩, ⟨false, 207635703977012190⟩), (⟨false, 267541050853480404⟩, ⟨false, 268329217447216002⟩), (⟨false, 247688508412814238⟩, ⟨false, 249446487027641442⟩), (⟨false, 163311104448009210⟩, ⟨false, 166125507233729670⟩), (⟨false, 75374355899081250⟩, ⟨false, 77444982840844905⟩), (⟨false, 23192109507409590⟩, ⟨false, 24069052638136990⟩), (⟨false, 4281620216752538⟩, ⟨false, 4488238801121196⟩), (⟨false, 359296801405807⟩, ⟨false, 380426038039698⟩)],
    cumHiTbl := [⟨false, 866635589296824⟩, ⟨false, 9666320034464572⟩, ⟨false, 50280248242931097⟩, ⟨false, 162749587897146102⟩, ⟨false, 370385291874158292⟩, ⟨false, 638714509321374294⟩, ⟨false, 886403017734188994⟩, ⟨false, 1049714122182198534⟩, ⟨false, 1125088478081279949⟩, ⟨false, 1148280587588689649⟩, ⟨false, 1152562207805442209⟩, ⟨false, 1152921504606848018⟩],
    cdfMidTbl := [⟨⟨false, 843993198453119⟩, ⟨false, 843993198453121⟩⟩, ⟨⟨false, 9456791259775915⟩, ⟨false, 9456791259775928⟩⟩, ⟨⟨false, 49407722026152710⟩, ⟨false, 49407722026152833⟩⟩, ⟨⟨false, 160596457050647255⟩, ⟨false, 160596457050647543⟩⟩, ⟨⟨false, 366898447337058725⟩, ⟨false, 366898447337059343⟩⟩, ⟨⟨false, 634842478094590931⟩, ⟨false, 634842478094592011⟩⟩, ⟨⟨false, 883417060845554477⟩, ⟨false, 883417060845556019⟩⟩, ⟨⟨false, 1048135157849204777⟩, ⟨false, 1048135157849206979⟩⟩, ⟨⟨false, 1124540540194271552⟩, ⟨false, 1124540540194273919⟩⟩, ⟨⟨false, 1148167907425476927⟩, ⟨false, 1148167907425479349⟩⟩, ⟨⟨false, 1152551780381628286⟩, ⟨false, 1152551780381630730⟩⟩, ⟨⟨false, 1152921504606845870⟩, ⟨false, 1152921504606848316⟩⟩] }

private theorem pc_bn_p48_47_eq :
    pc_bn_p48_47 = buildProbSlabCache specTight_bn_p48.n ⟨192, 400⟩ ⟨193, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p48_48 : ProbSlabCache :=
  { n := 11, pL := ⟨193, 400⟩, pU := ⟨194, 400⟩,
    massTbl := [(⟨false, 779254393048528⟩, ⟨false, 821889884318396⟩), (⟨false, 8072470265852234⟩, ⟨false, 8429334417429728⟩), (⟨false, 38011146397459510⟩, ⟨false, 39296172525698990⟩), (⟨false, 107390714579230335⟩, ⟨false, 109915381122607335⟩), (⟨false, 202269889595831970⟩, ⟨false, 204962981223799260⟩), (⟨false, 266682048612757008⟩, ⟨false, 267541050853480866⟩), (⟨false, 249446487027640980⟩, ⟨false, 251147171994538512⟩), (⟨false, 166125507233729010⟩, ⟨false, 168940885460958600⟩), (⟨false, 77444982840844740⟩, ⟨false, 79549834416082470⟩), (⟨false, 24069052638136935⟩, ⟨false, 24971954493074435⟩), (⟨false, 4488238801121185⟩, ⟨false, 4703455506462570⟩), (⟨false, 380426038039696⟩, ⟨false, 402678891550635⟩)],
    cumHiTbl := [⟨false, 821889884318396⟩, ⟨false, 9251224301748124⟩, ⟨false, 48547396827447114⟩, ⟨false, 158462777950054449⟩, ⟨false, 363425759173853709⟩, ⟨false, 630966810027334575⟩, ⟨false, 880413297054976017⟩, ⟨false, 1046538804288705687⟩, ⟨false, 1123983787129550592⟩, ⟨false, 1148052839767687582⟩, ⟨false, 1152541078568808778⟩, ⟨false, 1152921504606848476⟩],
    cdfMidTbl := [⟨⟨false, 800314068212668⟩, ⟨false, 800314068212669⟩⟩, ⟨⟨false, 9049556170830888⟩, ⟨false, 9049556170830911⟩⟩, ⟨⟨false, 47699152947020408⟩, ⟨false, 47699152947020486⟩⟩, ⟨⟨false, 156348503690739578⟩, ⟨false, 156348503690739821⟩⟩, ⟨⟨false, 359967383777031578⟩, ⟨false, 359967383777032151⟩⟩, ⟨⟨false, 627087745110574064⟩, ⟨false, 627087745110575099⟩⟩, ⟨⟨false, 877391812510285928⟩, ⟨false, 877391812510287425⟩⟩, ⟨⟨false, 1044924974190826298⟩, ⟨false, 1044924974190828125⟩⟩, ⟨⟨false, 1123418114106527468⟩, ⟨false, 1123418114106529460⟩⟩, ⟨⟨false, 1147935341828380818⟩, ⟨false, 1147935341828382920⟩⟩, ⟨⟨false, 1152530095885696669⟩, ⟨false, 1152530095885698793⟩⟩, ⟨⟨false, 1152921504606845962⟩, ⟨false, 1152921504606848088⟩⟩] }

private theorem pc_bn_p48_48_eq :
    pc_bn_p48_48 = buildProbSlabCache specTight_bn_p48.n ⟨193, 400⟩ ⟨194, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p48_49 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 28700685641112850⟩), (true, ⟨false, 46354258688956543⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 21260238964705063⟩), (true, ⟨false, 40366426425987447⟩)], [(false, ⟨false, 20269508068996161⟩), (true, ⟨false, 39716858143380349⟩), (false, ⟨false, 19707703139150849⟩), (true, ⟨false, 39299515139605006⟩), (false, ⟨false, 19357968109008674⟩), (true, ⟨false, 39027371078969204⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 21968960453118726⟩), (true, ⟨false, 82370621417322617⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 443227365398102⟩), (true, ⟨false, 63780561701552178⟩)], [(false, ⟨false, 105673637⟩), (true, ⟨false, 63154275145114362⟩), (false, ⟨false, 24⟩), (true, ⟨false, 63154274995796011⟩), (false, ⟨false, 0⟩), (true, ⟨false, 63154274995795977⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 498236180996714⟩), (true, ⟨false, 63547186776132586⟩)], [(false, ⟨false, 118788761⟩), (true, ⟨false, 62842139105693157⟩), (false, ⟨false, 27⟩), (true, ⟨false, 62842138937596694⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62842138937596655⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 16204193203586107⟩), (true, ⟨false, 77785681146575765⟩)], [(true, ⟨false, 77602470176524210⟩), (true, ⟨false, 77561477507472226⟩), (true, ⟨false, 77552285666746640⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p48_49 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_47 specTight_bn_p48 5
      { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_50 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 25854098054906250⟩), (true, ⟨false, 43122493916267545⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 27828062630555360⟩), (true, ⟨false, 45206886286197196⟩)], [], (.ownSingle 7)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 26469943368972989⟩), (true, ⟨false, 43655333967548064⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 20492783090143016⟩), (true, ⟨false, 39239947103906430⟩)], [(false, ⟨false, 19282078126920965⟩), (true, ⟨false, 38046361943398601⟩), (false, ⟨false, 18431509262280760⟩), (true, ⟨false, 37407623973986863⟩), (false, ⟨false, 18140824444615076⟩), (true, ⟨false, 37407623821699864⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 20047245235303473⟩), (true, ⟨false, 79356080196010954⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 22165373695078760⟩), (true, ⟨false, 82167257049690096⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 14340400185856946⟩), (true, ⟨false, 74949916368394845⟩)], [(true, ⟨false, 74594750959602327⟩), (true, ⟨false, 74512150542318343⟩), (true, ⟨false, 74492873746722667⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p48_50 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_48 specTight_bn_p48 5
      { pL := ⟨193, 400⟩, pU := ⟨194, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_50 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_51 : SlimCountTree1011 := .split 0 t_bn_p48_49 t_bn_p48_50

private theorem ok_bn_p48_51 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_51 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨193, 400⟩, pU := ⟨194, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_47_eq pc_bn_p48_48_eq ok_bn_p48_49 ok_bn_p48_50

private def t_bn_p48_52 : SlimCountTree1011 := .split 3 t_bn_p48_46 t_bn_p48_51

private theorem ok_bn_p48_52 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_52 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_46 ok_bn_p48_51

private def t_bn_p48_53 : SlimCountTree1011 := .split 1 t_bn_p48_45 t_bn_p48_52

private theorem ok_bn_p48_53 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_53 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_45 ok_bn_p48_52

private def t_bn_p48_54 : SlimCountTree1011 := .split 2 t_bn_p48_44 t_bn_p48_53

private theorem ok_bn_p48_54 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_54 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_44 ok_bn_p48_53

private def t_bn_p48_55 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 37581635097610515⟩), (true, ⟨false, 20595585796720214⟩)], [(false, ⟨false, 37338543077863669⟩), (false, ⟨false, 37247509997053617⟩), (false, ⟨false, 37213162324524762⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 48248854704123683⟩), (true, ⟨false, 889516648308712⟩)], [(false, ⟨false, 46559153426632287⟩), (true, ⟨false, 212077294⟩), (false, ⟨false, 46559153023776110⟩), (true, ⟨false, 49⟩), (false, ⟨false, 46559153023776015⟩), (true, ⟨false, 0⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 45112833583516102⟩), (true, ⟨false, 26694051158744681⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 40951143803182107⟩), (true, ⟨false, 22949104323755473⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_55 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_55 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_56 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[(false, ⟨false, 67702404638294314⟩), (true, ⟨false, 109245948796253961⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 36293622607711753⟩), (true, ⟨false, 51390049961247242⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39166530113767481⟩), (true, ⟨false, 54398417925322928⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 29659633543933292⟩), (true, ⟨false, 45552149155530061⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32569700527911352⟩), (true, ⟨false, 48492124893852697⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 31864962037936053⟩), (true, ⟨false, 87983921020464389⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 23471713245015758⟩), (true, ⟨false, 80415157818519966⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 26008952822649411⟩), (true, ⟨false, 83695829980871132⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 32695648497000142⟩), (true, ⟨false, 47376435236102045⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36034475287487621⟩), (true, ⟨false, 50748614006201404⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 25929435077587220⟩), (true, ⟨false, 41426491238105961⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 29418807713398466⟩), (true, ⟨false, 44897643693696583⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 29431139354040821⟩), (true, ⟨false, 84522475096701808⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 20712605087663794⟩), (true, ⟨false, 76399324787922028⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23637986191552104⟩), (true, ⟨false, 80209398140640378⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p48_56 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_57 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 19797498114777421⟩), (true, ⟨false, 37043587342032184⟩)], [(false, ⟨false, 18595518504803778⟩), (true, ⟨false, 35869044932959548⟩), (false, ⟨false, 17776556164051758⟩), (true, ⟨false, 35160320822361008⟩), (false, ⟨false, 17343534182446357⟩), (true, ⟨false, 35095619267240737⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 16131851183741409⟩), (true, ⟨false, 73589602001383320⟩)], [(true, ⟨false, 73207019962305902⟩), (true, ⟨false, 73124153814188923⟩), (true, ⟨false, 73106135598290512⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 13047929722035790⟩), (true, ⟨false, 69299685089954721⟩)], [(true, ⟨false, 68641396052875980⟩), (true, ⟨false, 68488819190057572⟩), (true, ⟨false, 68453185312536398⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 25604355364291746⟩), (true, ⟨false, 42437505884500643⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 17735619277370954⟩), (true, ⟨false, 75809319262736436⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 20245330048502755⟩), (true, ⟨false, 79166357232808226⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 12088361280482214⟩), (true, ⟨false, 71610500717063278⟩)], [(true, ⟨false, 71042584534536513⟩), (true, ⟨false, 70903681815383160⟩), (true, ⟨false, 70869491789119423⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 23689698934582897⟩), (true, ⟨false, 40101593692844830⟩)], [(false, ⟨false, 23482410913557937⟩), (false, ⟨false, 23423413364262164⟩), (false, ⟨false, 23406453708127468⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 15039503041577083⟩), (true, ⟨false, 71927479078268019⟩)], [(true, ⟨false, 71762736554526334⟩), (true, ⟨false, 71726301127422470⟩), (true, ⟨false, 71718228790408348⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 17935300462419817⟩), (true, ⟨false, 75633172431889557⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 9453337201351408⟩), (true, ⟨false, 67747731954605357⟩)], [(true, ⟨false, 66926187092410859⟩), (true, ⟨false, 66711689936721702⟩), (true, ⟨false, 66655108961536891⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))))

private theorem ok_bn_p48_57 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_57 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_58 : SlimCountTree1011 := .split 1 t_bn_p48_56 t_bn_p48_57

private theorem ok_bn_p48_58 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_58 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_56 ok_bn_p48_57

private def t_bn_p48_59 : SlimCountTree1011 := .split 2 t_bn_p48_55 t_bn_p48_58

private theorem ok_bn_p48_59 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_59 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_55 ok_bn_p48_58

private def t_bn_p48_60 : SlimCountTree1011 := .split 0 t_bn_p48_54 t_bn_p48_59

private theorem ok_bn_p48_60 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_60 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_54 ok_bn_p48_59

private def t_bn_p48_61 : SlimCountTree1011 := .split 3 t_bn_p48_43 t_bn_p48_60

private theorem ok_bn_p48_61 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_61 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_43 ok_bn_p48_60

private def t_bn_p48_62 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65864954462728423⟩), (true, ⟨false, 19442171205613335⟩)], [(false, ⟨false, 64594875344060405⟩), (false, ⟨false, 64289968303921259⟩), (false, ⟨false, 64215539565712761⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 57688659015707080⟩), (true, ⟨false, 10252601942016330⟩)], [(false, ⟨false, 55133230534044470⟩), (false, ⟨false, 54252320191318300⟩), (false, ⟨false, 53934111830049980⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 66958481018784514⟩), (true, ⟨false, 17036977638215278⟩)], [(false, ⟨false, 65114178233972019⟩), (false, ⟨false, 64599191892635671⟩), (false, ⟨false, 64451731149342996⟩)], (.ownSingle 12)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61415077817973009⟩), (true, ⟨false, 12686284189052921⟩)], [(false, ⟨false, 59091080219255567⟩), (false, ⟨false, 58355114660398948⟩), (false, ⟨false, 58113088487134121⟩)], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p48_62 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_62 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_63 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 45069272417206476⟩), (true, ⟨false, 92487714038319143⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 4210879247050779⟩), (true, ⟨false, 65069780991555877⟩)], [(false, ⟨false, 3671342473179521⟩), (true, ⟨false, 63132151540278244⟩), (false, ⟨false, 3110164091809811⟩), (true, ⟨false, 62538391036548434⟩), (false, ⟨false, 2933327669774922⟩), (true, ⟨false, 62351304058762386⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1251327970314871⟩), (true, ⟨false, 60439179407277578⟩)], [(false, ⟨false, 298339835⟩), (true, ⟨false, 58671698537720009⟩), (false, ⟨false, 70⟩), (true, ⟨false, 58671698116319732⟩), (false, ⟨false, 0⟩), (true, ⟨false, 58671698116319633⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_63 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_63 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_64 : SlimCountTree1011 := .split 2 t_bn_p48_62 t_bn_p48_63

private theorem ok_bn_p48_64 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_64 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_62 ok_bn_p48_63

private def t_bn_p48_65 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 52422683510754617⟩), (true, ⟨false, 8874531869121493⟩)], [(false, ⟨false, 50137780550649082⟩), (false, ⟨false, 49368179162662508⟩), (false, ⟨false, 49096515769605166⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 57307837060724991⟩), (true, ⟨false, 12195375714837399⟩)], [(false, ⟨false, 55310022649879156⟩), (false, ⟨false, 54717446238549336⟩), (false, ⟨false, 54535483800002430⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 55782429669218790⟩), (true, ⟨false, 8501838128818693⟩)], [(false, ⟨false, 52962198530866500⟩), (false, ⟨false, 51929723816826414⟩), (false, ⟨false, 51530157288431488⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 36172036959445493⟩), (true, ⟨false, 81513552079112304⟩)], [(true, ⟨false, 81289088174619212⟩), (true, ⟨false, 81261897618094676⟩), (true, ⟨false, 81258604500717174⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 23550884497459297⟩), (true, ⟨false, 71180975003845603⟩)], [(true, ⟨false, 69841063456766310⟩), (true, ⟨false, 69624294558574316⟩), (true, ⟨false, 69588761733221401⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p48_65 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_65 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_66 : SlimCountTree1011 := .split 0 t_bn_p48_64 t_bn_p48_65

private theorem ok_bn_p48_66 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_66 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_64 ok_bn_p48_65

private def t_bn_p48_67 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 69839601390160096⟩), (true, ⟨false, 19030039627659923⟩)], [(false, ⟨false, 68150899625300860⟩), (false, ⟨false, 67703678945064298⟩), (false, ⟨false, 67582699194493042⟩)], (.ownSingle 11)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_67 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_67 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_68 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 8403716533850630⟩), (true, ⟨false, 70811235916001796⟩)], [(true, ⟨false, 69680320687959370⟩), (true, ⟨false, 69371340901621830⟩), (true, ⟨false, 69285768825700617⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 2839516099264653⟩), (true, ⟨false, 66190559448916727⟩)], [(false, ⟨false, 1925785562684466⟩), (true, ⟨false, 64254148120107839⟩), (false, ⟨false, 1331232493797276⟩), (true, ⟨false, 63623396330957935⟩), (false, ⟨false, 1132088008894501⟩), (true, ⟨false, 63412146606412236⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7583393316866553⟩), (true, ⟨false, 69004502568804900⟩)], [(true, ⟨false, 67471411769939600⟩), (true, ⟨false, 67039208045334125⟩), (true, ⟨false, 66914967309362378⟩)], .emptyVarId⟩, [], [], 0, false⟩)))

private theorem ok_bn_p48_68 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨836310, 4000000⟩, lamU := ⟨919941, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_68 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_69 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 9854475152534715⟩), (true, ⟨false, 72979419567757659⟩)], [(true, ⟨false, 72015283160543639⟩), (true, ⟨false, 71760520021841901⟩), (true, ⟨false, 71692464721820535⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 9006322745553635⟩), (true, ⟨false, 71602403915103309⟩)], [(true, ⟨false, 70556016751854072⟩), (true, ⟨false, 70273480075768601⟩), (true, ⟨false, 70196250590239411⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 5126712910041143⟩), (true, ⟨false, 69307072204988306⟩)], [(false, ⟨false, 5120889855655137⟩), (true, ⟨false, 67645276823583839⟩), (false, ⟨false, 4641885720797745⟩), (true, ⟨false, 67136723861748260⟩), (false, ⟨false, 4492069038003623⟩), (true, ⟨false, 66977676673800753⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 8721578677084122⟩), (true, ⟨false, 70673468155364033⟩)], [(true, ⟨false, 69603082569991941⟩), (true, ⟨false, 69311201489441934⟩), (true, ⟨false, 69230577549724542⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 9281061547213167⟩), (true, ⟨false, 71408471282984953⟩)], [(true, ⟨false, 70417666315817712⟩), (true, ⟨false, 70150387134865410⟩), (true, ⟨false, 70077440112290491⟩)], (.ownSingle 11)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 5192741256612870⟩), (true, ⟨false, 68810863199754195⟩)], [(true, ⟨false, 67184066259018651⟩), (false, ⟨false, 4789166738264438⟩), (true, ⟨false, 66683747920512490⟩), (false, ⟨false, 4640987368268479⟩), (true, ⟨false, 66526533966111484⟩)], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p48_69 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨836310, 4000000⟩, lamU := ⟨919941, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_69 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_70 : SlimCountTree1011 := .split 3 t_bn_p48_68 t_bn_p48_69

private theorem ok_bn_p48_70 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨836310, 4000000⟩, lamU := ⟨919941, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_70 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨836310, 4000000⟩, lamU := ⟨919941, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨836310, 4000000⟩, lamU := ⟨919941, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_68 ok_bn_p48_69

private def t_bn_p48_71 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 902892854459870⟩), (true, ⟨false, 66034691778128298⟩)], [(false, ⟨false, 215266430⟩), (true, ⟨false, 64742583301580689⟩), (false, ⟨false, 50⟩), (true, ⟨false, 64742582993518022⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64742582993517950⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 995349413869902⟩), (true, ⟨false, 65542633058611518⟩)], [(false, ⟨false, 237309791⟩), (true, ⟨false, 64113799183338701⟩), (false, ⟨false, 55⟩), (true, ⟨false, 64113798842678159⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64113798842678079⟩)], .emptySharpBox⟩, [], [], 0, false⟩))))

private theorem ok_bn_p48_71 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨919941, 4000000⟩, lamU := ⟨1003572, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_71 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_72 : SlimCountTree1011 := .split 1 t_bn_p48_70 t_bn_p48_71

private theorem ok_bn_p48_72 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_72 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨836310, 4000000⟩, lamU := ⟨919941, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨919941, 4000000⟩, lamU := ⟨1003572, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_70 ok_bn_p48_71

private def t_bn_p48_73 : SlimCountTree1011 := .split 2 t_bn_p48_67 t_bn_p48_72

private theorem ok_bn_p48_73 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_73 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_67 ok_bn_p48_72

private def t_bn_p48_74 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 67579759882516634⟩), (true, ⟨false, 20126090728972606⟩)], [(false, ⟨false, 66285341855145339⟩), (false, ⟨false, 65980341067447531⟩), (false, ⟨false, 65907290131456055⟩)], (.ownSingle 11)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65575941625628838⟩), (true, ⟨false, 15592964566291199⟩)], [(false, ⟨false, 63473930649794603⟩), (false, ⟨false, 62868217761426980⟩), (false, ⟨false, 62688357327933489⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 67568118900371851⟩), (true, ⟨false, 16834886605612875⟩)], [(false, ⟨false, 65573809767375592⟩), (false, ⟨false, 65017661833860309⟩), (false, ⟨false, 64858334652066406⟩)], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p48_74 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_74 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_75 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5000215798822764⟩), (true, ⟨false, 65028567601163861⟩)], [(false, ⟨false, 4855298732128289⟩), (true, ⟨false, 63235426362977364⟩), (false, ⟨false, 4339886047690903⟩), (true, ⟨false, 62690591817105975⟩), (false, ⟨false, 4179207049587790⟩), (true, ⟨false, 62520752384046814⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 2040170447857828⟩), (true, ⟨false, 60436390029442259⟩)], [(false, ⟨false, 744504634613951⟩), (true, ⟨false, 58335519538074359⟩), (false, ⟨false, 77074252701993⟩), (true, ⟨false, 57631018067829922⟩), (false, ⟨false, 18375932⟩), (true, ⟨false, 57549669168930963⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 6527356961534705⟩), (true, ⟨false, 67249110198132909⟩)], [(true, ⟨false, 65957544760815660⟩), (true, ⟨false, 65583515536364554⟩), (true, ⟨false, 65473330261542339⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 8984346171997264⟩), (true, ⟨false, 70475714003267574⟩)], [(true, ⟨false, 69459227553980816⟩), (true, ⟨false, 69182252717390373⟩), (true, ⟨false, 69105851975373290⟩)], (.ownSingle 11)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 3481861832121036⟩), (true, ⟨false, 65903311288300715⟩)], [(false, ⟨false, 2913238798866503⟩), (true, ⟨false, 64097279660447489⟩), (false, ⟨false, 2360061516099193⟩), (true, ⟨false, 63511015789761925⟩), (false, ⟨false, 2175753733515641⟩), (true, ⟨false, 63315700983510984⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 8152544848457316⟩), (true, ⟨false, 68685556101782989⟩)], [(true, ⟨false, 67271371758152322⟩), (true, ⟨false, 66873782013353416⟩), (true, ⟨false, 66759971168413229⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_75 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_75 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_76 : SlimCountTree1011 := .split 2 t_bn_p48_74 t_bn_p48_75

private theorem ok_bn_p48_76 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_76 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_74 ok_bn_p48_75

private def t_bn_p48_77 : SlimCountTree1011 := .split 0 t_bn_p48_73 t_bn_p48_76

private theorem ok_bn_p48_77 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_77 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_73 ok_bn_p48_76

private def t_bn_p48_78 : SlimCountTree1011 := .split 3 t_bn_p48_66 t_bn_p48_77

private theorem ok_bn_p48_78 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_78 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_66 ok_bn_p48_77

private def t_bn_p48_79 : SlimCountTree1011 := .split 1 t_bn_p48_61 t_bn_p48_78

private theorem ok_bn_p48_79 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_79 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_61 ok_bn_p48_78

private def t_bn_p48_80 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55612596842567992⟩), (true, ⟨false, 5700242155628874⟩)], [(false, ⟨false, 54480442799706001⟩), (false, ⟨false, 54004897922385653⟩), (false, ⟨false, 53800542016022895⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 49885459294845092⟩), (true, ⟨false, 31366450236535613⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 53723087193571553⟩), (true, ⟨false, 4290803185313192⟩)], [(false, ⟨false, 52382156507650225⟩), (false, ⟨false, 51784861433936098⟩), (false, ⟨false, 51510966934752581⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 48836529871690872⟩), (true, ⟨false, 30150952514730225⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55612596842567992⟩), (true, ⟨false, 5700242155628874⟩)], [(false, ⟨false, 54480442799706001⟩), (false, ⟨false, 54004897922385653⟩), (false, ⟨false, 53800542016022895⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 49885459294845092⟩), (true, ⟨false, 31366450236535613⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 53723087193571553⟩), (true, ⟨false, 4290803185313192⟩)], [(false, ⟨false, 52382156507650225⟩), (false, ⟨false, 51784861433936098⟩), (false, ⟨false, 51510966934752581⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 48836529871690872⟩), (true, ⟨false, 30150952514730225⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_80 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_80 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_81 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 18531018706606356⟩), (true, ⟨false, 43000935724514663⟩)], [(false, ⟨false, 18474508717016775⟩), (false, ⟨false, 18454829850101608⟩), (false, ⟨false, 18447950962941268⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 23043293854093686⟩), (true, ⟨false, 32137998553531116⟩)], [(false, ⟨false, 23043291957348444⟩), (true, ⟨false, 32137996015620735⟩), (false, ⟨false, 23043291957347993⟩), (true, ⟨false, 32137996015620131⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 18283961699435886⟩), (true, ⟨false, 42536032678993151⟩)], [(false, ⟨false, 18154426179279965⟩), (false, ⟨false, 18107956934737895⟩), (false, ⟨false, 18091137904710068⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 150331741469861281⟩), (true, ⟨false, 32137996656785422⟩)], [(false, ⟨false, 150331740828696141⟩), (true, ⟨false, 32137996015620282⟩), (false, ⟨false, 150331740828695990⟩), (true, ⟨false, 32137996015620131⟩)], (.emptyJointCubics [0, 1, 1])⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 42644677143598389⟩), (true, ⟨false, 58796798220144404⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 24288113072727619⟩), (true, ⟨false, 34030217379855045⟩)], [(false, ⟨false, 24288111194531624⟩), (true, ⟨false, 34030214958693819⟩), (false, ⟨false, 24288111194531178⟩), (true, ⟨false, 34030214958693243⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 16192076128524246⟩), (true, ⟨false, 42537771113396283⟩)], [(false, ⟨false, 16192074129687927⟩), (true, ⟨false, 42537768698367131⟩), (false, ⟨false, 16192074129687452⟩), (true, ⟨false, 42537768698366557⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 150331741371661349⟩), (true, ⟨false, 34030215501658602⟩)], [(false, ⟨false, 150331740828696118⟩), (true, ⟨false, 34030214958693371⟩), (false, ⟨false, 150331740828695990⟩), (true, ⟨false, 34030214958693243⟩)], (.emptyJointCubics [0, 1, 1])⟩, [], [], 0, false⟩))))

private theorem ok_bn_p48_81 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_47 specTight_bn_p48 5
      { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_81 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_82 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 34277978816194901⟩), (true, ⟨false, 91838026213770265⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 17595453295118789⟩), (true, ⟨false, 58748554809551501⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 14321085551886750⟩), (true, ⟨false, 75872933293707471⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 33658280688510577⟩), (true, ⟨false, 91098785004129023⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 8826269454761403⟩), (true, ⟨false, 51870905183974860⟩)], [(false, ⟨false, 8097321689225872⟩), (true, ⟨false, 51299291420379503⟩), (false, ⟨false, 8097321515431182⟩), (true, ⟨false, 51299291284096162⟩), (false, ⟨false, 8097321515431142⟩), (true, ⟨false, 51299291284096131⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7322837724015211⟩), (true, ⟨false, 69740989535388485⟩)], [(true, ⟨false, 69490134368025165⟩), (true, ⟨false, 69421434281326005⟩), (true, ⟨false, 69402562729055894⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 8726579524246465⟩), (true, ⟨false, 51508139016872636⟩)], [(false, ⟨false, 8133929854339115⟩), (true, ⟨false, 51045322548383936⟩), (false, ⟨false, 8133929713040423⟩), (true, ⟨false, 51045322438039891⟩), (false, ⟨false, 8133929713040391⟩), (true, ⟨false, 51045322438039866⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7357092787297379⟩), (true, ⟨false, 69502036425320556⟩)], [(true, ⟨false, 69261912320852854⟩), (true, ⟨false, 69196009549142650⟩), (true, ⟨false, 69177867334025683⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 8826269454761403⟩), (true, ⟨false, 51870905183974860⟩)], [(false, ⟨false, 8097321689225872⟩), (true, ⟨false, 51299291420379503⟩), (false, ⟨false, 8097321515431182⟩), (true, ⟨false, 51299291284096162⟩), (false, ⟨false, 8097321515431142⟩), (true, ⟨false, 51299291284096131⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7322837724015211⟩), (true, ⟨false, 69740989535388485⟩)], [(true, ⟨false, 69490134368025165⟩), (true, ⟨false, 69421434281326005⟩), (true, ⟨false, 69402562729055894⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 8726579524246465⟩), (true, ⟨false, 51508139016872636⟩)], [(false, ⟨false, 8133929854339115⟩), (true, ⟨false, 51045322548383936⟩), (false, ⟨false, 8133929713040423⟩), (true, ⟨false, 51045322438039891⟩), (false, ⟨false, 8133929713040391⟩), (true, ⟨false, 51045322438039866⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7357092787297379⟩), (true, ⟨false, 69502036425320556⟩)], [(true, ⟨false, 69261912320852854⟩), (true, ⟨false, 69196009549142650⟩), (true, ⟨false, 69177867334025683⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_82 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_47 specTight_bn_p48 5
      { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_82 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_83 : SlimCountTree1011 := .split 2 t_bn_p48_81 t_bn_p48_82

private theorem ok_bn_p48_83 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_47 specTight_bn_p48 5
      { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_83 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_81 ok_bn_p48_82

private def t_bn_p48_84 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 4 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 23144928440543998⟩), (true, ⟨false, 31822286256271946⟩)], [(false, ⟨false, 23144926545313228⟩), (true, ⟨false, 31822283715171558⟩), (false, ⟨false, 23144926545312778⟩), (true, ⟨false, 31822283715170954⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 18829543730303047⟩), (true, ⟨false, 42585595623508688⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 42114087305027733⟩), (true, ⟨false, 57863579884344815⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 150331741474565761⟩), (true, ⟨false, 31822284361040725⟩)], [(false, ⟨false, 150331740828696142⟩), (true, ⟨false, 31822283715171106⟩), (false, ⟨false, 150331740828695990⟩), (true, ⟨false, 31822283715170954⟩)], (.emptyJointCubics [0, 1, 1])⟩, [], [], 0, false⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 24624504052137093⟩), (true, ⟨false, 33696473139815204⟩)], [(false, ⟨false, 24624502178953713⟩), (true, ⟨false, 33696470718693418⟩), (false, ⟨false, 24624502178953268⟩), (true, ⟨false, 33696470718692842⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 16416336781463897⟩), (true, ⟨false, 42120590816270506⟩)], [(false, ⟨false, 16416334785969321⟩), (true, ⟨false, 42120588398366629⟩), (false, ⟨false, 16416334785968847⟩), (true, ⟨false, 42120588398366054⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 150331741376634526⟩), (true, ⟨false, 33696471266631378⟩)], [(false, ⟨false, 150331740828696119⟩), (true, ⟨false, 33696470718692971⟩), (false, ⟨false, 150331740828695990⟩), (true, ⟨false, 33696470718692842⟩)], (.emptyJointCubics [0, 1, 1])⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 35449174069449609⟩), (true, ⟨false, 51813565878144108⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 34162425894224065⟩), (true, ⟨false, 91273832550015159⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 33600411190491265⟩), (true, ⟨false, 90815436998332398⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 33530800058494014⟩), (true, ⟨false, 90519740454148527⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 8605039267985819⟩), (true, ⟨false, 51130772350122506⟩)], [(false, ⟨false, 8170877091596900⟩), (true, ⟨false, 50793804470191958⟩), (false, ⟨false, 8170876988084571⟩), (true, ⟨false, 50793804389852555⟩), (false, ⟨false, 8170876988084548⟩), (true, ⟨false, 50793804389852537⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7379406923634881⟩), (true, ⟨false, 69250474714835739⟩)], [(true, ⟨false, 69019668491114902⟩), (true, ⟨false, 68956166437505950⟩), (true, ⟨false, 68938644698170719⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 8460180983502156⟩), (true, ⟨false, 50738641627805297⟩)], [(false, ⟨false, 8208167453069142⟩), (true, ⟨false, 50544706124277100⟩), (false, ⟨false, 8208167392984434⟩), (true, ⟨false, 50544706078039273⟩), (false, ⟨false, 8208167392984421⟩), (true, ⟨false, 50544706078039263⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7389820231841947⟩), (true, ⟨false, 68986288729006821⟩)], [(true, ⟨false, 68763391210520799⟩), (true, ⟨false, 68701895873200886⟩), (true, ⟨false, 68684883956163243⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 8605039267985819⟩), (true, ⟨false, 51130772350122506⟩)], [(false, ⟨false, 8170877091596900⟩), (true, ⟨false, 50793804470191958⟩), (false, ⟨false, 8170876988084571⟩), (true, ⟨false, 50793804389852555⟩), (false, ⟨false, 8170876988084548⟩), (true, ⟨false, 50793804389852537⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7379406923634881⟩), (true, ⟨false, 69250474714835739⟩)], [(true, ⟨false, 69019668491114902⟩), (true, ⟨false, 68956166437505950⟩), (true, ⟨false, 68938644698170719⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 27545585203387466⟩), (true, ⟨false, 86140870192617149⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5464110], [0, 0, 0, 5339486], [0, 0, 0, 5214863], [0, 0, 0, 5090240], [0, 0, 0, 4965617]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_84 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_48 specTight_bn_p48 5
      { pL := ⟨193, 400⟩, pU := ⟨194, 400⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_84 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_85 : SlimCountTree1011 := .split 0 t_bn_p48_83 t_bn_p48_84

private theorem ok_bn_p48_85 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_85 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨193, 400⟩, pU := ⟨194, 400⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_47_eq pc_bn_p48_48_eq ok_bn_p48_83 ok_bn_p48_84

private def t_bn_p48_86 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 42644677143598389⟩), (true, ⟨false, 58796798220144404⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35979856495637910⟩), (true, ⟨false, 52742390531368664⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 34277978816194901⟩), (true, ⟨false, 91838026213770265⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 28260046643714658⟩), (true, ⟨false, 87462372813312205⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 42114086180200179⟩), (true, ⟨false, 57863579884344815⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35449174069449609⟩), (true, ⟨false, 51813565878144108⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 34162425894224065⟩), (true, ⟨false, 91273832550015159⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 28183183482752404⟩), (true, ⟨false, 86922841404036123⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p48_86 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_86 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_87 : SlimCountTree1011 := .split 3 t_bn_p48_85 t_bn_p48_86

private theorem ok_bn_p48_87 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_87 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_85 ok_bn_p48_86

private def t_bn_p48_88 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 4 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 25635676297002139⟩), (true, ⟨false, 36088159440866987⟩)], [(false, ⟨false, 25635674438886397⟩), (true, ⟨false, 36088157140455389⟩), (false, ⟨false, 25635674438885955⟩), (true, ⟨false, 36088157140454842⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17090451611373926⟩), (true, ⟨false, 45110198718875611⟩)], [(false, ⟨false, 17090449625924442⟩), (true, ⟨false, 45110196425569101⟩), (false, ⟨false, 17090449625923970⟩), (true, ⟨false, 45110196425568556⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 150331741270991949⟩), (true, ⟨false, 36088157582750801⟩)], [(false, ⟨false, 150331740828696094⟩), (true, ⟨false, 36088157140454946⟩), (false, ⟨false, 150331740828695990⟩), (true, ⟨false, 36088157140454842⟩)], (.emptyJointCubics [0, 1, 1])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 28259410010923944⟩), (true, ⟨false, 45854975325311434⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 29143549069539375⟩), (true, ⟨false, 46793190366383902⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 21260238964705063⟩), (true, ⟨false, 40366426425987447⟩)], [(false, ⟨false, 20269508068996161⟩), (true, ⟨false, 39716858143380349⟩), (false, ⟨false, 19707703139150849⟩), (true, ⟨false, 39299515139605006⟩), (false, ⟨false, 19357968109008674⟩), (true, ⟨false, 39027371078969204⟩)], .emptyVarId⟩, [], [], 0, false⟩))

private theorem ok_bn_p48_88 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_47 specTight_bn_p48 5
      { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_88 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_89 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 443227365398102⟩), (true, ⟨false, 63780561701552178⟩)], [(false, ⟨false, 105673637⟩), (true, ⟨false, 63154275145114362⟩), (false, ⟨false, 24⟩), (true, ⟨false, 63154274995796011⟩), (false, ⟨false, 0⟩), (true, ⟨false, 63154274995795977⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 498236180996714⟩), (true, ⟨false, 63547186776132586⟩)], [(false, ⟨false, 118788761⟩), (true, ⟨false, 62842139105693157⟩), (false, ⟨false, 27⟩), (true, ⟨false, 62842138937596694⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62842138937596655⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 443227365398102⟩), (true, ⟨false, 63780561701552178⟩)], [(false, ⟨false, 105673637⟩), (true, ⟨false, 63154275145114362⟩), (false, ⟨false, 24⟩), (true, ⟨false, 63154274995796011⟩), (false, ⟨false, 0⟩), (true, ⟨false, 63154274995795977⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 498236180996714⟩), (true, ⟨false, 63547186776132586⟩)], [(false, ⟨false, 118788761⟩), (true, ⟨false, 62842139105693157⟩), (false, ⟨false, 27⟩), (true, ⟨false, 62842138937596694⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62842138937596655⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_89 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_47 specTight_bn_p48 5
      { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_89 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_90 : SlimCountTree1011 := .split 2 t_bn_p48_88 t_bn_p48_89

private theorem ok_bn_p48_90 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_47 specTight_bn_p48 5
      { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_90 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_88 ok_bn_p48_89

private def t_bn_p48_91 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 4 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 25864666373829141⟩), (true, ⟨false, 35558200385599463⟩)], [(false, ⟨false, 25864664519125616⟩), (true, ⟨false, 35558198080703079⟩), (false, ⟨false, 25864664519125175⟩), (true, ⟨false, 35558198080702531⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17243111662591928⟩), (true, ⟨false, 44447749901781666⟩)], [(false, ⟨false, 17243109679417255⟩), (true, ⟨false, 44447747600878713⟩), (false, ⟨false, 17243109679416784⟩), (true, ⟨false, 44447747600878166⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 28621128880998700⟩), (true, ⟨false, 45832016950981833⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 150331741278888955⟩), (true, ⟨false, 35558198530895496⟩)], [(false, ⟨false, 150331740828696096⟩), (true, ⟨false, 35558198080702637⟩), (false, ⟨false, 150331740828695990⟩), (true, ⟨false, 35558198080702531⟩)], (.emptyJointCubics [0, 1, 1])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 20609173760287889⟩), (true, ⟨false, 39336774898846414⟩)], [(false, ⟨false, 19428624985473994⟩), (true, ⟨false, 38214661141491441⟩), (false, ⟨false, 18618617811243051⟩), (true, ⟨false, 37514579879457662⟩), (false, ⟨false, 18140824489225231⟩), (true, ⟨false, 37407623847200139⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 541273635169761⟩), (true, ⟨false, 63300147622139395⟩)], [(false, ⟨false, 129049690⟩), (true, ⟨false, 62533009007404648⟩), (false, ⟨false, 29⟩), (true, ⟨false, 62533008824504549⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62533008824504507⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 572383073175548⟩), (true, ⟨false, 63039403560533248⟩)], [(false, ⟨false, 136466758⟩), (true, ⟨false, 62226846834958096⟩), (false, ⟨false, 31⟩), (true, ⟨false, 62226846641229476⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62226846641229431⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 541273635169761⟩), (true, ⟨false, 63300147622139395⟩)], [(false, ⟨false, 129049690⟩), (true, ⟨false, 62533009007404648⟩), (false, ⟨false, 29⟩), (true, ⟨false, 62533008824504549⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62533008824504507⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 572383073175548⟩), (true, ⟨false, 63039403560533248⟩)], [(false, ⟨false, 136466758⟩), (true, ⟨false, 62226846834958096⟩), (false, ⟨false, 31⟩), (true, ⟨false, 62226846641229476⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62226846641229431⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p48_91 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_48 specTight_bn_p48 5
      { pL := ⟨193, 400⟩, pU := ⟨194, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_91 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_92 : SlimCountTree1011 := .split 0 t_bn_p48_90 t_bn_p48_91

private theorem ok_bn_p48_92 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_92 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨192, 400⟩, pU := ⟨193, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨193, 400⟩, pU := ⟨194, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_47_eq pc_bn_p48_48_eq ok_bn_p48_90 ok_bn_p48_91

private def t_bn_p48_93 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 29143549069539375⟩), (true, ⟨false, 46793190366383902⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 21260238964705063⟩), (true, ⟨false, 40366426425987447⟩)], [(false, ⟨false, 20269508068996161⟩), (true, ⟨false, 39716858143380349⟩), (false, ⟨false, 19707703139150849⟩), (true, ⟨false, 39299515139605006⟩), (false, ⟨false, 19357968109008674⟩), (true, ⟨false, 39027371078969204⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 22338843240778566⟩), (true, ⟨false, 82859836185110476⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5022459], [0, 0, 0, 4770786], [0, 0, 0, 4519113], [0, 0, 0, 4267440], [0, 0, 0, 4015767]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 16511405248344347⟩), (true, ⟨false, 78165886798550894⟩)], [(true, ⟨false, 78014824876589195⟩), (true, ⟨false, 77981204674087318⟩), (true, ⟨false, 77973713661269446⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 5047284], [0, 0, 0, 4795610], [0, 0, 0, 4543937], [0, 0, 0, 4292264], [0, 0, 0, 4040591]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 28621127731289828⟩), (true, ⟨false, 45832016950981833⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 20609173760287889⟩), (true, ⟨false, 39336774898846414⟩)], [(false, ⟨false, 19428624985473994⟩), (true, ⟨false, 38214661141491441⟩), (false, ⟨false, 18618617811243051⟩), (true, ⟨false, 37514579879457662⟩), (false, ⟨false, 18140824489225231⟩), (true, ⟨false, 37407623847200139⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 22299430568838580⟩), (true, ⟨false, 82344536696811626⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4992887], [0, 0, 0, 4743318], [0, 0, 0, 4493749], [0, 0, 0, 4244181], [0, 0, 0, 3994612]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 16508257326566902⟩), (true, ⟨false, 77645273547723084⟩)], [(true, ⟨false, 77516721643747089⟩), (true, ⟨false, 77488009814910552⟩), (true, ⟨false, 77481588133662894⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 5017422], [0, 0, 0, 4767853], [0, 0, 0, 4518285], [0, 0, 0, 4268716], [0, 0, 0, 4019147]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p48_93 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_93 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_94 : SlimCountTree1011 := .split 3 t_bn_p48_92 t_bn_p48_93

private theorem ok_bn_p48_94 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_94 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_92 ok_bn_p48_93

private def t_bn_p48_95 : SlimCountTree1011 := .split 1 t_bn_p48_87 t_bn_p48_94

private theorem ok_bn_p48_95 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_95 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_87 ok_bn_p48_94

private def t_bn_p48_96 : SlimCountTree1011 := .split 2 t_bn_p48_80 t_bn_p48_95

private theorem ok_bn_p48_96 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_96 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_80 ok_bn_p48_95

private def t_bn_p48_97 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 51694387080874442⟩), (true, ⟨false, 2839788870449737⟩)], [(false, ⟨false, 50134036749003665⟩), (true, ⟨false, 2712318403256981⟩), (false, ⟨false, 49391255492920992⟩), (true, ⟨false, 2361124494709575⟩), (false, ⟨false, 49024480915777816⟩), (true, ⟨false, 2184538806268305⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 47723945248279839⟩), (true, ⟨false, 28884496863498200⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49494722661357894⟩), (true, ⟨false, 1347271546878038⟩)], [(false, ⟨false, 47702021996905723⟩), (true, ⟨false, 321214566⟩), (false, ⟨false, 46991182986753656⟩), (true, ⟨false, 75⟩), (false, ⟨false, 46991182817276429⟩), (true, ⟨false, 0⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 46544792461592766⟩), (true, ⟨false, 27565371614756790⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 51694387080874442⟩), (true, ⟨false, 2839788870449737⟩)], [(false, ⟨false, 50134036749003665⟩), (true, ⟨false, 2712318403256981⟩), (false, ⟨false, 49391255492920992⟩), (true, ⟨false, 2361124494709575⟩), (false, ⟨false, 49024480915777816⟩), (true, ⟨false, 2184538806268305⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 47723945248279839⟩), (true, ⟨false, 28884496863498200⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49494722661357894⟩), (true, ⟨false, 1347271546878038⟩)], [(false, ⟨false, 47702021996905723⟩), (true, ⟨false, 321214566⟩), (false, ⟨false, 46991182986753656⟩), (true, ⟨false, 75⟩), (false, ⟨false, 46991182817276429⟩), (true, ⟨false, 0⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 46544792461592766⟩), (true, ⟨false, 27565371614756790⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_97 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_97 = true := by
  prawitz_kernel_rfl

private def pc_bn_p48_98 : ProbSlabCache :=
  { n := 11, pL := ⟨194, 400⟩, pU := ⟨195, 400⟩,
    massTbl := [(⟨false, 738639122893947⟩, ⟨false, 779254393048530⟩), (⟨false, 7728687407841543⟩, ⟨false, 8072470265852245⟩), (⟨false, 36758391329978065⟩, ⟨false, 38011146397459620⟩), (⟨false, 104895897209937405⟩, ⟨false, 107390714579230500⟩), (⟨false, 199558048350612600⟩, ⟨false, 202269889595832300⟩), (⟨false, 265752913169352378⟩, ⟨false, 266682048612757470⟩), (⟨false, 251147171994538050⟩, ⟨false, 252789356429384544⟩), (⟨false, 168940885460958270⟩, ⟨false, 171755834507769930⟩), (⟨false, 79549834416082305⟩, ⟨false, 81688750558573620⟩), (⟨false, 24971954493074380⟩, ⟨false, 25901311152718485⟩), (⟨false, 4703455506462548⟩, ⟨false, 4927566511980585⟩), (⟨false, 402678891550633⟩, ⟨false, 426108855803200⟩)],
    cumHiTbl := [⟨false, 779254393048530⟩, ⟨false, 8851724658900775⟩, ⟨false, 46862871056360395⟩, ⟨false, 154253585635590895⟩, ⟨false, 356523475231423195⟩, ⟨false, 623205523844180665⟩, ⟨false, 874352695838719177⟩, ⟨false, 1043293581299677777⟩, ⟨false, 1122843415715760247⟩, ⟨false, 1147815370208834682⟩, ⟨false, 1152518825715297252⟩, ⟨false, 1152921504606847887⟩],
    cdfMidTbl := [⟨⟨false, 758699719611481⟩, ⟨false, 758699719611483⟩⟩, ⟨⟨false, 8657668333279437⟩, ⟨false, 8657668333279450⟩⟩, ⟨⟨false, 46038432210613182⟩, ⟨false, 46038432210613250⟩⟩, ⟨⟨false, 152177973438954957⟩, ⟨false, 152177973438955190⟩⟩, ⟨⟨false, 353094185301850167⟩, ⟨false, 353094185301850730⟩⟩, ⟨⟨false, 619320387200956539⟩, ⟨false, 619320387200957564⟩⟩, ⟨⟨false, 871296038146825851⟩, ⟨false, 871296038146827800⟩⟩, ⟨⟨false, 1041644540437307751⟩, ⟨false, 1041644540437310030⟩⟩, ⟨⟨false, 1122259585925139111⟩, ⟨false, 1122259585925141555⟩⟩, ⟨⟨false, 1147692880892508466⟩, ⟨false, 1147692880892510965⟩⟩, ⟨⟨false, 1152507261302390058⟩, ⟨false, 1152507261302392579⟩⟩, ⟨⟨false, 1152921504606845696⟩, ⟨false, 1152921504606848218⟩⟩] }

private theorem pc_bn_p48_98_eq :
    pc_bn_p48_98 = buildProbSlabCache specTight_bn_p48.n ⟨194, 400⟩ ⟨195, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p48_99 : ProbSlabCache :=
  { n := 11, pL := ⟨195, 400⟩, pU := ⟨196, 400⟩,
    massTbl := [(⟨false, 699957508996025⟩, ⟨false, 738639122893949⟩), (⟨false, 7397590144095239⟩, ⟨false, 7728687407841565⟩), (⟨false, 35537442849084990⟩, ⟨false, 36758391329978175⟩), (⟨false, 102431452917950805⟩, ⟨false, 104895897209937735⟩), (⟨false, 196829066391356520⟩, ⟨false, 199558048350613260⟩), (⟨false, 264754391263667844⟩, ⟨false, 265752913169353302⟩), (⟨false, 252789356429384082⟩, ⟨false, 254371866116073552⟩), (⟨false, 171755834507769600⟩, ⟨false, 174568927726717260⟩), (⟨false, 81688750558573455⟩, ⟨false, 83861543711854260⟩), (⟨false, 25901311152718375⟩, ⟨false, 26857618574384730⟩), (⟨false, 4927566511980563⟩, ⟨false, 5160875726058239⟩), (⟨false, 426108855803198⟩, ⟨false, 450771676607583⟩)],
    cumHiTbl := [⟨false, 738639122893949⟩, ⟨false, 8467326530735514⟩, ⟨false, 45225717860713689⟩, ⟨false, 150121615070651424⟩, ⟨false, 349679663421264684⟩, ⟨false, 615432576590617986⟩, ⟨false, 868221933020002530⟩, ⟨false, 1039977767527772460⟩, ⟨false, 1121666518086346080⟩, ⟨false, 1147567829239064565⟩, ⟨false, 1152495395751045150⟩, ⟨false, 1152921504606848350⟩],
    cdfMidTbl := [⟨⟨false, 719061888482260⟩, ⟨false, 719061888482261⟩⟩, ⟨⟨false, 8280639351470523⟩, ⟨false, 8280639351470546⟩⟩, ⟨⟨false, 44424609865265293⟩, ⟨false, 44424609865265371⟩⟩, ⟨⟨false, 148084456840036138⟩, ⟨false, 148084456840036381⟩⟩, ⟨⟨false, 346280056679329018⟩, ⟨false, 346280056679329591⟩⟩, ⟨⟨false, 611542333823653786⟩, ⟨false, 611542333823654821⟩⟩, ⟨⟨false, 865130476521529156⟩, ⟨false, 865130476521530653⟩⟩, ⟨⟨false, 1038293179621196206⟩, ⟨false, 1038293179621198033⟩⟩, ⟨⟨false, 1121064104941452676⟩, ⟨false, 1121064104941454668⟩⟩, ⟨⟨false, 1147440169978307011⟩, ⟨false, 1147440169978309058⟩⟩, ⟨⟨false, 1152483222022028296⟩, ⟨false, 1152483222022030365⟩⟩, ⟨⟨false, 1152921504606846039⟩, ⟨false, 1152921504606848109⟩⟩] }

private theorem pc_bn_p48_99_eq :
    pc_bn_p48_99 = buildProbSlabCache specTight_bn_p48.n ⟨195, 400⟩ ⟨196, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p48_100 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 41533082824941841⟩), (true, ⟨false, 56880859521355256⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 0 (.split 4 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 24737417007859916⟩), (true, ⟨false, 33532000394693780⟩)], [(false, ⟨false, 24737415136359070⟩), (true, ⟨false, 33531997972803693⟩), (false, ⟨false, 24737415136358625⟩), (true, ⟨false, 33531997972803117⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 16491612085279113⟩), (true, ⟨false, 41914999885850205⟩)], [(false, ⟨false, 16491610090906226⟩), (true, ⟨false, 41914997466004473⟩), (false, ⟨false, 16491610090905752⟩), (true, ⟨false, 41914997466003898⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 150331741379085361⟩), (true, ⟨false, 33531998523192488⟩)], [(false, ⟨false, 150331740828696120⟩), (true, ⟨false, 33531997972803247⟩), (false, ⟨false, 150331740828695990⟩), (true, ⟨false, 33531997972803117⟩)], (.emptyJointCubics [0, 1, 1])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 33109538108759428⟩), (true, ⟨false, 48977717700663908⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 34872143693656647⟩), (true, ⟨false, 50835518553113804⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 33976834581182940⟩), (true, ⟨false, 90631338694644829⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34000013563958191⟩), (true, ⟨false, 90660352254200738⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 8289922677660622⟩), (true, ⟨false, 50331563303696382⟩)], [(false, ⟨false, 8245805055971335⟩), (true, ⟨false, 50297996967207514⟩), (false, ⟨false, 8245805045452874⟩), (true, ⟨false, 50297996959204675⟩), (false, ⟨false, 8245805045452873⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7388377185664547⟩), (true, ⟨false, 68709460898935143⟩)], [(true, ⟨false, 68493065955999873⟩), (true, ⟨false, 68433187193989775⟩), (true, ⟨false, 68416572004666501⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6574335889340167⟩), (true, ⟨false, 67366033701136940⟩)], [(true, ⟨false, 67063589172137155⟩), (true, ⟨false, 66977916913093003⟩), (true, ⟨false, 66953555961330549⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 27483619276152647⟩), (true, ⟨false, 85844506219036759⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5447004], [0, 0, 0, 5322914], [0, 0, 0, 5198823], [0, 0, 0, 5074733], [0, 0, 0, 4950643]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 27409955127063726⟩), (true, ⟨false, 85535505449991777⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5429626], [0, 0, 0, 5306074], [0, 0, 0, 5182523], [0, 0, 0, 5058971], [0, 0, 0, 4935420]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_100 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_98 specTight_bn_p48 5
      { pL := ⟨194, 400⟩, pU := ⟨195, 400⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_100 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_101 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 40901605860526135⟩), (true, ⟨false, 55848375741087883⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34265629265640039⟩), (true, ⟨false, 49807667868812742⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 31939470441144126⟩), (true, ⟨false, 87676990350136949⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 33791051250185068⟩), (true, ⟨false, 89997758304698403⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5631103942324531⟩), (true, ⟨false, 65844301916792784⟩)], [(true, ⟨false, 65440699671888897⟩), (true, ⟨false, 65323136848520664⟩), (true, ⟨false, 65288705642510098⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 4592096297395717⟩), (true, ⟨false, 64183288047684444⟩)], [(true, ⟨false, 63667004764195570⟩), (true, ⟨false, 63511711114757684⟩), (true, ⟨false, 63464656582080180⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 27888797242260072⟩), (true, ⟨false, 85692251150163632⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5398198], [0, 0, 0, 5275582], [0, 0, 0, 5152967], [0, 0, 0, 5030352], [0, 0, 0, 4907737]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p48_101 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_99 specTight_bn_p48 5
      { pL := ⟨195, 400⟩, pU := ⟨196, 400⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_101 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_102 : SlimCountTree1011 := .split 0 t_bn_p48_100 t_bn_p48_101

private theorem ok_bn_p48_102 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_102 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨194, 400⟩, pU := ⟨195, 400⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨195, 400⟩, pU := ⟨196, 400⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_98_eq pc_bn_p48_99_eq ok_bn_p48_100 ok_bn_p48_101

private def t_bn_p48_103 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 41533082824941841⟩), (true, ⟨false, 56880859521355256⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34872143693656647⟩), (true, ⟨false, 50835518553113804⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 34000013563958191⟩), (true, ⟨false, 90660352254200738⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 28059330497817268⟩), (true, ⟨false, 86332753871190122⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 4 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 23495593298644098⟩), (true, ⟨false, 31103944119087086⟩)], [(false, ⟨false, 23495591408638641⟩), (true, ⟨false, 31103941572507882⟩), (false, ⟨false, 23495591408638192⟩), (true, ⟨false, 31103941572507276⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 19264005743137725⟩), (true, ⟨false, 41926023442302961⟩)], [(false, ⟨false, 19169958942084728⟩), (false, ⟨false, 19139109017702572⟩), (false, ⟨false, 19128928893413264⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 42113671455564623⟩), (true, ⟨false, 56978110026488588⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 150331741485269893⟩), (true, ⟨false, 31103942229081179⟩)], [(false, ⟨false, 150331740828696145⟩), (true, ⟨false, 31103941572507431⟩), (false, ⟨false, 150331740828695990⟩), (true, ⟨false, 31103941572507276⟩)], (.emptyJointCubics [0, 1, 1])⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 33791051250185068⟩), (true, ⟨false, 89997758304698403⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 27888797242260072⟩), (true, ⟨false, 85692251150163632⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p48_103 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_103 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_104 : SlimCountTree1011 := .split 3 t_bn_p48_102 t_bn_p48_103

private theorem ok_bn_p48_104 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_104 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_102 ok_bn_p48_103

private def t_bn_p48_105 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 28039559251659112⟩), (true, ⟨false, 44816606715897514⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 19857183658411836⟩), (true, ⟨false, 38240742773485981⟩)], [(false, ⟨false, 18454330359978732⟩), (true, ⟨false, 37045376161913172⟩), (false, ⟨false, 18307063785383935⟩), (true, ⟨false, 37045375876915563⟩), (false, ⟨false, 18307063750272848⟩), (true, ⟨false, 37045375876915497⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 591601036021446⟩), (true, ⟨false, 62764903589690455⟩)], [(false, ⟨false, 141048677⟩), (true, ⟨false, 61923615205672675⟩), (false, ⟨false, 32⟩), (true, ⟨false, 61923615005093894⟩), (false, ⟨false, 0⟩), (true, ⟨false, 61923615005093848⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 591601036021446⟩), (true, ⟨false, 62764903589690455⟩)], [(false, ⟨false, 141048677⟩), (true, ⟨false, 61923615205672675⟩), (false, ⟨false, 32⟩), (true, ⟨false, 61923615005093894⟩), (false, ⟨false, 0⟩), (true, ⟨false, 61923615005093848⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 21557642286154480⟩), (true, ⟨false, 80945263957780818⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5452996], [0, 0, 0, 5329444], [0, 0, 0, 5205893], [0, 0, 0, 5082342], [0, 0, 0, 4958790]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p48_105 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_98 specTight_bn_p48 5
      { pL := ⟨194, 400⟩, pU := ⟨195, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_105 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_106 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 27397125629346918⟩), (true, ⟨false, 43745575349601291⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 18984439031735866⟩), (true, ⟨false, 37074191889527898⟩)], [(false, ⟨false, 18476412665598406⟩), (true, ⟨false, 36689975022142529⟩), (false, ⟨false, 18476412544475481⟩), (true, ⟨false, 36689974930538089⟩), (false, ⟨false, 18476412544475454⟩), (true, ⟨false, 36689974930538069⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 21490994830220683⟩), (true, ⟨false, 80634016325576539⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5435210], [0, 0, 0, 5312203], [0, 0, 0, 5189195], [0, 0, 0, 5066188], [0, 0, 0, 4943180]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 20900834068781979⟩), (true, ⟨false, 79629922113966767⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5419469], [0, 0, 0, 5297011], [0, 0, 0, 5174553], [0, 0, 0, 5052094], [0, 0, 0, 4929636]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 15240153332906710⟩), (true, ⟨false, 75080490468088865⟩)], [(true, ⟨false, 74881058132967650⟩), (true, ⟨false, 74835028369905388⟩), (true, ⟨false, 74824383183297169⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 5443351], [0, 0, 0, 5320892], [0, 0, 0, 5198434], [0, 0, 0, 5075975], [0, 0, 0, 4953517]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_106 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_99 specTight_bn_p48 5
      { pL := ⟨195, 400⟩, pU := ⟨196, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_106 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_107 : SlimCountTree1011 := .split 0 t_bn_p48_105 t_bn_p48_106

private theorem ok_bn_p48_107 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_107 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨194, 400⟩, pU := ⟨195, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨195, 400⟩, pU := ⟨196, 400⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_98_eq pc_bn_p48_99_eq ok_bn_p48_105 ok_bn_p48_106

private def t_bn_p48_108 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 28039559251659112⟩), (true, ⟨false, 44816606715897514⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 19857183658411836⟩), (true, ⟨false, 38240742773485981⟩)], [(false, ⟨false, 18454330359978732⟩), (true, ⟨false, 37045376161913172⟩), (false, ⟨false, 18307063785383935⟩), (true, ⟨false, 37045375876915563⟩), (false, ⟨false, 18307063750272848⟩), (true, ⟨false, 37045375876915497⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 22212909998505535⟩), (true, ⟨false, 81777059670184622⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 16457896736308129⟩), (true, ⟨false, 77077185785915218⟩)], [(true, ⟨false, 76965806968338283⟩), (true, ⟨false, 76940819235936619⟩), (true, ⟨false, 76935208912097898⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 4986559], [0, 0, 0, 4739138], [0, 0, 0, 4491718], [0, 0, 0, 4244297], [0, 0, 0, 3996877]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 4 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 26255956517338404⟩), (true, ⟨false, 34758925929380858⟩)], [(false, ⟨false, 26255954668465555⟩), (true, ⟨false, 34758923618405035⟩), (false, ⟨false, 26255954668465116⟩), (true, ⟨false, 34758923618404486⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17503971758264771⟩), (true, ⟨false, 43448656834909639⟩)], [(false, ⟨false, 17503969778977215⟩), (true, ⟨false, 43448654523006160⟩), (false, ⟨false, 17503969778976745⟩), (true, ⟨false, 43448654523005610⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 28806545613021450⟩), (true, ⟨false, 45074955840687375⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 150331741290799072⟩), (true, ⟨false, 34758924080507568⟩)], [(false, ⟨false, 150331740828696099⟩), (true, ⟨false, 34758923618404595⟩), (false, ⟨false, 150331740828695990⟩), (true, ⟨false, 34758923618404486⟩)], (.emptyJointCubics [0, 1, 1])⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 22079592500595734⟩), (true, ⟨false, 81157507738900612⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 16360636172539777⟩), (true, ⟨false, 76461610425228593⟩)], [(true, ⟨false, 76362106848397473⟩), (true, ⟨false, 76339667681262881⟩), (true, ⟨false, 76334603482013231⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 4954712], [0, 0, 0, 4709482], [0, 0, 0, 4464252], [0, 0, 0, 4219022], [0, 0, 0, 3973792]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p48_108 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_108 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_109 : SlimCountTree1011 := .split 3 t_bn_p48_107 t_bn_p48_108

private theorem ok_bn_p48_109 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_109 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_107 ok_bn_p48_108

private def t_bn_p48_110 : SlimCountTree1011 := .split 1 t_bn_p48_104 t_bn_p48_109

private theorem ok_bn_p48_110 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_110 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨669048, 4000000⟩, lamU := ⟨752679, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨752679, 4000000⟩, lamU := ⟨836310, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_104 ok_bn_p48_109

private def t_bn_p48_111 : SlimCountTree1011 := .split 2 t_bn_p48_97 t_bn_p48_110

private theorem ok_bn_p48_111 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_111 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_97 ok_bn_p48_110

private def t_bn_p48_112 : SlimCountTree1011 := .split 0 t_bn_p48_96 t_bn_p48_111

private theorem ok_bn_p48_112 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_112 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_96 ok_bn_p48_111

private def t_bn_p48_113 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55612596842567992⟩), (true, ⟨false, 5700242155628874⟩)], [(false, ⟨false, 54480442799706001⟩), (false, ⟨false, 54004897922385653⟩), (false, ⟨false, 53800542016022895⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 49885459294845092⟩), (true, ⟨false, 31366450236535613⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 53723087193571553⟩), (true, ⟨false, 4290803185313192⟩)], [(false, ⟨false, 52382156507650225⟩), (false, ⟨false, 51784861433936098⟩), (false, ⟨false, 51510966934752581⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 48836529871690872⟩), (true, ⟨false, 30150952514730225⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55612596842567992⟩), (true, ⟨false, 5700242155628874⟩)], [(false, ⟨false, 54480442799706001⟩), (false, ⟨false, 54004897922385653⟩), (false, ⟨false, 53800542016022895⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 49885459294845092⟩), (true, ⟨false, 31366450236535613⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 53723087193571553⟩), (true, ⟨false, 4290803185313192⟩)], [(false, ⟨false, 52382156507650225⟩), (false, ⟨false, 51784861433936098⟩), (false, ⟨false, 51510966934752581⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 48836529871690872⟩), (true, ⟨false, 30150952514730225⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_113 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_113 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_114 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.split 4 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 43863791572086207⟩), (true, ⟨false, 59921482292986159⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 67279], [0, 0, 0, 207367], [0, 0, 0, 347455], [0, 0, 0, 487543], [0, 0, 0, 627631]⟩) (.active ⟨[0, 0, 0, 2905901], [0, 0, 0, 2765813], [0, 0, 0, 2625725], [0, 0, 0, 2485637], [0, 0, 0, 2345549]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 43863791572086207⟩), (true, ⟨false, 59921482292986159⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 150331741471493828⟩), (true, ⟨false, 32028438250979715⟩)], [(false, ⟨false, 150331740828696142⟩), (true, ⟨false, 32028437608182029⟩), (false, ⟨false, 150331740828695990⟩), (true, ⟨false, 32028437608181877⟩)], (.emptyJointCubics [0, 1, 1])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 35555858447563908⟩), (true, ⟨false, 92957924195899198⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 4 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 43330549891063620⟩), (true, ⟨false, 58989696502229005⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 43330549891063620⟩), (true, ⟨false, 58989696502229005⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 150331741476174465⟩), (true, ⟨false, 31714326029777620⟩)], [(false, ⟨false, 150331740828696143⟩), (true, ⟨false, 31714325382299298⟩), (false, ⟨false, 150331740828695990⟩), (true, ⟨false, 31714325382299145⟩)], (.emptyJointCubics [0, 1, 1])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 35434471914007139⟩), (true, ⟨false, 92392555697190574⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43863793209045771⟩), (true, ⟨false, 59921482292986159⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35555858447563908⟩), (true, ⟨false, 92957924195899198⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43330548633167411⟩), (true, ⟨false, 58989696502229005⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35434471914007139⟩), (true, ⟨false, 92392555697190574⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30531500424642475⟩), (true, ⟨false, 48104538296518722⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 135585], [0, 0, 0, 415760], [0, 0, 0, 695936], [0, 0, 0, 976112], [0, 0, 0, 1256288]⟩) (.active ⟨[0, 0, 0, 2806104], [0, 0, 0, 2525928], [0, 0, 0, 2245752], [0, 0, 0, 1965576], [0, 0, 0, 1685401]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23638157201048114⟩), (true, ⟨false, 84025066953339235⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4019455], [0, 0, 0, 3767782], [0, 0, 0, 3516109], [0, 0, 0, 3264436], [0, 0, 0, 3012763]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30014273041213904⟩), (true, ⟨false, 47148254664774994⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23592645275984406⟩), (true, ⟨false, 83509047840500536⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3998271], [0, 0, 0, 3748703], [0, 0, 0, 3499134], [0, 0, 0, 3249565], [0, 0, 0, 2999997]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30531500424642475⟩), (true, ⟨false, 48104538296518722⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23638157201048114⟩), (true, ⟨false, 84025066953339235⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30014273041213904⟩), (true, ⟨false, 47148254664774994⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23592645275984406⟩), (true, ⟨false, 83509047840500536⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_114 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_114 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_115 : SlimCountTree1011 := .split 2 t_bn_p48_113 t_bn_p48_114

private theorem ok_bn_p48_115 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_115 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_113 ok_bn_p48_114

private def t_bn_p48_116 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 51694387080874442⟩), (true, ⟨false, 2839788870449737⟩)], [(false, ⟨false, 50134036749003665⟩), (true, ⟨false, 2712318403256981⟩), (false, ⟨false, 49391255492920992⟩), (true, ⟨false, 2361124494709575⟩), (false, ⟨false, 49024480915777816⟩), (true, ⟨false, 2184538806268305⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 47723945248279839⟩), (true, ⟨false, 28884496863498200⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49494722661357894⟩), (true, ⟨false, 1347271546878038⟩)], [(false, ⟨false, 47702021996905723⟩), (true, ⟨false, 321214566⟩), (false, ⟨false, 46991182986753656⟩), (true, ⟨false, 75⟩), (false, ⟨false, 46991182817276429⟩), (true, ⟨false, 0⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 46544792461592766⟩), (true, ⟨false, 27565371614756790⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 51694387080874442⟩), (true, ⟨false, 2839788870449737⟩)], [(false, ⟨false, 50134036749003665⟩), (true, ⟨false, 2712318403256981⟩), (false, ⟨false, 49391255492920992⟩), (true, ⟨false, 2361124494709575⟩), (false, ⟨false, 49024480915777816⟩), (true, ⟨false, 2184538806268305⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 47723945248279839⟩), (true, ⟨false, 28884496863498200⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49494722661357894⟩), (true, ⟨false, 1347271546878038⟩)], [(false, ⟨false, 47702021996905723⟩), (true, ⟨false, 321214566⟩), (false, ⟨false, 46991182986753656⟩), (true, ⟨false, 75⟩), (false, ⟨false, 46991182817276429⟩), (true, ⟨false, 0⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 46544792461592766⟩), (true, ⟨false, 27565371614756790⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_116 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_116 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_117 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42747184915684498⟩), (true, ⟨false, 58008647022740660⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 86422], [0, 0, 0, 565816], [0, 0, 0, 1045209], [0, 0, 0, 1524603], [0, 0, 0, 2003997]⟩) (.active ⟨[0, 0, 0, 2884253], [0, 0, 0, 2404859], [0, 0, 0, 1925465], [0, 0, 0, 1446071], [0, 0, 0, 966677]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35266269929857972⟩), (true, ⟨false, 91777926210301569⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42113671357843565⟩), (true, ⟨false, 56978110026488588⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 42426], [0, 0, 0, 323751], [0, 0, 0, 605076], [0, 0, 0, 886401], [0, 0, 0, 1167726]⟩) (.active ⟨[0, 0, 0, 2927310], [0, 0, 0, 2645985], [0, 0, 0, 2364660], [0, 0, 0, 2083335], [0, 0, 0, 1802010]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35051570301411835⟩), (true, ⟨false, 91114211586423770⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42747184915684498⟩), (true, ⟨false, 58008647022740660⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35266269929857972⟩), (true, ⟨false, 91777926210301569⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42113671357843565⟩), (true, ⟨false, 56978110026488588⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35051570301411835⟩), (true, ⟨false, 91114211586423770⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29439728620355715⟩), (true, ⟨false, 46138791805735921⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23500079230133106⟩), (true, ⟨false, 82940971267776615⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28806546176724607⟩), (true, ⟨false, 45074955840687375⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23360775735140096⟩), (true, ⟨false, 82320949504318140⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29439728620355715⟩), (true, ⟨false, 46138791805735921⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23500079230133106⟩), (true, ⟨false, 82940971267776615⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28806546176724607⟩), (true, ⟨false, 45074955840687375⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23360775735140096⟩), (true, ⟨false, 82320949504318140⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_117 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_117 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_118 : SlimCountTree1011 := .split 2 t_bn_p48_116 t_bn_p48_117

private theorem ok_bn_p48_118 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_118 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_116 ok_bn_p48_117

private def t_bn_p48_119 : SlimCountTree1011 := .split 0 t_bn_p48_115 t_bn_p48_118

private theorem ok_bn_p48_119 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_119 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_115 ok_bn_p48_118

private def t_bn_p48_120 : SlimCountTree1011 := .split 3 t_bn_p48_112 t_bn_p48_119

private theorem ok_bn_p48_120 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_120 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_112 ok_bn_p48_119

private def t_bn_p48_121 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_121 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_121 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_122 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 10774919754832654⟩), (true, ⟨false, 73876602743141247⟩)], [(true, ⟨false, 73010018424709545⟩), (true, ⟨false, 72785448050772185⟩), (true, ⟨false, 72726694131492104⟩)], (.ownSingle 11)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10774919754832654⟩), (true, ⟨false, 73876602743141247⟩)], [(true, ⟨false, 73010018424709545⟩), (true, ⟨false, 72785448050772185⟩), (true, ⟨false, 72726694131492104⟩)], (.ownSingle 10)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 5126712910041143⟩), (true, ⟨false, 69307072204988306⟩)], [(false, ⟨false, 5120889855655137⟩), (true, ⟨false, 67645276823583839⟩), (false, ⟨false, 4641885720797745⟩), (true, ⟨false, 67136723861748260⟩), (false, ⟨false, 4492069038003623⟩), (true, ⟨false, 66977676673800753⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 10806903206377549⟩), (true, ⟨false, 73369662418409133⟩)], [(true, ⟨false, 72531805125898616⟩), (true, ⟨false, 72313769665340450⟩), (true, ⟨false, 72256496706093073⟩)], (.ownSingle 11)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10806903206377549⟩), (true, ⟨false, 73369662418409133⟩)], [(true, ⟨false, 72531805125898616⟩), (true, ⟨false, 72313769665340450⟩), (true, ⟨false, 72256496706093073⟩)], (.ownSingle 10)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 5192741256612870⟩), (true, ⟨false, 68810863199754195⟩)], [(true, ⟨false, 67184066259018651⟩), (false, ⟨false, 4789166738264438⟩), (true, ⟨false, 66683747920512490⟩), (false, ⟨false, 4640987368268479⟩), (true, ⟨false, 66526533966111484⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 10774919754832654⟩), (true, ⟨false, 73876602743141247⟩)], [(true, ⟨false, 73010018424709545⟩), (true, ⟨false, 72785448050772185⟩), (true, ⟨false, 72726694131492104⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 5073355], [0, 0, 0, 4821682], [0, 0, 0, 4570008], [0, 0, 0, 4318335], [0, 0, 0, 4066662]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 5126712910041143⟩), (true, ⟨false, 69307072204988306⟩)], [(false, ⟨false, 5120889855655137⟩), (true, ⟨false, 67645276823583839⟩), (false, ⟨false, 4641885720797745⟩), (true, ⟨false, 67136723861748260⟩), (false, ⟨false, 4492069038003623⟩), (true, ⟨false, 66977676673800753⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 10806903206377549⟩), (true, ⟨false, 73369662418409133⟩)], [(true, ⟨false, 72531805125898616⟩), (true, ⟨false, 72313769665340450⟩), (true, ⟨false, 72256496706093073⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 5043198], [0, 0, 0, 4793629], [0, 0, 0, 4544061], [0, 0, 0, 4294492], [0, 0, 0, 4044923]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 5192741256612870⟩), (true, ⟨false, 68810863199754195⟩)], [(true, ⟨false, 67184066259018651⟩), (false, ⟨false, 4789166738264438⟩), (true, ⟨false, 66683747920512490⟩), (false, ⟨false, 4640987368268479⟩), (true, ⟨false, 66526533966111484⟩)], .emptyVarId⟩, [], [], 0, false⟩))))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 902892854459870⟩), (true, ⟨false, 66034691778128298⟩)], [(false, ⟨false, 215266430⟩), (true, ⟨false, 64742583301580689⟩), (false, ⟨false, 50⟩), (true, ⟨false, 64742582993518022⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64742582993517950⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 995349413869902⟩), (true, ⟨false, 65542633058611518⟩)], [(false, ⟨false, 237309791⟩), (true, ⟨false, 64113799183338701⟩), (false, ⟨false, 55⟩), (true, ⟨false, 64113798842678159⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64113798842678079⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 902892854459870⟩), (true, ⟨false, 66034691778128298⟩)], [(false, ⟨false, 215266430⟩), (true, ⟨false, 64742583301580689⟩), (false, ⟨false, 50⟩), (true, ⟨false, 64742582993518022⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64742582993517950⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 995349413869902⟩), (true, ⟨false, 65542633058611518⟩)], [(false, ⟨false, 237309791⟩), (true, ⟨false, 64113799183338701⟩), (false, ⟨false, 55⟩), (true, ⟨false, 64113798842678159⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64113798842678079⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_122 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_122 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_123 : SlimCountTree1011 := .split 2 t_bn_p48_121 t_bn_p48_122

private theorem ok_bn_p48_123 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_123 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_121 ok_bn_p48_122

private def t_bn_p48_124 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_124 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_124 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_125 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 10791582190516094⟩), (true, ⟨false, 72813427562249658⟩)], [(true, ⟨false, 71998533741490703⟩), (true, ⟨false, 71785377537180616⟩), (true, ⟨false, 71729104695854622⟩)], (.ownSingle 11)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10791582190516094⟩), (true, ⟨false, 72813427562249658⟩)], [(true, ⟨false, 71998533741490703⟩), (true, ⟨false, 71785377537180616⟩), (true, ⟨false, 71729104695854622⟩)], (.ownSingle 10)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 5211383458698173⟩), (true, ⟨false, 68262713834402201⟩)], [(true, ⟨false, 66664661161706397⟩), (false, ⟨false, 4868569108878522⟩), (true, ⟨false, 66170150401529289⟩), (false, ⟨false, 4721134355953289⟩), (true, ⟨false, 66013820826600582⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 9192347361577196⟩), (true, ⟨false, 70218195415319564⟩)], [(true, ⟨false, 69249030325483247⟩), (true, ⟨false, 68984836734394880⟩), (true, ⟨false, 68911969168384086⟩)], (.ownSingle 10)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10729267416320069⟩), (true, ⟨false, 72207802131750538⟩)], [(true, ⟨false, 71410153771384519⟩), (true, ⟨false, 71200214723136940⟩), (true, ⟨false, 71144454667874740⟩)], (.ownSingle 10)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 5182950540044907⟩), (true, ⟨false, 67662380648023311⟩)], [(true, ⟨false, 66086854017280104⟩), (false, ⟨false, 4880017051689872⟩), (true, ⟨false, 65595702026839070⟩), (false, ⟨false, 4732408980530331⟩), (true, ⟨false, 65439284024697058⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 10791582190516094⟩), (true, ⟨false, 72813427562249658⟩)], [(true, ⟨false, 71998533741490703⟩), (true, ⟨false, 71785377537180616⟩), (true, ⟨false, 71729104695854622⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 5012046], [0, 0, 0, 4764626], [0, 0, 0, 4517205], [0, 0, 0, 4269785], [0, 0, 0, 4022365]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 5211383458698173⟩), (true, ⟨false, 68262713834402201⟩)], [(true, ⟨false, 66664661161706397⟩), (false, ⟨false, 4868569108878522⟩), (true, ⟨false, 66170150401529289⟩), (false, ⟨false, 4721134355953289⟩), (true, ⟨false, 66013820826600582⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 10729267416320069⟩), (true, ⟨false, 72207802131750538⟩)], [(true, ⟨false, 71410153771384519⟩), (true, ⟨false, 71200214723136940⟩), (true, ⟨false, 71144454667874740⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 4979919], [0, 0, 0, 4734689], [0, 0, 0, 4489459], [0, 0, 0, 4244229], [0, 0, 0, 3998999]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 5182950540044907⟩), (true, ⟨false, 67662380648023311⟩)], [(true, ⟨false, 66086854017280104⟩), (false, ⟨false, 4880017051689872⟩), (true, ⟨false, 65595702026839070⟩), (false, ⟨false, 4732408980530331⟩), (true, ⟨false, 65439284024697058⟩)], .emptyVarId⟩, [], [], 0, false⟩))))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1040423318479441⟩), (true, ⟨false, 64995559384543982⟩)], [(false, ⟨false, 248056248⟩), (true, ⟨false, 63496876633581562⟩), (false, ⟨false, 58⟩), (true, ⟨false, 63496876276267750⟩), (false, ⟨false, 0⟩), (true, ⟨false, 63496876276267666⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1038420001615233⟩), (true, ⟨false, 64393034206432693⟩)], [(false, ⟨false, 247578620⟩), (true, ⟨false, 62891523544383835⟩), (false, ⟨false, 58⟩), (true, ⟨false, 62891523186395797⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62891523186395713⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1040423318479441⟩), (true, ⟨false, 64995559384543982⟩)], [(false, ⟨false, 248056248⟩), (true, ⟨false, 63496876633581562⟩), (false, ⟨false, 58⟩), (true, ⟨false, 63496876276267750⟩), (false, ⟨false, 0⟩), (true, ⟨false, 63496876276267666⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1038420001615233⟩), (true, ⟨false, 64393034206432693⟩)], [(false, ⟨false, 247578620⟩), (true, ⟨false, 62891523544383835⟩), (false, ⟨false, 58⟩), (true, ⟨false, 62891523186395797⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62891523186395713⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_125 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_125 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_126 : SlimCountTree1011 := .split 2 t_bn_p48_124 t_bn_p48_125

private theorem ok_bn_p48_126 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_126 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_124 ok_bn_p48_125

private def t_bn_p48_127 : SlimCountTree1011 := .split 0 t_bn_p48_123 t_bn_p48_126

private theorem ok_bn_p48_127 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_127 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_123 ok_bn_p48_126

private def t_bn_p48_128 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_128 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_128 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_129 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 10774919754832654⟩), (true, ⟨false, 73876602743141247⟩)], [(true, ⟨false, 73010018424709545⟩), (true, ⟨false, 72785448050772185⟩), (true, ⟨false, 72726694131492104⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 5126712910041143⟩), (true, ⟨false, 69307072204988306⟩)], [(false, ⟨false, 5120889855655137⟩), (true, ⟨false, 67645276823583839⟩), (false, ⟨false, 4641885720797745⟩), (true, ⟨false, 67136723861748260⟩), (false, ⟨false, 4492069038003623⟩), (true, ⟨false, 66977676673800753⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 10806903206377549⟩), (true, ⟨false, 73369662418409133⟩)], [(true, ⟨false, 72531805125898616⟩), (true, ⟨false, 72313769665340450⟩), (true, ⟨false, 72256496706093073⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 5192741256612870⟩), (true, ⟨false, 68810863199754195⟩)], [(true, ⟨false, 67184066259018651⟩), (false, ⟨false, 4789166738264438⟩), (true, ⟨false, 66683747920512490⟩), (false, ⟨false, 4640987368268479⟩), (true, ⟨false, 66526533966111484⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12094465341866892⟩), (true, ⟨false, 75384069717239448⟩)], [(true, ⟨false, 74321084970801168⟩), (true, ⟨false, 74051693257404404⟩), (true, ⟨false, 73982647154209425⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12120101315166071⟩), (true, ⟨false, 74873666344202575⟩)], [(true, ⟨false, 73842528688742600⟩), (true, ⟨false, 73580169022974285⟩), (true, ⟨false, 73512669894986096⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 902892854459870⟩), (true, ⟨false, 66034691778128298⟩)], [(false, ⟨false, 215266430⟩), (true, ⟨false, 64742583301580689⟩), (false, ⟨false, 50⟩), (true, ⟨false, 64742582993518022⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64742582993517950⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 995349413869902⟩), (true, ⟨false, 65542633058611518⟩)], [(false, ⟨false, 237309791⟩), (true, ⟨false, 64113799183338701⟩), (false, ⟨false, 55⟩), (true, ⟨false, 64113798842678159⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64113798842678079⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 902892854459870⟩), (true, ⟨false, 66034691778128298⟩)], [(false, ⟨false, 215266430⟩), (true, ⟨false, 64742583301580689⟩), (false, ⟨false, 50⟩), (true, ⟨false, 64742582993518022⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64742582993517950⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 995349413869902⟩), (true, ⟨false, 65542633058611518⟩)], [(false, ⟨false, 237309791⟩), (true, ⟨false, 64113799183338701⟩), (false, ⟨false, 55⟩), (true, ⟨false, 64113798842678159⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64113798842678079⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_129 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_129 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_130 : SlimCountTree1011 := .split 2 t_bn_p48_128 t_bn_p48_129

private theorem ok_bn_p48_130 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_130 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_128 ok_bn_p48_129

private def t_bn_p48_131 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 72418985237074756⟩), (true, ⟨false, 20579018778603422⟩)], [(false, ⟨false, 70795398159669774⟩), (false, ⟨false, 70382306403915713⟩), (false, ⟨false, 70275174848026520⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 72418985237074756⟩), (true, ⟨false, 20579018778603422⟩)], [(false, ⟨false, 70795398159669774⟩), (false, ⟨false, 70382306403915713⟩), (false, ⟨false, 70275174848026520⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p48_131 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_131 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_132 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 10791582190516094⟩), (true, ⟨false, 72813427562249658⟩)], [(true, ⟨false, 71998533741490703⟩), (true, ⟨false, 71785377537180616⟩), (true, ⟨false, 71729104695854622⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 5211383458698173⟩), (true, ⟨false, 68262713834402201⟩)], [(true, ⟨false, 66664661161706397⟩), (false, ⟨false, 4868569108878522⟩), (true, ⟨false, 66170150401529289⟩), (false, ⟨false, 4721134355953289⟩), (true, ⟨false, 66013820826600582⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 10729267416320069⟩), (true, ⟨false, 72207802131750538⟩)], [(true, ⟨false, 71410153771384519⟩), (true, ⟨false, 71200214723136940⟩), (true, ⟨false, 71144454667874740⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 5182950540044907⟩), (true, ⟨false, 67662380648023311⟩)], [(true, ⟨false, 66086854017280104⟩), (false, ⟨false, 4880017051689872⟩), (true, ⟨false, 65595702026839070⟩), (false, ⟨false, 4732408980530331⟩), (true, ⟨false, 65439284024697058⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12098496920287261⟩), (true, ⟨false, 74314390369220257⟩)], [(true, ⟨false, 73309301896905956⟩), (true, ⟨false, 73052307075172445⟩), (true, ⟨false, 72985873853022877⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12029963349005152⟩), (true, ⟨false, 73706155889572935⟩)], [(true, ⟨false, 72721371139224799⟩), (true, ⟨false, 72468079231884276⟩), (true, ⟨false, 72402224596007934⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1040423318479441⟩), (true, ⟨false, 64995559384543982⟩)], [(false, ⟨false, 248056248⟩), (true, ⟨false, 63496876633581562⟩), (false, ⟨false, 58⟩), (true, ⟨false, 63496876276267750⟩), (false, ⟨false, 0⟩), (true, ⟨false, 63496876276267666⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1038420001615233⟩), (true, ⟨false, 64393034206432693⟩)], [(false, ⟨false, 247578620⟩), (true, ⟨false, 62891523544383835⟩), (false, ⟨false, 58⟩), (true, ⟨false, 62891523186395797⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62891523186395713⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1040423318479441⟩), (true, ⟨false, 64995559384543982⟩)], [(false, ⟨false, 248056248⟩), (true, ⟨false, 63496876633581562⟩), (false, ⟨false, 58⟩), (true, ⟨false, 63496876276267750⟩), (false, ⟨false, 0⟩), (true, ⟨false, 63496876276267666⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1038420001615233⟩), (true, ⟨false, 64393034206432693⟩)], [(false, ⟨false, 247578620⟩), (true, ⟨false, 62891523544383835⟩), (false, ⟨false, 58⟩), (true, ⟨false, 62891523186395797⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62891523186395713⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_132 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_132 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_133 : SlimCountTree1011 := .split 2 t_bn_p48_131 t_bn_p48_132

private theorem ok_bn_p48_133 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_133 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_131 ok_bn_p48_132

private def t_bn_p48_134 : SlimCountTree1011 := .split 0 t_bn_p48_130 t_bn_p48_133

private theorem ok_bn_p48_134 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_134 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_130 ok_bn_p48_133

private def t_bn_p48_135 : SlimCountTree1011 := .split 3 t_bn_p48_127 t_bn_p48_134

private theorem ok_bn_p48_135 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_135 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_127 ok_bn_p48_134

private def t_bn_p48_136 : SlimCountTree1011 := .split 1 t_bn_p48_120 t_bn_p48_135

private theorem ok_bn_p48_136 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_136 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_120 ok_bn_p48_135

private def t_bn_p48_137 : SlimCountTree1011 := .split 3 t_bn_p48_79 t_bn_p48_136

private theorem ok_bn_p48_137 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_137 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_79 ok_bn_p48_136

private def t_bn_p48_138 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62250145801635687⟩), (true, ⟨false, 10879302681609973⟩)], [(false, ⟨false, 58908783183567472⟩), (false, ⟨false, 57708004823290651⟩), (false, ⟨false, 57251228926582635⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 22775300617332146⟩), (true, ⟨false, 74138962180782881⟩)], [(true, ⟨false, 72354508869687417⟩), (true, ⟨false, 72037499669095662⟩), (true, ⟨false, 71980207448724704⟩)], (.ownSingle 9)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward))) (.split 2 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 69603598688622050⟩), (true, ⟨false, 16030869080041317⟩)], [(false, ⟨false, 67184949990732348⟩), (false, ⟨false, 66439935131115304⟩), (false, ⟨false, 66202819302182655⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58315800770604451⟩), (true, ⟨false, 5625826912777407⟩)], [(false, ⟨false, 54419222807537389⟩), (true, ⟨false, 4315797702136974⟩), (false, ⟨false, 52608978022515738⟩), (true, ⟨false, 3444197344899405⟩), (false, ⟨false, 51697105081823309⟩), (true, ⟨false, 2986771454315049⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 65897008844269208⟩), (true, ⟨false, 12938568194940520⟩)], [(false, ⟨false, 62737751862852945⟩), (false, ⟨false, 61675683064921865⟩), (false, ⟨false, 61300970702073863⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p48_138 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_138 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_139 : SlimCountTree1011 :=
  (.split 2 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 69603598688622050⟩), (true, ⟨false, 16030869080041317⟩)], [(false, ⟨false, 67184949990732348⟩), (false, ⟨false, 66439935131115304⟩), (false, ⟨false, 66202819302182655⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58315800770604451⟩), (true, ⟨false, 5625826912777407⟩)], [(false, ⟨false, 54419222807537389⟩), (true, ⟨false, 4315797702136974⟩), (false, ⟨false, 52608978022515738⟩), (true, ⟨false, 3444197344899405⟩), (false, ⟨false, 51697105081823309⟩), (true, ⟨false, 2986771454315049⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 67854273513584214⟩), (true, ⟨false, 14353611601630152⟩)], [(false, ⟨false, 64851796296576304⟩), (false, ⟨false, 63883840809669186⟩), (false, ⟨false, 63557992072574718⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward)))

private theorem ok_bn_p48_139 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨501786, 2000000⟩, lamU := ⟨585417, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_139 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_140 : SlimCountTree1011 :=
  (.split 2 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 71076399780309703⟩), (true, ⟨false, 17189305974429406⟩)], [(false, ⟨false, 68496998246428536⟩), (false, ⟨false, 67723030014838777⟩), (false, ⟨false, 67482869291338300⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 67854273513584214⟩), (true, ⟨false, 14353611601630152⟩)], [(false, ⟨false, 64851796296576304⟩), (false, ⟨false, 63883840809669186⟩), (false, ⟨false, 63557992072574718⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward)))

private theorem ok_bn_p48_140 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨501786, 2000000⟩, lamU := ⟨585417, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_140 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_141 : SlimCountTree1011 := .split 3 t_bn_p48_139 t_bn_p48_140

private theorem ok_bn_p48_141 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨501786, 2000000⟩, lamU := ⟨585417, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_141 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨501786, 2000000⟩, lamU := ⟨585417, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨501786, 2000000⟩, lamU := ⟨585417, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_139 ok_bn_p48_140

private def t_bn_p48_142 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p48_142 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨585417, 2000000⟩, lamU := ⟨669048, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_142 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_143 : SlimCountTree1011 := .split 1 t_bn_p48_141 t_bn_p48_142

private theorem ok_bn_p48_143 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_143 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨501786, 2000000⟩, lamU := ⟨585417, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨585417, 2000000⟩, lamU := ⟨669048, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_141 ok_bn_p48_142

private def t_bn_p48_144 : SlimCountTree1011 := .split 3 t_bn_p48_138 t_bn_p48_143

private theorem ok_bn_p48_144 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_144 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_138 ok_bn_p48_143

private def t_bn_p48_145 : SlimCountTree1011 := .split 1 t_bn_p48_137 t_bn_p48_144

private theorem ok_bn_p48_145 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_145 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_137 ok_bn_p48_144

private def t_bn_p48_146 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 100049287292320777⟩), (true, ⟨false, 54910871802684521⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 51079913854227981⟩), (true, ⟨false, 2459018915⟩)], [(false, ⟨false, 51079911395209651⟩), (true, ⟨false, 585⟩), (false, ⟨false, 51079911395209066⟩), (true, ⟨false, 0⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 34053276712168643⟩), (true, ⟨false, 17719403206343219⟩)], [(false, ⟨false, 34053274263473292⟩), (true, ⟨false, 17719400757647868⟩), (false, ⟨false, 34053274263472710⟩), (true, ⟨false, 17719400757647286⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 92743661215480050⟩), (true, ⟨false, 44794591542218537⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43863793209045771⟩), (true, ⟨false, 59921482292986159⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35555858447563908⟩), (true, ⟨false, 92957924195899198⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43330548633167411⟩), (true, ⟨false, 58989696502229005⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35434471914007139⟩), (true, ⟨false, 92392555697190574⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43863793209045771⟩), (true, ⟨false, 59921482292986159⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35555858447563908⟩), (true, ⟨false, 92957924195899198⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43330548633167411⟩), (true, ⟨false, 58989696502229005⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35434471914007139⟩), (true, ⟨false, 92392555697190574⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30531500424642475⟩), (true, ⟨false, 48104538296518722⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23638157201048114⟩), (true, ⟨false, 84025066953339235⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30014273041213904⟩), (true, ⟨false, 47148254664774994⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23592645275984406⟩), (true, ⟨false, 83509047840500536⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30531500424642475⟩), (true, ⟨false, 48104538296518722⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23638157201048114⟩), (true, ⟨false, 84025066953339235⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30014273041213904⟩), (true, ⟨false, 47148254664774994⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23592645275984406⟩), (true, ⟨false, 83509047840500536⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p48_146 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_146 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_147 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 97273932743525526⟩), (true, ⟨false, 52275778990369778⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 52020381982486590⟩), (true, ⟨false, 2445004848⟩)], [(false, ⟨false, 52020379537482323⟩), (true, ⟨false, 581⟩), (false, ⟨false, 52020379537481742⟩), (true, ⟨false, 0⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 34680255469406533⟩), (true, ⟨false, 17379464253620949⟩)], [(false, ⟨false, 34680253024988408⟩), (true, ⟨false, 17379461809202824⟩), (false, ⟨false, 34680253024987827⟩), (true, ⟨false, 17379461809202243⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 89810173447397289⟩), (true, ⟨false, 42100091249749808⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42747184915684498⟩), (true, ⟨false, 58008647022740660⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35266269929857972⟩), (true, ⟨false, 91777926210301569⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42113671357843565⟩), (true, ⟨false, 56978110026488588⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35051570301411835⟩), (true, ⟨false, 91114211586423770⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42747184915684498⟩), (true, ⟨false, 58008647022740660⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35266269929857972⟩), (true, ⟨false, 91777926210301569⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42113671357843565⟩), (true, ⟨false, 56978110026488588⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35051570301411835⟩), (true, ⟨false, 91114211586423770⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29439728620355715⟩), (true, ⟨false, 46138791805735921⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23500079230133106⟩), (true, ⟨false, 82940971267776615⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28806546176724607⟩), (true, ⟨false, 45074955840687375⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23360775735140096⟩), (true, ⟨false, 82320949504318140⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29439728620355715⟩), (true, ⟨false, 46138791805735921⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23500079230133106⟩), (true, ⟨false, 82940971267776615⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28806546176724607⟩), (true, ⟨false, 45074955840687375⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23360775735140096⟩), (true, ⟨false, 82320949504318140⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p48_147 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_147 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_148 : SlimCountTree1011 := .split 0 t_bn_p48_146 t_bn_p48_147

private theorem ok_bn_p48_148 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_148 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_146 ok_bn_p48_147

private def t_bn_p48_149 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 99988078129846352⟩), (true, ⟨false, 55382684209835381⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74747624807679716⟩), (true, ⟨false, 117818740990796642⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66924537054862091⟩), (true, ⟨false, 113678368709465962⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 99463194039116310⟩), (true, ⟨false, 54640122632309279⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75855240746943833⟩), (true, ⟨false, 118542112727325441⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68212927094621878⟩), (true, ⟨false, 114585167913370008⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p48_149 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_149 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_150 : SlimCountTree1011 := .split 3 t_bn_p48_148 t_bn_p48_149

private theorem ok_bn_p48_150 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_150 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_148 ok_bn_p48_149

private def t_bn_p48_151 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_151 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_151 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_152 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12094465341866892⟩), (true, ⟨false, 75384069717239448⟩)], [(true, ⟨false, 74321084970801168⟩), (true, ⟨false, 74051693257404404⟩), (true, ⟨false, 73982647154209425⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12120101315166071⟩), (true, ⟨false, 74873666344202575⟩)], [(true, ⟨false, 73842528688742600⟩), (true, ⟨false, 73580169022974285⟩), (true, ⟨false, 73512669894986096⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12094465341866892⟩), (true, ⟨false, 75384069717239448⟩)], [(true, ⟨false, 74321084970801168⟩), (true, ⟨false, 74051693257404404⟩), (true, ⟨false, 73982647154209425⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12120101315166071⟩), (true, ⟨false, 74873666344202575⟩)], [(true, ⟨false, 73842528688742600⟩), (true, ⟨false, 73580169022974285⟩), (true, ⟨false, 73512669894986096⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 902892854459870⟩), (true, ⟨false, 66034691778128298⟩)], [(false, ⟨false, 215266430⟩), (true, ⟨false, 64742583301580689⟩), (false, ⟨false, 50⟩), (true, ⟨false, 64742582993518022⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64742582993517950⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 995349413869902⟩), (true, ⟨false, 65542633058611518⟩)], [(false, ⟨false, 237309791⟩), (true, ⟨false, 64113799183338701⟩), (false, ⟨false, 55⟩), (true, ⟨false, 64113798842678159⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64113798842678079⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 902892854459870⟩), (true, ⟨false, 66034691778128298⟩)], [(false, ⟨false, 215266430⟩), (true, ⟨false, 64742583301580689⟩), (false, ⟨false, 50⟩), (true, ⟨false, 64742582993518022⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64742582993517950⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 995349413869902⟩), (true, ⟨false, 65542633058611518⟩)], [(false, ⟨false, 237309791⟩), (true, ⟨false, 64113799183338701⟩), (false, ⟨false, 55⟩), (true, ⟨false, 64113798842678159⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64113798842678079⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_152 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_152 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_153 : SlimCountTree1011 := .split 2 t_bn_p48_151 t_bn_p48_152

private theorem ok_bn_p48_153 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_153 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_151 ok_bn_p48_152

private def t_bn_p48_154 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 80033877218428457⟩), (true, ⟨false, 30279516685799377⟩)], [(false, ⟨false, 79632635108374224⟩), (false, ⟨false, 79555514064445015⟩), (false, ⟨false, 79540637835083521⟩)], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 72418985237074756⟩), (true, ⟨false, 20579018778603422⟩)], [(false, ⟨false, 70795398159669774⟩), (false, ⟨false, 70382306403915713⟩), (false, ⟨false, 70275174848026520⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 73975723978587148⟩), (true, ⟨false, 22033361315363657⟩)], [(false, ⟨false, 72540463293720622⟩), (false, ⟨false, 72186243719505590⟩), (false, ⟨false, 72097401129394838⟩)], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 72418985237074756⟩), (true, ⟨false, 20579018778603422⟩)], [(false, ⟨false, 70795398159669774⟩), (false, ⟨false, 70382306403915713⟩), (false, ⟨false, 70275174848026520⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p48_154 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_154 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_155 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12098496920287261⟩), (true, ⟨false, 74314390369220257⟩)], [(true, ⟨false, 73309301896905956⟩), (true, ⟨false, 73052307075172445⟩), (true, ⟨false, 72985873853022877⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12029963349005152⟩), (true, ⟨false, 73706155889572935⟩)], [(true, ⟨false, 72721371139224799⟩), (true, ⟨false, 72468079231884276⟩), (true, ⟨false, 72402224596007934⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12098496920287261⟩), (true, ⟨false, 74314390369220257⟩)], [(true, ⟨false, 73309301896905956⟩), (true, ⟨false, 73052307075172445⟩), (true, ⟨false, 72985873853022877⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12029963349005152⟩), (true, ⟨false, 73706155889572935⟩)], [(true, ⟨false, 72721371139224799⟩), (true, ⟨false, 72468079231884276⟩), (true, ⟨false, 72402224596007934⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1040423318479441⟩), (true, ⟨false, 64995559384543982⟩)], [(false, ⟨false, 248056248⟩), (true, ⟨false, 63496876633581562⟩), (false, ⟨false, 58⟩), (true, ⟨false, 63496876276267750⟩), (false, ⟨false, 0⟩), (true, ⟨false, 63496876276267666⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1038420001615233⟩), (true, ⟨false, 64393034206432693⟩)], [(false, ⟨false, 247578620⟩), (true, ⟨false, 62891523544383835⟩), (false, ⟨false, 58⟩), (true, ⟨false, 62891523186395797⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62891523186395713⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1040423318479441⟩), (true, ⟨false, 64995559384543982⟩)], [(false, ⟨false, 248056248⟩), (true, ⟨false, 63496876633581562⟩), (false, ⟨false, 58⟩), (true, ⟨false, 63496876276267750⟩), (false, ⟨false, 0⟩), (true, ⟨false, 63496876276267666⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1038420001615233⟩), (true, ⟨false, 64393034206432693⟩)], [(false, ⟨false, 247578620⟩), (true, ⟨false, 62891523544383835⟩), (false, ⟨false, 58⟩), (true, ⟨false, 62891523186395797⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62891523186395713⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_155 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_155 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_156 : SlimCountTree1011 := .split 2 t_bn_p48_154 t_bn_p48_155

private theorem ok_bn_p48_156 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_156 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_154 ok_bn_p48_155

private def t_bn_p48_157 : SlimCountTree1011 := .split 0 t_bn_p48_153 t_bn_p48_156

private theorem ok_bn_p48_157 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_157 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_153 ok_bn_p48_156

private def t_bn_p48_158 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 82403739592000908⟩), (true, ⟨false, 32973971779012450⟩)], [(false, ⟨false, 82322003603807343⟩), (false, ⟨false, 82306976681475503⟩), (false, ⟨false, 82304215385913703⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74987067598028566⟩), (true, ⟨false, 23332636428294154⟩)], [(false, ⟨false, 73735568354844050⟩), (false, ⟨false, 73435265985664191⟩), (false, ⟨false, 73362224940141288⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7538344412536815⟩), (true, ⟨false, 69496015412524803⟩)], [(true, ⟨false, 67929199416543511⟩), (true, ⟨false, 67489580277945993⟩), (true, ⟨false, 67363779704745403⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10184630847686342⟩), (true, ⟨false, 72390630503609931⟩)], [(true, ⟨false, 71145647489843091⟩), (true, ⟨false, 70815492464884726⟩), (true, ⟨false, 70726676052093335⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 52281944566172917⟩), (true, ⟨false, 101045882547248580⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p48_158 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 5
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_158 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_159 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 82005176961250083⟩), (true, ⟨false, 32201437302890963⟩)], [(false, ⟨false, 81779321294981902⟩), (false, ⟨false, 81737370351606749⟩), (false, ⟨false, 81729558112729654⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74589369486911234⟩), (true, ⟨false, 22564718273053528⟩)], [(false, ⟨false, 73173971515052836⟩), (false, ⟨false, 72829849020617828⟩), (false, ⟨false, 72744870180925681⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12098496920287261⟩), (true, ⟨false, 74314390369220257⟩)], [(true, ⟨false, 73309301896905956⟩), (true, ⟨false, 73052307075172445⟩), (true, ⟨false, 72985873853022877⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12029963349005152⟩), (true, ⟨false, 73706155889572935⟩)], [(true, ⟨false, 72721371139224799⟩), (true, ⟨false, 72468079231884276⟩), (true, ⟨false, 72402224596007934⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 57964917842954510⟩), (true, ⟨false, 107142583554870224⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1040423318479441⟩), (true, ⟨false, 64995559384543982⟩)], [(false, ⟨false, 248056248⟩), (true, ⟨false, 63496876633581562⟩), (false, ⟨false, 58⟩), (true, ⟨false, 63496876276267750⟩), (false, ⟨false, 0⟩), (true, ⟨false, 63496876276267666⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1038420001615233⟩), (true, ⟨false, 64393034206432693⟩)], [(false, ⟨false, 247578620⟩), (true, ⟨false, 62891523544383835⟩), (false, ⟨false, 58⟩), (true, ⟨false, 62891523186395797⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62891523186395713⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p48_159 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 5
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_159 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_160 : SlimCountTree1011 := .split 0 t_bn_p48_158 t_bn_p48_159

private theorem ok_bn_p48_160 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_160 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_158 ok_bn_p48_159

private def t_bn_p48_161 : SlimCountTree1011 := .split 3 t_bn_p48_157 t_bn_p48_160

private theorem ok_bn_p48_161 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_161 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_157 ok_bn_p48_160

private def t_bn_p48_162 : SlimCountTree1011 := .split 1 t_bn_p48_150 t_bn_p48_161

private theorem ok_bn_p48_162 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_162 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_150 ok_bn_p48_161

private def t_bn_p48_163 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[(false, ⟨false, 156009983329030537⟩), (true, ⟨false, 156009983329030537⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 167789386468273490⟩), (true, ⟨false, 167789386468273490⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 161127245002024450⟩), (true, ⟨false, 161127245002024450⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_bn_p48_163 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_163 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_164 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 70055934854445934⟩), (true, ⟨false, 22915061688324090⟩)], [(false, ⟨false, 68571543136720433⟩), (false, ⟨false, 68241170178414611⟩), (false, ⟨false, 68166348848574964⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 46408284203250377⟩), (true, ⟨false, 94078755271891399⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 35760160665850341⟩), (true, ⟨false, 85917639336096916⟩)], [(true, ⟨false, 85367273826397250⟩), (true, ⟨false, 85293158493306749⟩), (true, ⟨false, 85283135371849567⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39025171704169430⟩), (true, ⟨false, 89619122613885832⟩)], [(true, ⟨false, 89311507509068914⟩), (true, ⟨false, 89271514831437507⟩), (true, ⟨false, 89266312039106653⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 73039331620547880⟩), (true, ⟨false, 24915918274518649⟩)], [(false, ⟨false, 71643426479512298⟩), (false, ⟨false, 71346477267757698⟩), (false, ⟨false, 71282352136146641⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 50684631533821322⟩), (true, ⟨false, 98526680550892539⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 38554401606454746⟩), (true, ⟨false, 88741255608299106⟩)], [(true, ⟨false, 88467252830291398⟩), (true, ⟨false, 88431283876569208⟩), (true, ⟨false, 88426546710585509⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 42112564638546733⟩), (true, ⟨false, 92426238782990348⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 34037661625841008⟩), (true, ⟨false, 83213756069822679⟩)], [(true, ⟨false, 82607680271555324⟩), (true, ⟨false, 82524240915690524⟩), (true, ⟨false, 82512703578845273⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_164 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_164 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_165 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84870443300574613⟩), (true, ⟨false, 34952219145824415⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77540096424993675⟩), (true, ⟨false, 25368852897382879⟩)], [(false, ⟨false, 76488971585586215⟩), (false, ⟨false, 76246760542081367⟩), (false, ⟨false, 76190344507346828⟩)], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 61404672468025834⟩), (true, ⟨false, 111845283098144597⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 48972835219398292⟩), (true, ⟨false, 101330978613919784⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 902892854459870⟩), (true, ⟨false, 66034691778128298⟩)], [(false, ⟨false, 215266430⟩), (true, ⟨false, 64742583301580689⟩), (false, ⟨false, 50⟩), (true, ⟨false, 64742582993518022⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64742582993517950⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 590018057637456⟩), (true, ⟨false, 64963096198451445⟩)], [(false, ⟨false, 140671265⟩), (true, ⟨false, 64113799045166346⟩), (false, ⟨false, 32⟩), (true, ⟨false, 64113798842678126⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64113798842678079⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 77496474664503863⟩), (true, ⟨false, 28449401070485914⟩)], [(false, ⟨false, 76940498516604135⟩), (false, ⟨false, 76830571850099443⟩), (false, ⟨false, 76808724397193196⟩)], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69715169224323829⟩), (true, ⟨false, 18752852402915748⟩)], [(false, ⟨false, 67925333963820207⟩), (false, ⟨false, 67450738259697171⟩), (false, ⟨false, 67322013913158932⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 56815160648469246⟩), (true, ⟨false, 105782773562498068⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 39822603942869335⟩), (true, ⟨false, 89773769509400498⟩)], [(true, ⟨false, 89597057535332057⟩), (true, ⟨false, 89574258814239212⟩), (true, ⟨false, 89571305258669708⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))))

private theorem ok_bn_p48_165 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_165 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_166 : SlimCountTree1011 := .split 3 t_bn_p48_164 t_bn_p48_165

private theorem ok_bn_p48_166 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_166 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_164 ok_bn_p48_165

private def t_bn_p48_167 : SlimCountTree1011 := .split 1 t_bn_p48_163 t_bn_p48_166

private theorem ok_bn_p48_167 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_167 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_163 ok_bn_p48_166

private def t_bn_p48_168 : SlimCountTree1011 := .split 3 t_bn_p48_162 t_bn_p48_167

private theorem ok_bn_p48_168 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_168 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_162 ok_bn_p48_167

private def t_bn_p48_169 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 2 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 71076399780309703⟩), (true, ⟨false, 17189305974429406⟩)], [(false, ⟨false, 68496998246428536⟩), (false, ⟨false, 67723030014838777⟩), (false, ⟨false, 67482869291338300⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 67854273513584214⟩), (true, ⟨false, 14353611601630152⟩)], [(false, ⟨false, 64851796296576304⟩), (false, ⟨false, 63883840809669186⟩), (false, ⟨false, 63557992072574718⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 72495669648152950⟩), (true, ⟨false, 18346742955677890⟩)], [(false, ⟨false, 69971095457241543⟩), (false, ⟨false, 69240225997177459⟩), (false, ⟨false, 69021861974031470⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p48_169 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_169 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_170 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 58941285835289087⟩), (true, ⟨false, 8609780253303967⟩)], [(false, ⟨false, 55343271961671023⟩), (false, ⟨false, 53937373863007652⟩), (true, ⟨false, 8609084377300255⟩), (false, ⟨false, 53349124094943240⟩), (true, ⟨false, 8366259701480915⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 26952653496972285⟩), (true, ⟨false, 79045156994051977⟩)], [(true, ⟨false, 77591589532463757⟩), (true, ⟨false, 77350398681384526⟩), (true, ⟨false, 77309890691051427⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 72495669648152950⟩), (true, ⟨false, 18346742955677890⟩)], [(false, ⟨false, 69971095457241543⟩), (false, ⟨false, 69240225997177459⟩), (false, ⟨false, 69021861974031470⟩)], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 41761981878611385⟩), (true, ⟨false, 96921937281631370⟩)], [(true, ⟨false, 96589842671271982⟩), (true, ⟨false, 96543595378466927⟩), (true, ⟨false, 96537141800782004⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 32722846324478320⟩), (true, ⟨false, 85744896773878308⟩)], [(true, ⟨false, 84754189180082862⟩), (true, ⟨false, 84602282365561086⟩), (true, ⟨false, 84578830036796808⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p48_170 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_170 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_171 : SlimCountTree1011 := .split 3 t_bn_p48_169 t_bn_p48_170

private theorem ok_bn_p48_171 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_171 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_169 ok_bn_p48_170

private def t_bn_p48_172 : SlimCountTree1011 := .split 1 t_bn_p48_168 t_bn_p48_171

private theorem ok_bn_p48_172 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_172 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_168 ok_bn_p48_171

private def t_bn_p48_173 : SlimCountTree1011 := .split 3 t_bn_p48_145 t_bn_p48_172

private theorem ok_bn_p48_173 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_173 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_145 ok_bn_p48_172

private def t_bn_p48_174 : SlimCountTree1011 := .split 1 t_bn_p48_42 t_bn_p48_173

private theorem ok_bn_p48_174 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨83631, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_174 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨83631, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_42 ok_bn_p48_173

private def t_bn_p48_175 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p48_175 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 250000⟩, lamU := ⟨167262, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_175 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_176 : SlimCountTree1011 := .split 1 t_bn_p48_174 t_bn_p48_175

private theorem ok_bn_p48_176 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 5
      specTight_bn_p48.rootBoxShift t_bn_p48_176 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨83631, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 250000⟩, lamU := ⟨167262, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_174 ok_bn_p48_175

private def t_bn_p48_177 : SlimCountTree1011 :=
  (.split 3 (.split 1 .leafRhoVariance (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 158986145699834370⟩), (true, ⟨false, 158986145699834370⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 163422375402017299⟩), (true, ⟨false, 163422375402017299⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 161048504963529535⟩), (true, ⟨false, 161048504963529535⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 106929866585283382⟩), (true, ⟨false, 65317427662095802⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 84678966353169965⟩), (true, ⟨false, 123927136287083867⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84678966353169965⟩), (true, ⟨false, 123927136287083867⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 158964739542147739⟩), (true, ⟨false, 158964739542147739⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 104283812667997471⟩), (true, ⟨false, 62745084428196254⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 83719304690642526⟩), (true, ⟨false, 122360554901204214⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83719304690642526⟩), (true, ⟨false, 122360554901204214⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 158986145699834370⟩), (true, ⟨false, 158986145699834370⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 163275231603768255⟩), (true, ⟨false, 163275231603768255⟩)], [], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 158964739542147739⟩), (true, ⟨false, 158964739542147739⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 161179264962386301⟩), (true, ⟨false, 161179264962386301⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 163422375402017299⟩), (true, ⟨false, 163422375402017299⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 1 .leafRhoVariance (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 163422375402017299⟩), (true, ⟨false, 163422375402017299⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_bn_p48_177 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨83631, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_177 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_178 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 100049287292320777⟩), (true, ⟨false, 54910871802684521⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92743661215480050⟩), (true, ⟨false, 44794591542218537⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 76696475236312327⟩), (true, ⟨false, 120043945924111417⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76696475236312327⟩), (true, ⟨false, 120043945924111417⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68942032570265772⟩), (true, ⟨false, 116022086455654993⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68942032570265772⟩), (true, ⟨false, 116022086455654993⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 97273932743525526⟩), (true, ⟨false, 52275778990369778⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89810173447397289⟩), (true, ⟨false, 42100091249749808⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 75855240746943833⟩), (true, ⟨false, 118542112727325441⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75855240746943833⟩), (true, ⟨false, 118542112727325441⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68212927094621878⟩), (true, ⟨false, 114585167913370008⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68212927094621878⟩), (true, ⟨false, 114585167913370008⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p48_178 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_178 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_179 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 100049287292320777⟩), (true, ⟨false, 54910871802684521⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 92743661215480050⟩), (true, ⟨false, 44794591542218537⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92743661215480050⟩), (true, ⟨false, 44794591542218537⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 76696475236312327⟩), (true, ⟨false, 120043945924111417⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76696475236312327⟩), (true, ⟨false, 120043945924111417⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68942032570265772⟩), (true, ⟨false, 116022086455654993⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30531500424642475⟩), (true, ⟨false, 48104538296518722⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23638157201048114⟩), (true, ⟨false, 84025066953339235⟩)], [], (.normalized 18 (.active ⟨[0, 0, 0, 4882367], [0, 0, 0, 4707816], [0, 0, 0, 4533264], [0, 0, 0, 4358713], [0, 0, 0, 4184161]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30014273041213904⟩), (true, ⟨false, 47148254664774994⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23592645275984406⟩), (true, ⟨false, 83509047840500536⟩)], [], (.normalized 18 (.active ⟨[0, 0, 0, 4900317], [0, 0, 0, 4725435], [0, 0, 0, 4550554], [0, 0, 0, 4375672], [0, 0, 0, 4200790]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p48_179 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 6
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_179 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_180 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 97273932743525526⟩), (true, ⟨false, 52275778990369778⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 89810173447397289⟩), (true, ⟨false, 42100091249749808⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89810173447397289⟩), (true, ⟨false, 42100091249749808⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 75855240746943833⟩), (true, ⟨false, 118542112727325441⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 75071064347624933⟩), (true, ⟨false, 117982348865974347⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74602862010586185⟩), (true, ⟨false, 117180948745184509⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 67354747473182495⟩), (true, ⟨false, 113953742459700358⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66942815863554352⟩), (true, ⟨false, 113184288121470503⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29439728620355715⟩), (true, ⟨false, 46138791805735921⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 22212909998505535⟩), (true, ⟨false, 81777059670184622⟩)], [], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 16457896736308129⟩), (true, ⟨false, 77077185785915218⟩)], [(true, ⟨false, 76965806968338283⟩), (true, ⟨false, 76940819235936619⟩), (true, ⟨false, 76935208912097898⟩)], (.normalized 18 (.active ⟨[0, 0, 0, 4931739], [0, 0, 0, 4756570], [0, 0, 0, 4581401], [0, 0, 0, 4406232], [0, 0, 0, 4231063]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28806546176724607⟩), (true, ⟨false, 45074955840687375⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 22079592500595734⟩), (true, ⟨false, 81157507738900612⟩)], [], (.normalized 18 (.active ⟨[0, 0, 0, 4930247], [0, 0, 0, 4754834], [0, 0, 0, 4579422], [0, 0, 0, 4404009], [0, 0, 0, 4228597]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 16360636172539777⟩), (true, ⟨false, 76461610425228593⟩)], [(true, ⟨false, 76362106848397473⟩), (true, ⟨false, 76339667681262881⟩), (true, ⟨false, 76334603482013231⟩)], (.normalized 18 (.active ⟨[0, 0, 0, 4947393], [0, 0, 0, 4771980], [0, 0, 0, 4596568], [0, 0, 0, 4421156], [0, 0, 0, 4245743]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))))

private theorem ok_bn_p48_180 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 6
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_180 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_181 : SlimCountTree1011 := .split 0 t_bn_p48_179 t_bn_p48_180

private theorem ok_bn_p48_181 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_181 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_179 ok_bn_p48_180

private def t_bn_p48_182 : SlimCountTree1011 := .split 3 t_bn_p48_178 t_bn_p48_181

private theorem ok_bn_p48_182 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_182 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_178 ok_bn_p48_181

private def t_bn_p48_183 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 84870443300574613⟩), (true, ⟨false, 34952219145824415⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84870443300574613⟩), (true, ⟨false, 34952219145824415⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 77540096424993675⟩), (true, ⟨false, 25368852897382879⟩)], [(false, ⟨false, 76488971585586215⟩), (false, ⟨false, 76246760542081367⟩), (false, ⟨false, 76190344507346828⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77540096424993675⟩), (true, ⟨false, 25368852897382879⟩)], [(false, ⟨false, 76488971585586215⟩), (false, ⟨false, 76246760542081367⟩), (false, ⟨false, 76190344507346828⟩)], (.ownSingle 11)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 61404672468025834⟩), (true, ⟨false, 111845283098144597⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12094465341866892⟩), (true, ⟨false, 75384069717239448⟩)], [(true, ⟨false, 74321084970801168⟩), (true, ⟨false, 74051693257404404⟩), (true, ⟨false, 73982647154209425⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12120101315166071⟩), (true, ⟨false, 74873666344202575⟩)], [(true, ⟨false, 73842528688742600⟩), (true, ⟨false, 73580169022974285⟩), (true, ⟨false, 73512669894986096⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 902892854459870⟩), (true, ⟨false, 66034691778128298⟩)], [(false, ⟨false, 215266430⟩), (true, ⟨false, 64742583301580689⟩), (false, ⟨false, 50⟩), (true, ⟨false, 64742582993518022⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64742582993517950⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 995349413869902⟩), (true, ⟨false, 65542633058611518⟩)], [(false, ⟨false, 237309791⟩), (true, ⟨false, 64113799183338701⟩), (false, ⟨false, 55⟩), (true, ⟨false, 64113798842678159⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64113798842678079⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 902892854459870⟩), (true, ⟨false, 66034691778128298⟩)], [(false, ⟨false, 215266430⟩), (true, ⟨false, 64742583301580689⟩), (false, ⟨false, 50⟩), (true, ⟨false, 64742582993518022⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64742582993517950⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 995349413869902⟩), (true, ⟨false, 65542633058611518⟩)], [(false, ⟨false, 237309791⟩), (true, ⟨false, 64113799183338701⟩), (false, ⟨false, 55⟩), (true, ⟨false, 64113798842678159⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64113798842678079⟩)], .emptySharpBox⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p48_183 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 6
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_183 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_184 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 82005176961250083⟩), (true, ⟨false, 32201437302890963⟩)], [(false, ⟨false, 81779321294981902⟩), (false, ⟨false, 81737370351606749⟩), (false, ⟨false, 81729558112729654⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82005176961250083⟩), (true, ⟨false, 32201437302890963⟩)], [(false, ⟨false, 81779321294981902⟩), (false, ⟨false, 81737370351606749⟩), (false, ⟨false, 81729558112729654⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 74589369486911234⟩), (true, ⟨false, 22564718273053528⟩)], [(false, ⟨false, 73173971515052836⟩), (false, ⟨false, 72829849020617828⟩), (false, ⟨false, 72744870180925681⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74589369486911234⟩), (true, ⟨false, 22564718273053528⟩)], [(false, ⟨false, 73173971515052836⟩), (false, ⟨false, 72829849020617828⟩), (false, ⟨false, 72744870180925681⟩)], (.ownSingle 11)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 60781838838402187⟩), (true, ⟨false, 110473446391205087⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12098496920287261⟩), (true, ⟨false, 74314390369220257⟩)], [(true, ⟨false, 73309301896905956⟩), (true, ⟨false, 73052307075172445⟩), (true, ⟨false, 72985873853022877⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12029963349005152⟩), (true, ⟨false, 73706155889572935⟩)], [(true, ⟨false, 72721371139224799⟩), (true, ⟨false, 72468079231884276⟩), (true, ⟨false, 72402224596007934⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1040423318479441⟩), (true, ⟨false, 64995559384543982⟩)], [(false, ⟨false, 248056248⟩), (true, ⟨false, 63496876633581562⟩), (false, ⟨false, 58⟩), (true, ⟨false, 63496876276267750⟩), (false, ⟨false, 0⟩), (true, ⟨false, 63496876276267666⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1038420001615233⟩), (true, ⟨false, 64393034206432693⟩)], [(false, ⟨false, 247578620⟩), (true, ⟨false, 62891523544383835⟩), (false, ⟨false, 58⟩), (true, ⟨false, 62891523186395797⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62891523186395713⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1040423318479441⟩), (true, ⟨false, 64995559384543982⟩)], [(false, ⟨false, 248056248⟩), (true, ⟨false, 63496876633581562⟩), (false, ⟨false, 58⟩), (true, ⟨false, 63496876276267750⟩), (false, ⟨false, 0⟩), (true, ⟨false, 63496876276267666⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1038420001615233⟩), (true, ⟨false, 64393034206432693⟩)], [(false, ⟨false, 247578620⟩), (true, ⟨false, 62891523544383835⟩), (false, ⟨false, 58⟩), (true, ⟨false, 62891523186395797⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62891523186395713⟩)], .emptySharpBox⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p48_184 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 6
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_184 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_185 : SlimCountTree1011 := .split 0 t_bn_p48_183 t_bn_p48_184

private theorem ok_bn_p48_185 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_185 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_183 ok_bn_p48_184

private def t_bn_p48_186 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 84870443300574613⟩), (true, ⟨false, 34952219145824415⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84870443300574613⟩), (true, ⟨false, 34952219145824415⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 77540096424993675⟩), (true, ⟨false, 25368852897382879⟩)], [(false, ⟨false, 76488971585586215⟩), (false, ⟨false, 76246760542081367⟩), (false, ⟨false, 76190344507346828⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 10774919754832654⟩), (true, ⟨false, 73876602743141247⟩)], [(true, ⟨false, 73010018424709545⟩), (true, ⟨false, 72785448050772185⟩), (true, ⟨false, 72726694131492104⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 5126712910041143⟩), (true, ⟨false, 69307072204988306⟩)], [(false, ⟨false, 5120889855655137⟩), (true, ⟨false, 67645276823583839⟩), (false, ⟨false, 4641885720797745⟩), (true, ⟨false, 67136723861748260⟩), (false, ⟨false, 4492069038003623⟩), (true, ⟨false, 66977676673800753⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 10806903206377549⟩), (true, ⟨false, 73369662418409133⟩)], [(true, ⟨false, 72531805125898616⟩), (true, ⟨false, 72313769665340450⟩), (true, ⟨false, 72256496706093073⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 5192741256612870⟩), (true, ⟨false, 68810863199754195⟩)], [(true, ⟨false, 67184066259018651⟩), (false, ⟨false, 4789166738264438⟩), (true, ⟨false, 66683747920512490⟩), (false, ⟨false, 4640987368268479⟩), (true, ⟨false, 66526533966111484⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12094465341866892⟩), (true, ⟨false, 75384069717239448⟩)], [(true, ⟨false, 74321084970801168⟩), (true, ⟨false, 74051693257404404⟩), (true, ⟨false, 73982647154209425⟩)], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12120101315166071⟩), (true, ⟨false, 74873666344202575⟩)], [(true, ⟨false, 73842528688742600⟩), (true, ⟨false, 73580169022974285⟩), (true, ⟨false, 73512669894986096⟩)], (.normalized 18 (.active ⟨[0, 0, 0, 4935331], [0, 0, 0, 4760449], [0, 0, 0, 4585567], [0, 0, 0, 4410685], [0, 0, 0, 4235803]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 902892854459870⟩), (true, ⟨false, 66034691778128298⟩)], [(false, ⟨false, 215266430⟩), (true, ⟨false, 64742583301580689⟩), (false, ⟨false, 50⟩), (true, ⟨false, 64742582993518022⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64742582993517950⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 995349413869902⟩), (true, ⟨false, 65542633058611518⟩)], [(false, ⟨false, 237309791⟩), (true, ⟨false, 64113799183338701⟩), (false, ⟨false, 55⟩), (true, ⟨false, 64113798842678159⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64113798842678079⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 902892854459870⟩), (true, ⟨false, 66034691778128298⟩)], [(false, ⟨false, 215266430⟩), (true, ⟨false, 64742583301580689⟩), (false, ⟨false, 50⟩), (true, ⟨false, 64742582993518022⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64742582993517950⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 995349413869902⟩), (true, ⟨false, 65542633058611518⟩)], [(false, ⟨false, 237309791⟩), (true, ⟨false, 64113799183338701⟩), (false, ⟨false, 55⟩), (true, ⟨false, 64113798842678159⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64113798842678079⟩)], .emptySharpBox⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p48_186 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 6
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_186 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_187 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 81475606107383300⟩), (true, ⟨false, 31706943049642425⟩)], [(false, ⟨false, 81239097194097857⟩), (false, ⟨false, 81194643242171028⟩), (false, ⟨false, 81186275193902421⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80033877218428457⟩), (true, ⟨false, 30279516685799377⟩)], [(false, ⟨false, 79632635108374224⟩), (false, ⟨false, 79555514064445015⟩), (false, ⟨false, 79540637835083521⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 82005176961250083⟩), (true, ⟨false, 32201437302890963⟩)], [(false, ⟨false, 81779321294981902⟩), (false, ⟨false, 81737370351606749⟩), (false, ⟨false, 81729558112729654⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 74589369486911234⟩), (true, ⟨false, 22564718273053528⟩)], [(false, ⟨false, 73173971515052836⟩), (false, ⟨false, 72829849020617828⟩), (false, ⟨false, 72744870180925681⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))

private theorem ok_bn_p48_187 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 6
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_187 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_188 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 10791582190516094⟩), (true, ⟨false, 72813427562249658⟩)], [(true, ⟨false, 71998533741490703⟩), (true, ⟨false, 71785377537180616⟩), (true, ⟨false, 71729104695854622⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10791582190516094⟩), (true, ⟨false, 72813427562249658⟩)], [(true, ⟨false, 71998533741490703⟩), (true, ⟨false, 71785377537180616⟩), (true, ⟨false, 71729104695854622⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 5211383458698173⟩), (true, ⟨false, 68262713834402201⟩)], [(true, ⟨false, 66664661161706397⟩), (false, ⟨false, 4868569108878522⟩), (true, ⟨false, 66170150401529289⟩), (false, ⟨false, 4721134355953289⟩), (true, ⟨false, 66013820826600582⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 10729267416320069⟩), (true, ⟨false, 72207802131750538⟩)], [(true, ⟨false, 71410153771384519⟩), (true, ⟨false, 71200214723136940⟩), (true, ⟨false, 71144454667874740⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10729267416320069⟩), (true, ⟨false, 72207802131750538⟩)], [(true, ⟨false, 71410153771384519⟩), (true, ⟨false, 71200214723136940⟩), (true, ⟨false, 71144454667874740⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 5182950540044907⟩), (true, ⟨false, 67662380648023311⟩)], [(true, ⟨false, 66086854017280104⟩), (false, ⟨false, 4880017051689872⟩), (true, ⟨false, 65595702026839070⟩), (false, ⟨false, 4732408980530331⟩), (true, ⟨false, 65439284024697058⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12098496920287261⟩), (true, ⟨false, 74314390369220257⟩)], [(true, ⟨false, 73309301896905956⟩), (true, ⟨false, 73052307075172445⟩), (true, ⟨false, 72985873853022877⟩)], (.ownSingle 10)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12029963349005152⟩), (true, ⟨false, 73706155889572935⟩)], [(true, ⟨false, 72721371139224799⟩), (true, ⟨false, 72468079231884276⟩), (true, ⟨false, 72402224596007934⟩)], (.ownSingle 10)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1040423318479441⟩), (true, ⟨false, 64995559384543982⟩)], [(false, ⟨false, 248056248⟩), (true, ⟨false, 63496876633581562⟩), (false, ⟨false, 58⟩), (true, ⟨false, 63496876276267750⟩), (false, ⟨false, 0⟩), (true, ⟨false, 63496876276267666⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1038420001615233⟩), (true, ⟨false, 64393034206432693⟩)], [(false, ⟨false, 247578620⟩), (true, ⟨false, 62891523544383835⟩), (false, ⟨false, 58⟩), (true, ⟨false, 62891523186395797⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62891523186395713⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1040423318479441⟩), (true, ⟨false, 64995559384543982⟩)], [(false, ⟨false, 248056248⟩), (true, ⟨false, 63496876633581562⟩), (false, ⟨false, 58⟩), (true, ⟨false, 63496876276267750⟩), (false, ⟨false, 0⟩), (true, ⟨false, 63496876276267666⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1038420001615233⟩), (true, ⟨false, 64393034206432693⟩)], [(false, ⟨false, 247578620⟩), (true, ⟨false, 62891523544383835⟩), (false, ⟨false, 58⟩), (true, ⟨false, 62891523186395797⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62891523186395713⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p48_188 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 6
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_188 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_189 : SlimCountTree1011 := .split 2 t_bn_p48_187 t_bn_p48_188

private theorem ok_bn_p48_189 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 6
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_189 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_187 ok_bn_p48_188

private def t_bn_p48_190 : SlimCountTree1011 := .split 0 t_bn_p48_186 t_bn_p48_189

private theorem ok_bn_p48_190 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_190 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_186 ok_bn_p48_189

private def t_bn_p48_191 : SlimCountTree1011 := .split 3 t_bn_p48_185 t_bn_p48_190

private theorem ok_bn_p48_191 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_191 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_185 ok_bn_p48_190

private def t_bn_p48_192 : SlimCountTree1011 := .split 1 t_bn_p48_182 t_bn_p48_191

private theorem ok_bn_p48_192 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_192 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_182 ok_bn_p48_191

private def t_bn_p48_193 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 102246164437403740⟩), (true, ⟨false, 57273927839860352⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76696475236312327⟩), (true, ⟨false, 120043945924111417⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68942032570265772⟩), (true, ⟨false, 116022086455654993⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 99463194039116310⟩), (true, ⟨false, 54640122632309279⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75855240746943833⟩), (true, ⟨false, 118542112727325441⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68212927094621878⟩), (true, ⟨false, 114585167913370008⟩)], [], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 167939216727437575⟩), (true, ⟨false, 167939216727437575⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))

private theorem ok_bn_p48_193 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_193 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_194 : SlimCountTree1011 :=
  (.split 2 (.leaf ⟨⟨[(false, ⟨false, 87462822433007683⟩), (true, ⟨false, 37361654807770006⟩)], [(false, ⟨false, 87233983744262700⟩), (false, ⟨false, 87194305381302270⟩), (false, ⟨false, 87187412351794401⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 60431580478630071⟩), (true, ⟨false, 111100612944043522⟩)], [], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12120101315166071⟩), (true, ⟨false, 74873666344202575⟩)], [(true, ⟨false, 73842528688742600⟩), (true, ⟨false, 73580169022974285⟩), (true, ⟨false, 73512669894986096⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 61404672468025834⟩), (true, ⟨false, 111845283098144597⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 902892854459870⟩), (true, ⟨false, 66034691778128298⟩)], [(false, ⟨false, 215266430⟩), (true, ⟨false, 64742583301580689⟩), (false, ⟨false, 50⟩), (true, ⟨false, 64742582993518022⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64742582993517950⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 995349413869902⟩), (true, ⟨false, 65542633058611518⟩)], [(false, ⟨false, 237309791⟩), (true, ⟨false, 64113799183338701⟩), (false, ⟨false, 55⟩), (true, ⟨false, 64113798842678159⟩), (false, ⟨false, 0⟩), (true, ⟨false, 64113798842678079⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 54074254249048918⟩), (true, ⟨false, 107493001447767438⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p48_194 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_20 specTight_bn_p48 6
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_194 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_195 : SlimCountTree1011 :=
  (.split 2 (.leaf ⟨⟨[(false, ⟨false, 84727259427109353⟩), (true, ⟨false, 34614223360212793⟩)], [(false, ⟨false, 84170924069473411⟩), (false, ⟨false, 84070784274087931⟩), (false, ⟨false, 84052683413294721⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12098496920287261⟩), (true, ⟨false, 74314390369220257⟩)], [(true, ⟨false, 73309301896905956⟩), (true, ⟨false, 73052307075172445⟩), (true, ⟨false, 72985873853022877⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12029963349005152⟩), (true, ⟨false, 73706155889572935⟩)], [(true, ⟨false, 72721371139224799⟩), (true, ⟨false, 72468079231884276⟩), (true, ⟨false, 72402224596007934⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 60781838838402187⟩), (true, ⟨false, 110473446391205087⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1040423318479441⟩), (true, ⟨false, 64995559384543982⟩)], [(false, ⟨false, 248056248⟩), (true, ⟨false, 63496876633581562⟩), (false, ⟨false, 58⟩), (true, ⟨false, 63496876276267750⟩), (false, ⟨false, 0⟩), (true, ⟨false, 63496876276267666⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1038420001615233⟩), (true, ⟨false, 64393034206432693⟩)], [(false, ⟨false, 247578620⟩), (true, ⟨false, 62891523544383835⟩), (false, ⟨false, 58⟩), (true, ⟨false, 62891523186395797⟩), (false, ⟨false, 0⟩), (true, ⟨false, 62891523186395713⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 53552233443185527⟩), (true, ⟨false, 106186392763347125⟩)], [], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p48_195 :
    checkSlimSubtree1011Fast sqN_bn_p48 pc_bn_p48_21 specTight_bn_p48 6
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_195 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_196 : SlimCountTree1011 := .split 0 t_bn_p48_194 t_bn_p48_195

private theorem ok_bn_p48_196 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_196 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p48_20_eq pc_bn_p48_21_eq ok_bn_p48_194 ok_bn_p48_195

private def t_bn_p48_197 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 87462822433007683⟩), (true, ⟨false, 37361654807770006⟩)], [(false, ⟨false, 87233983744262700⟩), (false, ⟨false, 87194305381302270⟩), (false, ⟨false, 87187412351794401⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63926750309315579⟩), (true, ⟨false, 114084028753609410⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 84727259427109353⟩), (true, ⟨false, 34614223360212793⟩)], [(false, ⟨false, 84170924069473411⟩), (false, ⟨false, 84070784274087931⟩), (false, ⟨false, 84052683413294721⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63282826981018468⟩), (true, ⟨false, 112704874682816789⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_bn_p48_197 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_197 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_198 : SlimCountTree1011 := .split 3 t_bn_p48_196 t_bn_p48_197

private theorem ok_bn_p48_198 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_198 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_196 ok_bn_p48_197

private def t_bn_p48_199 : SlimCountTree1011 := .split 1 t_bn_p48_193 t_bn_p48_198

private theorem ok_bn_p48_199 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_199 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨334524, 2000000⟩, lamU := ⟨418155, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨418155, 2000000⟩, lamU := ⟨501786, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_193 ok_bn_p48_198

private def t_bn_p48_200 : SlimCountTree1011 := .split 3 t_bn_p48_192 t_bn_p48_199

private theorem ok_bn_p48_200 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_200 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_192 ok_bn_p48_199

private def t_bn_p48_201 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 2 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 69603598688622050⟩), (true, ⟨false, 16030869080041317⟩)], [(false, ⟨false, 67184949990732348⟩), (false, ⟨false, 66439935131115304⟩), (false, ⟨false, 66202819302182655⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58315800770604451⟩), (true, ⟨false, 5625826912777407⟩)], [(false, ⟨false, 54419222807537389⟩), (true, ⟨false, 4315797702136974⟩), (false, ⟨false, 52608978022515738⟩), (true, ⟨false, 3444197344899405⟩), (false, ⟨false, 51697105081823309⟩), (true, ⟨false, 2986771454315049⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 67854273513584214⟩), (true, ⟨false, 14353611601630152⟩)], [(false, ⟨false, 64851796296576304⟩), (false, ⟨false, 63883840809669186⟩), (false, ⟨false, 63557992072574718⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 72495669648152950⟩), (true, ⟨false, 18346742955677890⟩)], [(false, ⟨false, 69971095457241543⟩), (false, ⟨false, 69240225997177459⟩), (false, ⟨false, 69021861974031470⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p48_201 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_201 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_202 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 72495669648152950⟩), (true, ⟨false, 18346742955677890⟩)], [(false, ⟨false, 69971095457241543⟩), (false, ⟨false, 69240225997177459⟩), (false, ⟨false, 69021861974031470⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 72495669648152950⟩), (true, ⟨false, 18346742955677890⟩)], [(false, ⟨false, 69971095457241543⟩), (false, ⟨false, 69240225997177459⟩), (false, ⟨false, 69021861974031470⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 46941397661261036⟩), (true, ⟨false, 102938679414755624⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 46515083679518069⟩), (true, ⟨false, 101697412721031539⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p48_202 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_202 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_203 : SlimCountTree1011 := .split 3 t_bn_p48_201 t_bn_p48_202

private theorem ok_bn_p48_203 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_203 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_201 ok_bn_p48_202

private def t_bn_p48_204 : SlimCountTree1011 := .split 1 t_bn_p48_200 t_bn_p48_203

private theorem ok_bn_p48_204 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_204 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨167262, 1000000⟩, lamU := ⟨250893, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨250893, 1000000⟩, lamU := ⟨334524, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_200 ok_bn_p48_203

private def t_bn_p48_205 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 167939216727437575⟩), (true, ⟨false, 167939216727437575⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 172386539926369044⟩), (true, ⟨false, 172386539926369044⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 84727259427109353⟩), (true, ⟨false, 34614223360212793⟩)], [(false, ⟨false, 84170924069473411⟩), (false, ⟨false, 84070784274087931⟩), (false, ⟨false, 84052683413294721⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63282826981018468⟩), (true, ⟨false, 112704874682816789⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 165758554537688492⟩), (true, ⟨false, 165758554537688492⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 72495669648152950⟩), (true, ⟨false, 18346742955677890⟩)], [(false, ⟨false, 69971095457241543⟩), (false, ⟨false, 69240225997177459⟩), (false, ⟨false, 69021861974031470⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 50323743771509333⟩), (true, ⟨false, 105794185147557823⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50323743771509333⟩), (true, ⟨false, 105794185147557823⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 169675186852267592⟩), (true, ⟨false, 169675186852267592⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p48_205 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_205 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_206 : SlimCountTree1011 := .split 3 t_bn_p48_204 t_bn_p48_205

private theorem ok_bn_p48_206 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_206 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_204 ok_bn_p48_205

private def t_bn_p48_207 : SlimCountTree1011 := .split 1 t_bn_p48_177 t_bn_p48_206

private theorem ok_bn_p48_207 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨83631, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_207 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨83631, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 500000⟩, lamU := ⟨167262, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_177 ok_bn_p48_206

private def t_bn_p48_208 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p48_208 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 250000⟩, lamU := ⟨167262, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ } t_bn_p48_208 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_209 : SlimCountTree1011 := .split 1 t_bn_p48_207 t_bn_p48_208

private theorem ok_bn_p48_209 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 6
      specTight_bn_p48.rootBoxShift t_bn_p48_209 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨83631, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨83631, 250000⟩, lamU := ⟨167262, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 62500⟩, a0U := ⟨16299, 62500⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p48_207 ok_bn_p48_208

private def t_bn_p48_210 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p48_210 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 7
      specTight_bn_p48.rootBoxShift t_bn_p48_210 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_211 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p48_211 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 8
      specTight_bn_p48.rootBoxShift t_bn_p48_211 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_212 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p48_212 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 9
      specTight_bn_p48.rootBoxShift t_bn_p48_212 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_213 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p48_213 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 10
      specTight_bn_p48.rootBoxShift t_bn_p48_213 = true := by
  prawitz_kernel_rfl

private def t_bn_p48_214 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p48_214 :
    checkSlimSubtree1011Fast sqN_bn_p48 rc0_bn_p48 specTight_bn_p48 11
      specTight_bn_p48.rootBoxShift t_bn_p48_214 = true := by
  prawitz_kernel_rfl

private def roots_bn_p48 : List SlimCountTree1011 :=
  [t_bn_p48_1, t_bn_p48_2, t_bn_p48_3, t_bn_p48_4, t_bn_p48_13, t_bn_p48_176, t_bn_p48_209, t_bn_p48_210, t_bn_p48_211, t_bn_p48_212, t_bn_p48_213, t_bn_p48_214]

private theorem roots_bn_p48_ok :
    checkSlimCountForest1011Fast specTight_bn_p48 roots_bn_p48 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p48_eq rc0_bn_p48_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p48_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p48_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p48_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p48_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p48_13
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p48_176
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p48_209
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p48_210
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p48_211
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p48_212
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p48_213
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p48_214
    (by decide)))))))))))))

theorem bn_p48_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p48 P H) :
    Real.sqrt (spec_bn_p48.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p48.n H - gaussianCDF (H / Real.sqrt (spec_bn_p48.n : ℝ))) ≤
      spec_bn_p48.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_bn_p48) (checkScalarTightSpec_sound tight_bn_p48_ok hyp) roots_bn_p48_ok

theorem bn_p48_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p48 P H) :
    Real.sqrt (spec_bn_p48.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p48.n H - gaussianCDF (H / Real.sqrt (spec_bn_p48.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_bn_p48) (checkScalarTightSpec_sound tight_bn_p48_ok hyp) (by prawitz_kernel_rfl) roots_bn_p48_ok

end BerryEsseen.Data.Compact10To11.N11

end
