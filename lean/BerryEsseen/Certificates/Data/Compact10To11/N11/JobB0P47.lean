module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_b0_p47 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨47, 100⟩, pU := ⟨48, 100⟩,
    lamMax := ⟨219781, 1000000⟩, d0 := ⟨92189, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨72, 40⟩, rPos := ⟨80, 40⟩,
    outer0 := ⟨89787, 200000⟩, outer1 := ⟨501039, 1000000⟩,
    hMinus := ⟨12506329, 10000000⟩, hPlus := ⟨1979227, 2000000⟩,
    dCap := ⟨4695053, 5000000⟩,
    bCharge := ⟨60461, 1000000⟩, gCharge := ⟨4764957, 500000⟩, hCharge := ⟨3997387, 1000000⟩,
    gapA := ⟨370361, 500000⟩, gapB := ⟨114723, 125000⟩,
    quads := [
    { a := ⟨false, 613913, 1000000⟩, fPlus := ⟨false, 1554571, 5000000⟩, fMinus := ⟨false, 4503377, 10000000⟩, qBudget := ⟨5826721, 10000000⟩ },
    { a := ⟨false, 3069733, 5000000⟩, fPlus := ⟨false, 1554613, 5000000⟩, fMinus := ⟨false, 4503677, 10000000⟩, qBudget := ⟨2913563, 5000000⟩ },
    { a := ⟨false, 641447, 1250000⟩, fPlus := ⟨false, 625619, 2000000⟩, fMinus := ⟨false, 4571673, 10000000⟩, qBudget := ⟨5909159, 10000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 4013, 1000000⟩, ⟨false, 99781, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p47 : FiniteCountSpec :=
  { spec_b0_p47 with rhoLo := ⟨1002402242, 1000000000⟩, thetaHiOpt := (some ⟨43570375, 1000000000⟩) }

private theorem tight_b0_p47_ok :
    checkScalarTightSpec spec_b0_p47 ⟨1002402242, 1000000000⟩ ⟨1002402242, 1000000000⟩
      (some ⟨43570375, 1000000000⟩) [⟨11607782, 1000000000⟩, ⟨11355782, 1000000000⟩, ⟨11348045, 1000000000⟩, ⟨11347808, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p47 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_b0_p47_eq :
    sqN_b0_p47 = sqrtCheckedF (DInterval.ofNat specTight_b0_p47.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p47 : ProbSlabCache :=
  { n := 11, pL := ⟨47, 100⟩, pU := ⟨48, 100⟩,
    massTbl := [(⟨false, 866635589296822⟩, ⟨false, 1068647084994672⟩), (⟨false, 8799684445167726⟩, ⟨false, 10424349866834827⟩), (⟨false, 40613928208466470⟩, ⟨false, 46221173937852485⟩), (⟨false, 112469339654214840⟩, ⟨false, 122965764627117060⟩), (⟨false, 207635703977011860⟩, ⟨false, 218090224055641410⟩), (⟨false, 268329217447215540⟩, ⟨false, 270761070620022906⟩), (⟨false, 240108873946057578⟩, ⟨false, 247688508412814700⟩), (⟨false, 152090526623513610⟩, ⟨false, 163311104448009540⟩), (⟨false, 67436365578350340⟩, ⟨false, 75374355899081415⟩), (⟨false, 19934020013726170⟩, ⟨false, 23192109507409700⟩), (⟨false, 3535467700547662⟩, ⟨false, 4281620216752560⟩), (⟨false, 285020552188233⟩, ⟨false, 359296801405809⟩)],
    cumHiTbl := [⟨false, 1068647084994672⟩, ⟨false, 11492996951829499⟩, ⟨false, 57714170889681984⟩, ⟨false, 180679935516799044⟩, ⟨false, 398770159572440454⟩, ⟨false, 669531230192463360⟩, ⟨false, 909640104138521400⟩, ⟨false, 1061730630762035340⟩, ⟨false, 1129166996340385845⟩, ⟨false, 1149101016354112125⟩, ⟨false, 1152636484054659809⟩, ⟨false, 1152921504606848044⟩],
    cdfMidTbl := [⟨⟨false, 962835461986214⟩, ⟨false, 962835461986216⟩⟩, ⟨⟨false, 10545340774134730⟩, ⟨false, 10545340774134754⟩⟩, ⟨⟨false, 53894769567187530⟩, ⟨false, 53894769567187609⟩⟩, ⟨⟨false, 171557504862616590⟩, ⟨false, 171557504862616834⟩⟩, ⟨⟨false, 384471025873393110⟩, ⟨false, 384471025873393684⟩⟩, ⟨⟨false, 654161485820376570⟩, ⟨false, 654161485820377606⟩⟩, ⟨⟨false, 898167140058123510⟩, ⟨false, 898167140058125008⟩⟩, ⟨⟨false, 1055857868987279790⟩, ⟨false, 1055857868987281618⟩⟩, ⟨⟨false, 1127194151121898005⟩, ⟨false, 1127194151121899998⟩⟩, ⟨⟨false, 1148708267956147935⟩, ⟨false, 1148708267956150038⟩⟩, ⟨⟨false, 1152601298621393162⟩, ⟨false, 1152601298621395276⟩⟩, ⟨⟨false, 1152921504606846232⟩, ⟨false, 1152921504606848348⟩⟩] }

private theorem rc0_b0_p47_eq :
    rc0_b0_p47 = buildProbSlabCache specTight_b0_p47.n
      specTight_b0_p47.rootBoxShift.pL specTight_b0_p47.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p47_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p47_1 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 0
      specTight_b0_p47.rootBoxShift t_b0_p47_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p47_2 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 1
      specTight_b0_p47.rootBoxShift t_b0_p47_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p47_3 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 2
      specTight_b0_p47.rootBoxShift t_b0_p47_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p47_4 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 3
      specTight_b0_p47.rootBoxShift t_b0_p47_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p47_5 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 4
      specTight_b0_p47.rootBoxShift t_b0_p47_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_6 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[(false, ⟨false, 78443703313993669⟩), (true, ⟨false, 78443703066500541⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(true, ⟨false, 30260464120410114⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(true, ⟨false, 18996656401125471⟩)], [], (.ownSingle 10)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_b0_p47_6 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨219781, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_7 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83984849496511091⟩), (true, ⟨false, 74852485485865631⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77970094806393373⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77316548325882131⟩), (true, ⟨false, 68237164448344313⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71711577203230882⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p47_7 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨219781, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_7 = true := by
  prawitz_kernel_rfl

private def pc_b0_p47_8 : ProbSlabCache :=
  { n := 11, pL := ⟨94, 200⟩, pU := ⟨95, 200⟩,
    massTbl := [(⟨false, 962835461986214⟩, ⟨false, 1068647084994672⟩), (⟨false, 9582505312148516⟩, ⟨false, 10424349866834827⟩), (⟨false, 43349428793052800⟩, ⟨false, 46221173937852485⟩), (⟨false, 117662735295429060⟩, ⟨false, 122965764627117060⟩), (⟨false, 212913521010776520⟩, ⟨false, 218090224055641410⟩), (⟨false, 269690459946983460⟩, ⟨false, 270761070620022906⟩), (⟨false, 240108873946057578⟩, ⟨false, 244005654237747402⟩), (⟨false, 152090526623513610⟩, ⟨false, 157690728929156610⟩), (⟨false, 67436365578350340⟩, ⟨false, 71336282134618380⟩), (⟨false, 19934020013726170⟩, ⟨false, 21514116834250040⟩), (⟨false, 3535467700547662⟩, ⟨false, 3893030665245238⟩), (⟨false, 285020552188233⟩, ⟨false, 320205985453072⟩)],
    cumHiTbl := [⟨false, 1068647084994672⟩, ⟨false, 11492996951829499⟩, ⟨false, 57714170889681984⟩, ⟨false, 180679935516799044⟩, ⟨false, 398770159572440454⟩, ⟨false, 669531230192463360⟩, ⟨false, 909640104138521400⟩, ⟨false, 1061730630762035340⟩, ⟨false, 1129166996340385845⟩, ⟨false, 1149101016354112125⟩, ⟨false, 1152636484054659809⟩, ⟨false, 1152921504606848044⟩],
    cdfMidTbl := [⟨⟨false, 1014487834646714⟩, ⟨false, 1014487834646715⟩⟩, ⟨⟨false, 11010318205407454⟩, ⟨false, 11010318205407477⟩⟩, ⟨⟨false, 55778373657392759⟩, ⟨false, 55778373657392892⟩⟩, ⟨⟨false, 176079262004670914⟩, ⟨false, 176079262004671212⟩⟩, ⟨⟨false, 391594597527282764⟩, ⟨false, 391594597527283392⟩⟩, ⟨⟨false, 661856956670804432⟩, ⟨false, 661856956670805984⟩⟩, ⟨⟨false, 903940302064764656⟩, ⟨false, 903940302064766670⟩⟩, ⟨⟨false, 1058827750539573266⟩, ⟨false, 1058827750539575610⟩⟩, ⟨⟨false, 1128196773671655896⟩, ⟨false, 1128196773671658405⟩⟩, ⟨⟨false, 1148908851668438816⟩, ⟨false, 1148908851668441435⟩⟩, ⟨⟨false, 1152619356636582867⟩, ⟨false, 1152619356636585497⟩⟩, ⟨⟨false, 1152921504606845351⟩, ⟨false, 1152921504606847983⟩⟩] }

private theorem pc_b0_p47_8_eq :
    pc_b0_p47_8 = buildProbSlabCache specTight_b0_p47.n ⟨94, 200⟩ ⟨95, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p47_9 : ProbSlabCache :=
  { n := 11, pL := ⟨95, 200⟩, pU := ⟨96, 200⟩,
    massTbl := [(⟨false, 866635589296822⟩, ⟨false, 962835461986216⟩), (⟨false, 8799684445167726⟩, ⟨false, 9582505312148538⟩), (⟨false, 40613928208466470⟩, ⟨false, 43349428793052855⟩), (⟨false, 112469339654214840⟩, ⟨false, 117662735295429225⟩), (⟨false, 207635703977011860⟩, ⟨false, 212913521010776850⟩), (⟨false, 268329217447215540⟩, ⟨false, 269690459946983922⟩), (⟨false, 244005654237746940⟩, ⟨false, 247688508412814700⟩), (⟨false, 157690728929156280⟩, ⟨false, 163311104448009540⟩), (⟨false, 71336282134618215⟩, ⟨false, 75374355899081415⟩), (⟨false, 21514116834249930⟩, ⟨false, 23192109507409700⟩), (⟨false, 3893030665245227⟩, ⟨false, 4281620216752560⟩), (⟨false, 320205985453070⟩, ⟨false, 359296801405809⟩)],
    cumHiTbl := [⟨false, 962835461986216⟩, ⟨false, 10545340774134754⟩, ⟨false, 53894769567187609⟩, ⟨false, 171557504862616834⟩, ⟨false, 384471025873393684⟩, ⟨false, 654161485820377606⟩, ⟨false, 898167140058125008⟩, ⟨false, 1055857868987281618⟩, ⟨false, 1127194151121899998⟩, ⟨false, 1148708267956150038⟩, ⟨false, 1152601298621395276⟩, ⟨false, 1152921504606848348⟩],
    cdfMidTbl := [⟨⟨false, 913585046492572⟩, ⟨false, 913585046492574⟩⟩, ⟨⟨false, 10097518934917901⟩, ⟨false, 10097518934917914⟩⟩, ⟨⟨false, 52062384310258501⟩, ⟨false, 52062384310258624⟩⟩, ⟨⟨false, 167114383640737756⟩, ⟨false, 167114383640738209⟩⟩, ⟨⟨false, 377400813039029926⟩, ⟨false, 377400813039031039⟩⟩, ⟨⟨false, 646446704049093940⟩, ⟨false, 646446704049095515⟩⟩, ⟨⟨false, 892321178608530124⟩, ⟨false, 892321178608532623⟩⟩, ⟨⟨false, 1052820237531470554⟩, ⟨false, 1052820237531473383⟩⟩, ⟨⟨false, 1126158324264201649⟩, ⟨false, 1126158324264204643⟩⟩, ⟨⟨false, 1148498953555990534⟩, ⟨false, 1148498953555993638⟩⟩, ⟨⟨false, 1152582264747121321⟩, ⟨false, 1152582264747124447⟩⟩, ⟨⟨false, 1152921504606845541⟩, ⟨false, 1152921504606848668⟩⟩] }

private theorem pc_b0_p47_9_eq :
    pc_b0_p47_9 = buildProbSlabCache specTight_b0_p47.n ⟨95, 200⟩ ⟨96, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p47_10 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[(false, ⟨false, 92845929777341666⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 91951018063623226⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 91502075821355189⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1921103], [0, 0, 0, 1856048], [0, 0, 0, 1790993], [0, 0, 0, 1725937], [0, 0, 0, 1660882]⟩) (.active ⟨[0, 0, 0, 1360735], [0, 0, 0, 1425790], [0, 0, 0, 1490845], [0, 0, 0, 1555901], [0, 0, 0, 1620956]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 91905530242773159⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 91151604038765108⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1925418], [0, 0, 0, 1860597], [0, 0, 0, 1795776], [0, 0, 0, 1730955], [0, 0, 0, 1666134]⟩) (.active ⟨[0, 0, 0, 1355035], [0, 0, 0, 1419856], [0, 0, 0, 1484677], [0, 0, 0, 1549498], [0, 0, 0, 1614319]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 91554704484922668⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 88225664991928504⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85003576200999160⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8601864], [0, 0, 0, 7781312], [0, 0, 0, 6960759], [0, 0, 0, 6140207], [0, 0, 0, 5319654]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 91236043717050729⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90791932029387796⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 91194674491358508⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90423078798683996⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 90825458673620694⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 87488334103992446⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84350234154559438⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8608652], [0, 0, 0, 7794157], [0, 0, 0, 6979661], [0, 0, 0, 6165166], [0, 0, 0, 5350671]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p47_10 :
    checkSlimSubtree1011Fast sqN_b0_p47 pc_b0_p47_8 specTight_b0_p47 5
      { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨219781, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_11 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 85353847374764864⟩), (true, ⟨false, 76189138849846740⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1494009], [0, 0, 0, 3314219]⟩) (.active ⟨[0, 0, 0, 7160374], [0, 0, 0, 5340164], [0, 0, 0, 3519954], [0, 0, 0, 1699744], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85353847374764864⟩), (true, ⟨false, 76189138849846740⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 78211070358833042⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71567282500409803⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 77616728081956473⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71029465700390023⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 79315266874017930⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8676847], [0, 0, 0, 7860197], [0, 0, 0, 7043547], [0, 0, 0, 6226897], [0, 0, 0, 5410247]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p47_11 :
    checkSlimSubtree1011Fast sqN_b0_p47 pc_b0_p47_8 specTight_b0_p47 5
      { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨219781, 8000000⟩, lamU := ⟨439562, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_12 : SlimCountTree1011 := .split 1 t_b0_p47_10 t_b0_p47_11

private theorem ok_b0_p47_12 :
    checkSlimSubtree1011Fast sqN_b0_p47 pc_b0_p47_8 specTight_b0_p47 5
      { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨219781, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_12 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨219781, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ }) (rBox := { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨219781, 8000000⟩, lamU := ⟨439562, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_10 ok_b0_p47_11

private def t_b0_p47_13 : SlimCountTree1011 :=
  (.leaf ⟨⟨[(false, ⟨false, 90446032096019714⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)

private theorem ok_b0_p47_13 :
    checkSlimSubtree1011Fast sqN_b0_p47 pc_b0_p47_9 specTight_b0_p47 5
      { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨219781, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_13 = true := by
  prawitz_kernel_rfl

private def pc_b0_p47_14 : ProbSlabCache :=
  { n := 11, pL := ⟨190, 400⟩, pU := ⟨191, 400⟩,
    massTbl := [(⟨false, 913585046492572⟩, ⟨false, 962835461986216⟩), (⟨false, 9183933888425329⟩, ⟨false, 9582505312148538⟩), (⟨false, 41964865375340600⟩, ⟨false, 43349428793052855⟩), (⟨false, 115051999330479255⟩, ⟨false, 117662735295429225⟩), (⟨false, 210286429398292170⟩, ⟨false, 212913521010776850⟩), (⟨false, 269045891010064014⟩, ⟨false, 269690459946983922⟩), (⟨false, 244005654237746940⟩, ⟨false, 245874474559437108⟩), (⟨false, 157690728929156280⟩, ⟨false, 160499058922940760⟩), (⟨false, 71336282134618215⟩, ⟨false, 73338086732731260⟩), (⟨false, 21514116834249930⟩, ⟨false, 22340629291788995⟩), (⟨false, 3893030665245227⟩, ⟨false, 4083311191130809⟩), (⟨false, 320205985453070⟩, ⟨false, 339239859724221⟩)],
    cumHiTbl := [⟨false, 962835461986216⟩, ⟨false, 10545340774134754⟩, ⟨false, 53894769567187609⟩, ⟨false, 171557504862616834⟩, ⟨false, 384471025873393684⟩, ⟨false, 654161485820377606⟩, ⟨false, 898167140058125008⟩, ⟨false, 1055857868987281618⟩, ⟨false, 1127194151121899998⟩, ⟨false, 1148708267956150038⟩, ⟨false, 1152601298621395276⟩, ⟨false, 1152921504606848348⟩],
    cdfMidTbl := [⟨⟨false, 937916412408422⟩, ⟨false, 937916412408423⟩⟩, ⟨⟨false, 10319319000484061⟩, ⟨false, 10319319000484084⟩⟩, ⟨⟨false, 52972235301878086⟩, ⟨false, 52972235301878164⟩⟩, ⟨⟨false, 169326133470120106⟩, ⟨false, 169326133470120349⟩⟩, ⟨⟨false, 380929165461051676⟩, ⟨false, 380929165461052249⟩⟩, ⟨⟨false, 650306390434710016⟩, ⟨false, 650306390434711513⟩⟩, ⟨⟨false, 895253222689993636⟩, ⟨false, 895253222689995595⟩⟩, ⟨⟨false, 1054347568222320676⟩, ⟨false, 1054347568222322965⟩⟩, ⟨⟨false, 1126680438923772586⟩, ⟨false, 1126680438923775040⟩⟩, ⟨⟨false, 1148604721928747211⟩, ⟨false, 1148604721928749775⟩⟩, ⟨⟨false, 1152591906570702033⟩, ⟨false, 1152591906570704608⟩⟩, ⟨⟨false, 1152921504606845401⟩, ⟨false, 1152921504606847978⟩⟩] }

private theorem pc_b0_p47_14_eq :
    pc_b0_p47_14 = buildProbSlabCache specTight_b0_p47.n ⟨190, 400⟩ ⟨191, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p47_15 : ProbSlabCache :=
  { n := 11, pL := ⟨191, 400⟩, pU := ⟨192, 400⟩,
    massTbl := [(⟨false, 866635589296822⟩, ⟨false, 913585046492574⟩), (⟨false, 8799684445167726⟩, ⟨false, 9183933888425340⟩), (⟨false, 40613928208466470⟩, ⟨false, 41964865375340710⟩), (⟨false, 112469339654214840⟩, ⟨false, 115051999330479585⟩), (⟨false, 207635703977011860⟩, ⟨false, 210286429398292830⟩), (⟨false, 268329217447215540⟩, ⟨false, 269045891010064476⟩), (⟨false, 245874474559436184⟩, ⟨false, 247688508412814700⟩), (⟨false, 160499058922940430⟩, ⟨false, 163311104448009540⟩), (⟨false, 73338086732731095⟩, ⟨false, 75374355899081415⟩), (⟨false, 22340629291788885⟩, ⟨false, 23192109507409700⟩), (⟨false, 4083311191130787⟩, ⟨false, 4281620216752560⟩), (⟨false, 339239859724220⟩, ⟨false, 359296801405809⟩)],
    cumHiTbl := [⟨false, 913585046492574⟩, ⟨false, 10097518934917914⟩, ⟨false, 52062384310258624⟩, ⟨false, 167114383640738209⟩, ⟨false, 377400813039031039⟩, ⟨false, 646446704049095515⟩, ⟨false, 892321178608532623⟩, ⟨false, 1052820237531473383⟩, ⟨false, 1126158324264204643⟩, ⟨false, 1148498953555993638⟩, ⟨false, 1152582264747124447⟩, ⟨false, 1152921504606848668⟩],
    cdfMidTbl := [⟨⟨false, 889828860895999⟩, ⟨false, 889828860896001⟩⟩, ⟨⟨false, 9879874402754138⟩, ⟨false, 9879874402754151⟩⟩, ⟨⟨false, 51165095536227378⟩, ⟨false, 51165095536227446⟩⟩, ⟨⟨false, 164922215637811953⟩, ⟨false, 164922215637812186⟩⟩, ⟨⟨false, 373886134097796993⟩, ⟨false, 373886134097797556⟩⟩, ⟨⟨false, 642582664261451355⟩, ⟨false, 642582664261452380⟩⟩, ⟨⟨false, 889371084052050195⟩, ⟨false, 889371084052051682⟩⟩, ⟨⟨false, 1051275785627588655⟩, ⟨false, 1051275785627590472⟩⟩, ⟨⟨false, 1125627704936259120⟩, ⟨false, 1125627704936261102⟩⟩, ⟨⟨false, 1148390922438433995⟩, ⟨false, 1148390922438436087⟩⟩, ⟨⟨false, 1152572367188233983⟩, ⟨false, 1152572367188236097⟩⟩, ⟨⟨false, 1152921504606846016⟩, ⟨false, 1152921504606848132⟩⟩] }

private theorem pc_b0_p47_15_eq :
    pc_b0_p47_15 = buildProbSlabCache specTight_b0_p47.n ⟨191, 400⟩ ⟨192, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p47_16 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 90484346068960671⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90045068103479634⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 90447081580429250⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 89657920533023847⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 89657920533023847⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(true, ⟨false, 61413039029251916⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 89657919773996294⟩), (true, ⟨false, 34628093388148536⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(true, ⟨false, 34628093388148536⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89657919445500898⟩), (true, ⟨false, 9190969280744856⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))) (.leaf ⟨⟨[(false, ⟨false, 90059561623324192⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 86714245331904644⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83659471605389723⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8612273], [0, 0, 0, 7803990], [0, 0, 0, 6995707], [0, 0, 0, 6187424], [0, 0, 0, 5379141]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p47_16 :
    checkSlimSubtree1011Fast sqN_b0_p47 pc_b0_p47_14 specTight_b0_p47 5
      { pL := ⟨190, 400⟩, pU := ⟨191, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨219781, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_17 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 88995110463320197⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 89261656676565770⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 89261656676565770⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 89261656768232210⟩), (true, ⟨false, 34253699241893490⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89261656768232210⟩), (true, ⟨false, 34253699241893490⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.leaf ⟨⟨[(false, ⟨false, 89662921816730544⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 88856300290931332⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 88856300290931332⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 88856300290931332⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 89257185175073326⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 85903571743531431⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82931476848463172⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p47_17 :
    checkSlimSubtree1011Fast sqN_b0_p47 pc_b0_p47_15 specTight_b0_p47 5
      { pL := ⟨191, 400⟩, pU := ⟨192, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨219781, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_18 : SlimCountTree1011 := .split 0 t_b0_p47_16 t_b0_p47_17

private theorem ok_b0_p47_18 :
    checkSlimSubtree1011Fast sqN_b0_p47 pc_b0_p47_9 specTight_b0_p47 5
      { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨219781, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_18 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨190, 400⟩, pU := ⟨191, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨219781, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ }) (rBox := { pL := ⟨191, 400⟩, pU := ⟨192, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨219781, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p47_14_eq pc_b0_p47_15_eq ok_b0_p47_16 ok_b0_p47_17

private def t_b0_p47_19 : SlimCountTree1011 := .split 3 t_b0_p47_13 t_b0_p47_18

private theorem ok_b0_p47_19 :
    checkSlimSubtree1011Fast sqN_b0_p47 pc_b0_p47_9 specTight_b0_p47 5
      { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨219781, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_19 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨219781, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ }) (rBox := { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨219781, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_13 ok_b0_p47_18

private def t_b0_p47_20 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 82950336340128780⟩), (true, ⟨false, 73738594871253831⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 688249], [0, 0, 0, 1569978]⟩) (.active ⟨[0, 0, 0, 5146457], [0, 0, 0, 4264728], [0, 0, 0, 3383000], [0, 0, 0, 2501271], [0, 0, 0, 1619542]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83777243919364570⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76128687060675882⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69646385559487917⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 73367964185114943⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66965402571960182⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 78063354116654076⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8680270], [0, 0, 0, 7876250], [0, 0, 0, 7072230], [0, 0, 0, 6268210], [0, 0, 0, 5464190]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p47_20 :
    checkSlimSubtree1011Fast sqN_b0_p47 pc_b0_p47_9 specTight_b0_p47 5
      { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨219781, 8000000⟩, lamU := ⟨439562, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_21 : SlimCountTree1011 := .split 1 t_b0_p47_19 t_b0_p47_20

private theorem ok_b0_p47_21 :
    checkSlimSubtree1011Fast sqN_b0_p47 pc_b0_p47_9 specTight_b0_p47 5
      { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨219781, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_21 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨219781, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ }) (rBox := { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨219781, 8000000⟩, lamU := ⟨439562, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_19 ok_b0_p47_20

private def t_b0_p47_22 : SlimCountTree1011 := .split 0 t_b0_p47_12 t_b0_p47_21

private theorem ok_b0_p47_22 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨219781, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_22 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨219781, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ }) (rBox := { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨219781, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p47_8_eq pc_b0_p47_9_eq ok_b0_p47_12 ok_b0_p47_21

private def t_b0_p47_23 : SlimCountTree1011 := .split 3 t_b0_p47_7 t_b0_p47_22

private theorem ok_b0_p47_23 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨219781, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_23 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨219781, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨219781, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_7 ok_b0_p47_22

private def t_b0_p47_24 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 70205705689502236⟩), (true, ⟨false, 53362437470299404⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76193840241261047⟩), (true, ⟨false, 59057106317246891⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 44830002902604094⟩), (true, ⟨false, 13751493560032792⟩)], [(false, ⟨false, 44654291485407353⟩), (false, ⟨false, 44626298425614594⟩), (false, ⟨false, 44621824977040854⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 38853473498949955⟩), (true, ⟨false, 27693511968692569⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(true, ⟨false, 43935359652420468⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 61040712864454649⟩), (true, ⟨false, 44464656248609103⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69429938761562894⟩), (true, ⟨false, 52433824320990897⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34604849029996172⟩), (true, ⟨false, 4943566092085011⟩)], [(false, ⟨false, 33982016210708091⟩), (false, ⟨false, 33833032359717219⟩), (false, ⟨false, 33796725809406056⟩)], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 29729052843317426⟩), (true, ⟨false, 18812371303543365⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(true, ⟨false, 37304177259073030⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 77477374720538573⟩), (true, ⟨false, 60277961386537340⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 1081], [0, 0, 0, 1756685], [0, 0, 0, 3512288], [0, 0, 0, 5267892]⟩) (.active ⟨[0, 0, 0, 4901810], [0, 0, 0, 3146206], [0, 0, 0, 1390602], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(true, ⟨false, 45047469916168061⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12471688], [0, 0, 0, 11655038], [0, 0, 0, 10838388], [0, 0, 0, 10021738], [0, 0, 0, 9205088]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 45047469916168061⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75800824065857852⟩), (true, ⟨false, 58491090687098544⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1720156], [0, 0, 0, 3483613], [0, 0, 0, 5247071]⟩) (.active ⟨[0, 0, 0, 4949916], [0, 0, 0, 3186458], [0, 0, 0, 1423000], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(true, ⟨false, 42515157048489503⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12377063], [0, 0, 0, 11573043], [0, 0, 0, 10769023], [0, 0, 0, 9965003], [0, 0, 0, 9160984]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 43128800975498756⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p47_24 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨219781, 4000000⟩, lamU := ⟨439562, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_25 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 59366060704985020⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55511930851088673⟩), (true, ⟨false, 62431734135487499⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15514773], [0, 0, 0, 14694220], [0, 0, 0, 13873668], [0, 0, 0, 13053115], [0, 0, 0, 12232563]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50270149684138671⟩), (true, ⟨false, 73408463380797642⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15389776], [0, 0, 0, 14569223], [0, 0, 0, 13748671], [0, 0, 0, 12928118], [0, 0, 0, 12107566]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 52802170861945146⟩), (true, ⟨false, 59498371469410293⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15469355], [0, 0, 0, 14654860], [0, 0, 0, 13840365], [0, 0, 0, 13025870], [0, 0, 0, 12211374]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 47748322564954158⟩), (true, ⟨false, 70531512797100457⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15344643], [0, 0, 0, 14530148], [0, 0, 0, 13715653], [0, 0, 0, 12901158], [0, 0, 0, 12086662]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.split 4 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 31945530403473062⟩), (true, ⟨false, 41309929377984493⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23080053672319664⟩), (true, ⟨false, 33641705179797005⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 38639824963307533⟩), (true, ⟨false, 48083845755368582⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15703877], [0, 0, 0, 14887227], [0, 0, 0, 14070577], [0, 0, 0, 13253927], [0, 0, 0, 12437277]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 26493823777965302⟩), (true, ⟨false, 57747703025685105⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 31968859009731166⟩), (true, ⟨false, 63852571793412491⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 8380098], [0, 0, 0, 7939290], [0, 0, 0, 7498483], [0, 0, 0, 7057676], [0, 0, 0, 6616868]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 51122261647682408⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49540006026160335⟩), (true, ⟨false, 56005647840790779⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15425913], [0, 0, 0, 14617630], [0, 0, 0, 13809346], [0, 0, 0, 13001063], [0, 0, 0, 12192780]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44682252201773218⟩), (true, ⟨false, 67079213984501255⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15301699], [0, 0, 0, 14493415], [0, 0, 0, 13685132], [0, 0, 0, 12876849], [0, 0, 0, 12068566]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 45734700207637732⟩), (true, ⟨false, 51962638372330434⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41081829920526472⟩), (true, ⟨false, 63060666933150559⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15260735], [0, 0, 0, 14458814], [0, 0, 0, 13656893], [0, 0, 0, 12854973], [0, 0, 0, 12053052]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 24745911118828704⟩), (true, ⟨false, 33357761172198256⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32828030910664933⟩), (true, ⟨false, 41605899621313022⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 19075964621890278⟩), (true, ⟨false, 48871540233822096⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 26773244390767330⟩), (true, ⟨false, 57528770652495100⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 8326366], [0, 0, 0, 7892376], [0, 0, 0, 7458387], [0, 0, 0, 7024397], [0, 0, 0, 6590407]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p47_25 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨219781, 4000000⟩, lamU := ⟨439562, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_26 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 57153010232381501⟩), (true, ⟨false, 63972465888059004⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51974916693963726⟩), (true, ⟨false, 75010189767902688⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12067880], [0, 0, 0, 11251230], [0, 0, 0, 10434580], [0, 0, 0, 9617930], [0, 0, 0, 8801280]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 66364808838130437⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 39776242889162469⟩), (true, ⟨false, 49251731445081482⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 33065700448206883⟩), (true, ⟨false, 65071717108114859⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 2835875], [0, 0, 0, 2577482], [0, 0, 0, 2319089], [0, 0, 0, 2060696], [0, 0, 0, 1802303]⟩) (.active ⟨[0, 0, 0, 266062], [0, 0, 0, 524455], [0, 0, 0, 782848], [0, 0, 0, 1041241], [0, 0, 0, 1299634]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55322140577663503⟩), (true, ⟨false, 61761134984647982⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50451948507569323⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11989174], [0, 0, 0, 11185155], [0, 0, 0, 10381135], [0, 0, 0, 9577115], [0, 0, 0, 8773095]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 65328141508002121⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38179351557629414⟩), (true, ⟨false, 47106929468651874⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 31922289362422042⟩), (true, ⟨false, 63267384251996324⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 2814166], [0, 0, 0, 2559769], [0, 0, 0, 2305372], [0, 0, 0, 2050975], [0, 0, 0, 1796578]⟩) (.active ⟨[0, 0, 0, 283739], [0, 0, 0, 538136], [0, 0, 0, 792533], [0, 0, 0, 1046930], [0, 0, 0, 1301327]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p47_26 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨219781, 4000000⟩, lamU := ⟨439562, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_27 : SlimCountTree1011 := .split 3 t_b0_p47_25 t_b0_p47_26

private theorem ok_b0_p47_27 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨219781, 4000000⟩, lamU := ⟨439562, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_27 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨219781, 4000000⟩, lamU := ⟨439562, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨219781, 4000000⟩, lamU := ⟨439562, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_25 ok_b0_p47_26

private def t_b0_p47_28 : SlimCountTree1011 := .split 2 t_b0_p47_24 t_b0_p47_27

private theorem ok_b0_p47_28 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨219781, 4000000⟩, lamU := ⟨439562, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_28 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨219781, 4000000⟩, lamU := ⟨439562, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨219781, 4000000⟩, lamU := ⟨439562, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_24 ok_b0_p47_27

private def t_b0_p47_29 : SlimCountTree1011 := .split 1 t_b0_p47_23 t_b0_p47_28

private theorem ok_b0_p47_29 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨219781, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_29 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨219781, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨219781, 4000000⟩, lamU := ⟨439562, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_23 ok_b0_p47_28

private def t_b0_p47_30 : SlimCountTree1011 := .split 3 t_b0_p47_6 t_b0_p47_29

private theorem ok_b0_p47_30 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨219781, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_30 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨219781, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨219781, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_6 ok_b0_p47_29

private def t_b0_p47_31 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(true, ⟨false, 27680069117541859⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 20829260312994218⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.leaf ⟨⟨[(true, ⟨false, 28750080328553129⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 26686515773137931⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward)) (.split 3 (.leaf ⟨⟨[], [], (.ownSingle 8)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 19021101578417175⟩), (true, ⟨false, 31017883203451680⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 12154693418637294⟩), (true, ⟨false, 51248292967726380⟩)], [(true, ⟨false, 51220365752322143⟩), (true, ⟨false, 51216498953831492⟩), (true, ⟨false, 51215961946658013⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18869037], [0, 0, 0, 18065017], [0, 0, 0, 17260997], [0, 0, 0, 16456978], [0, 0, 0, 15652958]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15557742], [0, 0, 0, 14753722], [0, 0, 0, 13949702], [0, 0, 0, 13145682], [0, 0, 0, 12341663]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 20216839972946716⟩), (true, ⟨false, 32210592272454330⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 13206450271058346⟩), (true, ⟨false, 52482020374408498⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 19365051250706293⟩), (true, ⟨false, 30657713703656551⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 12994824759845131⟩), (true, ⟨false, 51488413507105699⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) .leafJointInward)))

private theorem ok_b0_p47_31 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨219781, 2000000⟩, lamU := ⟨439562, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_32 : SlimCountTree1011 := .split 1 t_b0_p47_30 t_b0_p47_31

private theorem ok_b0_p47_32 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨219781, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_32 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨219781, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨219781, 2000000⟩, lamU := ⟨439562, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_30 ok_b0_p47_31

private def t_b0_p47_33 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 92845929777341666⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 91359821531494246⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92983824378319272⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 77477374720538573⟩), (true, ⟨false, 60277961386537340⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 45047469916168061⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75800824065857852⟩), (true, ⟨false, 58491090687098544⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 43128800975498756⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 79445731841852160⟩), (true, ⟨false, 62519257702768777⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67055474699877823⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 25670713140875009⟩), (true, ⟨false, 13415578877142687⟩)], [(false, ⟨false, 25223775480640311⟩), (true, ⟨false, 13052283287329054⟩), (false, ⟨false, 25021902522871453⟩), (true, ⟨false, 12928122565333855⟩), (false, ⟨false, 24935156415757931⟩), (true, ⟨false, 12879009707862156⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p47_33 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 5
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨219781, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ } t_b0_p47_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_34 : SlimCountTree1011 := .split 3 t_b0_p47_32 t_b0_p47_33

private theorem ok_b0_p47_34 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 5
      specTight_b0_p47.rootBoxShift t_b0_p47_34 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨219781, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨219781, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨92189, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_32 ok_b0_p47_33

private def t_b0_p47_35 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 49906380386010777⟩), (true, ⟨false, 49906380386010777⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(true, ⟨false, 19427286713254672⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_35 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 6
      specTight_b0_p47.rootBoxShift t_b0_p47_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_36 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p47_36 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 7
      specTight_b0_p47.rootBoxShift t_b0_p47_36 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_37 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p47_37 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 8
      specTight_b0_p47.rootBoxShift t_b0_p47_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_38 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p47_38 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 9
      specTight_b0_p47.rootBoxShift t_b0_p47_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_39 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p47_39 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 10
      specTight_b0_p47.rootBoxShift t_b0_p47_39 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_40 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p47_40 :
    checkSlimSubtree1011Fast sqN_b0_p47 rc0_b0_p47 specTight_b0_p47 11
      specTight_b0_p47.rootBoxShift t_b0_p47_40 = true := by
  prawitz_kernel_rfl

private def roots_b0_p47 : List SlimCountTree1011 :=
  [t_b0_p47_1, t_b0_p47_2, t_b0_p47_3, t_b0_p47_4, t_b0_p47_5, t_b0_p47_34, t_b0_p47_35, t_b0_p47_36, t_b0_p47_37, t_b0_p47_38, t_b0_p47_39, t_b0_p47_40]

private theorem roots_b0_p47_ok :
    checkSlimCountForest1011Fast specTight_b0_p47 roots_b0_p47 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p47_eq rc0_b0_p47_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p47_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p47_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p47_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p47_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p47_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p47_34
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p47_35
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p47_36
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p47_37
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p47_38
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p47_39
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p47_40
    (by decide)))))))))))))

theorem b0_p47_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p47 P H) :
    Real.sqrt (spec_b0_p47.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p47.n H - gaussianCDF (H / Real.sqrt (spec_b0_p47.n : ℝ))) ≤
      spec_b0_p47.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p47) (checkScalarTightSpec_sound tight_b0_p47_ok hyp) roots_b0_p47_ok

theorem b0_p47_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p47 P H) :
    Real.sqrt (spec_b0_p47.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p47.n H - gaussianCDF (H / Real.sqrt (spec_b0_p47.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p47) (checkScalarTightSpec_sound tight_b0_p47_ok hyp) (by prawitz_kernel_rfl) roots_b0_p47_ok

end BerryEsseen.Data.Compact10To11.N11

end
