module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p43 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨43, 100⟩, pU := ⟨44, 100⟩,
    lamMax := ⟨73731, 250000⟩, d0 := ⟨111909, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨21, 10⟩,
    outer0 := ⟨43657, 100000⟩, outer1 := ⟨510469, 1000000⟩,
    hMinus := ⟨1511817, 1000000⟩, hPlus := ⟨1511817, 1000000⟩,
    dCap := ⟨240139, 250000⟩,
    bCharge := ⟨711, 250000⟩, gCharge := ⟨4278981, 500000⟩, hCharge := ⟨1623659, 500000⟩,
    gapA := ⟨62567, 100000⟩, gapB := ⟨175693, 200000⟩,
    quads := [
    { a := ⟨false, 675183, 1000000⟩, fPlus := ⟨false, 67079, 200000⟩, fMinus := ⟨false, 507201, 1000000⟩, qBudget := ⟨209773, 500000⟩ },
    { a := ⟨false, 73851, 100000⟩, fPlus := ⟨false, 67079, 200000⟩, fMinus := ⟨false, 507201, 1000000⟩, qBudget := ⟨514337, 1000000⟩ },
    { a := ⟨false, 168853, 250000⟩, fPlus := ⟨false, 167677, 500000⟩, fMinus := ⟨false, 101471, 200000⟩, qBudget := ⟨419791, 1000000⟩ },
    { a := ⟨false, 29551, 40000⟩, fPlus := ⟨false, 167677, 500000⟩, fMinus := ⟨false, 101471, 200000⟩, qBudget := ⟨514601, 1000000⟩ },
    { a := ⟨false, 281843, 500000⟩, fPlus := ⟨false, 333779, 1000000⟩, fMinus := ⟨false, 16037, 31250⟩, qBudget := ⟨53631, 125000⟩ },
    { a := ⟨false, 309619, 500000⟩, fPlus := ⟨false, 333779, 1000000⟩, fMinus := ⟨false, 16037, 31250⟩, qBudget := ⟨524567, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 31031, 500000⟩, ⟨false, 184489, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p43 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_b0_p43_eq :
    sqN_b0_p43 = sqrtCheckedF (DInterval.ofNat spec_b0_p43.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p43 : ProbSlabCache :=
  { n := 13, pL := ⟨43, 100⟩, pU := ⟨44, 100⟩,
    massTbl := [(⟨false, 614107060989763⟩, ⟨false, 772988198764568⟩), (⟨false, 6272664980109710⟩, ⟨false, 7580708826480595⟩), (⟨false, 29571134906231490⟩, ⟨false, 34312682056701594⟩), (⟨false, 85193031515571694⟩, ⟨false, 94911687794268202⟩), (⟨false, 167343454762729960⟩, ⟨false, 179000112945330820⟩), (⟨false, 236671457450146290⟩, ⟨false, 243063311262606549⟩), (⟨false, 244484734135486416⟩, ⟨false, 247941526852536660⟩), (⟨false, 184435852067120940⟩, ⟨false, 194811199669849620⟩), (⟨false, 104351863669554501⟩, ⟨false, 114799456948304700⟩), (⟨false, 43734211869306530⟩, ⟨false, 50110874064736485⟩), (⟨false, 13196990248281840⟩, ⟨false, 15749131848917038⟩), (⟨false, 2715170242469490⟩, ⟨false, 3374813967625152⟩), (⟨false, 341381053877734⟩, ⟨false, 441939924331867⟩), (⟨false, 19810236594795⟩, ⟨false, 26710654767310⟩)],
    cumHiTbl := [⟨false, 772988198764568⟩, ⟨false, 8353697025245163⟩, ⟨false, 42666379081946757⟩, ⟨false, 137578066876214959⟩, ⟨false, 316578179821545779⟩, ⟨false, 559641491084152328⟩, ⟨false, 804126225219640460⟩, ⟨false, 988562077286763116⟩, ⟨false, 1092913940956320191⟩, ⟨false, 1136648152825627436⟩, ⟨false, 1149845143073909848⟩, ⟨false, 1152560313316379416⟩, ⟨false, 1152901694370257176⟩, ⟨false, 1152921504606851972⟩],
    cdfMidTbl := [⟨⟨false, 689333780603214⟩, ⟨false, 689333780603215⟩⟩, ⟨⟨false, 7588771885578734⟩, ⟨false, 7588771885578761⟩⟩, ⟨⟨false, 39460512512102870⟩, ⟨false, 39460512512102975⟩⟩, ⟨⟨false, 129434718351582260⟩, ⟨false, 129434718351582937⟩⟩, ⟨⟨false, 302615158794828210⟩, ⟨false, 302615158794829602⟩⟩, ⟨⟨false, 542615662984316967⟩, ⟨false, 542615662984319646⟩⟩, ⟨⟨false, 788987861975296743⟩, ⟨false, 788987861975301138⟩⟩, ⟨⟨false, 978672652348882107⟩, ⟨false, 978672652348889934⟩⟩, ⟨⟨false, 1088203029091151304⟩, ⟨false, 1088203029091160418⟩⟩, ⟨⟨false, 1135052305278847429⟩, ⟨false, 1135052305278857258⟩⟩, ⟨⟨false, 1149480223963199745⟩, ⟨false, 1149480223963210146⟩⟩, ⟨⟨false, 1152509738666832825⟩, ⟨false, 1152509738666843382⟩⟩, ⟨⟨false, 1152898481704024685⟩, ⟨false, 1152898481704035268⟩⟩, ⟨⟨false, 1152921504606839996⟩, ⟨false, 1152921504606850580⟩⟩] }

private theorem rc0_b0_p43_eq :
    rc0_b0_p43 = buildProbSlabCache spec_b0_p43.n
      spec_b0_p43.rootBoxShift.pL spec_b0_p43.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p43_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_1 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 0
      spec_b0_p43.rootBoxShift t_b0_p43_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_2 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 1
      spec_b0_p43.rootBoxShift t_b0_p43_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_3 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 2
      spec_b0_p43.rootBoxShift t_b0_p43_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_4 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 3
      spec_b0_p43.rootBoxShift t_b0_p43_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_5 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 4
      spec_b0_p43.rootBoxShift t_b0_p43_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_6 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_7 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 42795581273500111⟩), (false, ⟨false, 39738754039678674⟩), (false, ⟨false, 39547702337564834⟩), (false, ⟨false, 39452176486507914⟩), (false, ⟨false, 39404413560979454⟩), (true, ⟨false, 54346030598889996⟩), (true, ⟨false, 53581823790434636⟩), (true, ⟨false, 53199720386206956⟩), (true, ⟨false, 53175838923442726⟩)], [(true, ⟨false, 53165676474810388⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 16460406], [0, 0, 0, 15597281], [0, 0, 0, 14734156], [0, 0, 0, 13871031], [0, 0, 0, 13007907]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))

private theorem ok_b0_p43_7 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_7 = true := by
  prawitz_kernel_rfl

private def pc_b0_p43_8 : ProbSlabCache :=
  { n := 13, pL := ⟨86, 200⟩, pU := ⟨87, 200⟩,
    massTbl := [(⟨false, 689333780603214⟩, ⟨false, 772988198764568⟩), (⟨false, 6899438104975520⟩, ⟨false, 7580708826480595⟩), (⟨false, 31871740626524136⟩, ⟨false, 34312682056701594⟩), (⟨false, 89974205839479390⟩, ⟨false, 94911687794268202⟩), (⟨false, 173180440443245950⟩, ⟨false, 179000112945330820⟩), (⟨false, 240000504189488757⟩, ⟨false, 243063311262606549⟩), (⟨false, 244484734135486416⟩, ⟨false, 246372198990981492⟩), (⟨false, 184435852067120940⟩, ⟨false, 189684790373588796⟩), (⟨false, 104351863669554501⟩, ⟨false, 109530376742270484⟩), (⟨false, 43734211869306530⟩, ⟨false, 46849276187696840⟩), (⟨false, 13196990248281840⟩, ⟨false, 14427918684352888⟩), (⟨false, 2715170242469490⟩, ⟨false, 3029514703633236⟩), (⟨false, 341381053877734⟩, ⟨false, 388743037191886⟩), (⟨false, 19810236594795⟩, ⟨false, 23022902815312⟩)],
    cumHiTbl := [⟨false, 772988198764568⟩, ⟨false, 8353697025245163⟩, ⟨false, 42666379081946757⟩, ⟨false, 137578066876214959⟩, ⟨false, 316578179821545779⟩, ⟨false, 559641491084152328⟩, ⟨false, 804126225219640460⟩, ⟨false, 988562077286763116⟩, ⟨false, 1092913940956320191⟩, ⟨false, 1136648152825627436⟩, ⟨false, 1149845143073909848⟩, ⟨false, 1152560313316379416⟩, ⟨false, 1152901694370257176⟩, ⟨false, 1152921504606851972⟩],
    cdfMidTbl := [⟨⟨false, 730055699942428⟩, ⟨false, 730055699942429⟩⟩, ⟨⟨false, 7963074506861008⟩, ⟨false, 7963074506861035⟩⟩, ⟨⟨false, 41037407201052628⟩, ⟨false, 41037407201052733⟩⟩, ⟨⟨false, 133460982997009462⟩, ⟨false, 133460982997009853⟩⟩, ⟨⟨false, 309554359788865557⟩, ⟨false, 309554359788866663⟩⟩, ⟨⟨false, 551120340110381121⟩, ⟨false, 551120340110383514⟩⟩, ⟨⟨false, 796588267250598045⟩, ⟨false, 796588267250603870⟩⟩, ⟨⟨false, 983662943000630973⟩, ⟨false, 983662943000638514⟩⟩, ⟨⟨false, 1090592190483303588⟩, ⟨false, 1090592190483313703⟩⟩, ⟨⟨false, 1135865709363632613⟩, ⟨false, 1135865709363643443⟩⟩, ⟨⟨false, 1149667152123627217⟩, ⟨false, 1149667152123638333⟩⟩, ⟨⟨false, 1152535773986837905⟩, ⟨false, 1152535773986849177⟩⟩, ⟨⟨false, 1152900143724235441⟩, ⟨false, 1152900143724246739⟩⟩, ⟨⟨false, 1152921504606841261⟩, ⟨false, 1152921504606852560⟩⟩] }

private theorem pc_b0_p43_8_eq :
    pc_b0_p43_8 = buildProbSlabCache spec_b0_p43.n ⟨86, 200⟩ ⟨87, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p43_9 : ProbSlabCache :=
  { n := 13, pL := ⟨87, 200⟩, pU := ⟨88, 200⟩,
    massTbl := [(⟨false, 614107060989763⟩, ⟨false, 689333780603215⟩), (⟨false, 6272664980109710⟩, ⟨false, 6899438104975546⟩), (⟨false, 29571134906231490⟩, ⟨false, 31871740626524214⟩), (⟨false, 85193031515571694⟩, ⟨false, 89974205839479962⟩), (⟨false, 167343454762729960⟩, ⟨false, 173180440443246665⟩), (⟨false, 236671457450146290⟩, ⟨false, 240000504189490044⟩), (⟨false, 246372198990979776⟩, ⟨false, 247941526852536660⟩), (⟨false, 189684790373585364⟩, ⟨false, 194811199669849620⟩), (⟨false, 109530376742269197⟩, ⟨false, 114799456948304700⟩), (⟨false, 46849276187696125⟩, ⟨false, 50110874064736485⟩), (⟨false, 14427918684352316⟩, ⟨false, 15749131848917038⟩), (⟨false, 3029514703633080⟩, ⟨false, 3374813967625152⟩), (⟨false, 388743037191860⟩, ⟨false, 441939924331867⟩), (⟨false, 23022902815311⟩, ⟨false, 26710654767310⟩)],
    cumHiTbl := [⟨false, 689333780603215⟩, ⟨false, 7588771885578761⟩, ⟨false, 39460512512102975⟩, ⟨false, 129434718351582937⟩, ⟨false, 302615158794829602⟩, ⟨false, 542615662984319646⟩, ⟨false, 788987861975301138⟩, ⟨false, 978672652348889934⟩, ⟨false, 1088203029091160418⟩, ⟨false, 1135052305278857258⟩, ⟨false, 1149480223963210146⟩, ⟨false, 1152509738666843382⟩, ⟨false, 1152898481704035268⟩, ⟨false, 1152921504606850580⟩],
    cdfMidTbl := [⟨⟨false, 650717652052223⟩, ⟨false, 650717652052225⟩⟩, ⟨⟨false, 7230196133913586⟩, ⟨false, 7230196133913614⟩⟩, ⟨⟨false, 37934429049266596⟩, ⟨false, 37934429049266780⟩⟩, ⟨⟨false, 125498352548606598⟩, ⟨false, 125498352548607354⟩⟩, ⟨⟨false, 295761537130656443⟩, ⟨false, 295761537130658629⟩⟩, ⟨⟨false, 534129995545525940⟩, ⟨false, 534129995545530700⟩⟩, ⟨⟨false, 781326915383168000⟩, ⟨false, 781326915383176192⟩⟩, ⟨⟨false, 973591186368000332⟩, ⟨false, 973591186368011956⟩⟩, ⟨⟨false, 1085745344442485573⟩, ⟨false, 1085745344442499771⟩⟩, ⟨⟨false, 1134207017684546938⟩, ⟨false, 1134207017684562566⟩⟩, ⟨⟨false, 1149283982693188188⟩, ⟨false, 1149283982693204388⟩⟩, ⟨⟨false, 1152482126785930254⟩, ⟨false, 1152482126785946610⟩⟩, ⟨⟨false, 1152896701020174593⟩, ⟨false, 1152896701020190975⟩⟩, ⟨⟨false, 1152921504606838784⟩, ⟨false, 1152921504606855168⟩⟩] }

private theorem pc_b0_p43_9_eq :
    pc_b0_p43_9 = buildProbSlabCache spec_b0_p43.n ⟨87, 200⟩ ⟨88, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p43_10 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 26170848], [0, 0, 0, 24364177], [0, 0, 0, 22557506], [0, 0, 0, 20750834], [0, 0, 0, 18944163]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 26097116], [0, 0, 0, 24312499], [0, 0, 0, 22527881], [0, 0, 0, 20743264], [0, 0, 0, 18958646]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))))

private theorem ok_b0_p43_10 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_8 spec_b0_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_10 = true := by
  prawitz_kernel_rfl

private def pc_b0_p43_11 : ProbSlabCache :=
  { n := 13, pL := ⟨172, 400⟩, pU := ⟨173, 400⟩,
    massTbl := [(⟨false, 730055699942428⟩, ⟨false, 772988198764568⟩), (⟨false, 7233018806918580⟩, ⟨false, 7580708826480595⟩), (⟨false, 33074332694191620⟩, ⟨false, 34312682056701594⟩), (⟨false, 92423575795956834⟩, ⟨false, 94911687794268202⟩), (⟨false, 176093376791856095⟩, ⟨false, 179000112945330820⟩), (⟨false, 241565980321515564⟩, ⟨false, 243063311262606549⟩), (⟨false, 244484734135486416⟩, ⟨false, 245467927140220356⟩), (⟨false, 184435852067120940⟩, ⟨false, 187074675750034644⟩), (⟨false, 104351863669554501⟩, ⟨false, 106929247482675189⟩), (⟨false, 43734211869306530⟩, ⟨false, 45273518880329740⟩), (⟨false, 13196990248281840⟩, ⟨false, 13801442759994890⟩), (⟨false, 2715170242469490⟩, ⟨false, 2868621863210844⟩), (⟨false, 341381053877734⟩, ⟨false, 364369737397562⟩), (⟨false, 19810236594795⟩, ⟨false, 21360882605821⟩)],
    cumHiTbl := [⟨false, 772988198764568⟩, ⟨false, 8353697025245163⟩, ⟨false, 42666379081946757⟩, ⟨false, 137578066876214959⟩, ⟨false, 316578179821545779⟩, ⟨false, 559641491084152328⟩, ⟨false, 804126225219640460⟩, ⟨false, 988562077286763116⟩, ⟨false, 1092913940956320191⟩, ⟨false, 1136648152825627436⟩, ⟨false, 1149845143073909848⟩, ⟨false, 1152560313316379416⟩, ⟨false, 1152901694370257176⟩, ⟨false, 1152921504606851972⟩],
    cdfMidTbl := [⟨⟨false, 751238895478733⟩, ⟨false, 751238895478735⟩⟩, ⟨⟨false, 8156308008054816⟩, ⟨false, 8156308008054831⟩⟩, ⟨⟨false, 41845303750983342⟩, ⟨false, 41845303750983435⟩⟩, ⟨⟨false, 135508116091213332⟩, ⟨false, 135508116091213711⟩⟩, ⟨⟨false, 313055754868022347⟩, ⟨false, 313055754868023441⟩⟩, ⟨⟨false, 555379015704063589⟩, ⟨false, 555379015704065970⟩⟩, ⟨⟨false, 800365169516324593⟩, ⟨false, 800365169516328690⟩⟩, ⟨⟨false, 986123901527817805⟩, ⟨false, 986123901527825334⟩⟩, ⟨⟨false, 1091761422204683125⟩, ⟨false, 1091761422204693228⟩⟩, ⟨⟨false, 1136260744101531515⟩, ⟨false, 1136260744101542333⟩⟩, ⟨⟨false, 1149757241731784295⟩, ⟨false, 1149757241731795399⟩⟩, ⟨⟨false, 1152548225757221175⟩, ⟨false, 1152548225757232357⟩⟩, ⟨⟨false, 1152900932529666488⟩, ⟨false, 1152900932529677696⟩⟩, ⟨⟨false, 1152921504606842081⟩, ⟨false, 1152921504606853290⟩⟩] }

private theorem pc_b0_p43_11_eq :
    pc_b0_p43_11 = buildProbSlabCache spec_b0_p43.n ⟨172, 400⟩ ⟨173, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p43_12 : ProbSlabCache :=
  { n := 13, pL := ⟨173, 400⟩, pU := ⟨174, 400⟩,
    massTbl := [(⟨false, 689333780603214⟩, ⟨false, 730055699942429⟩), (⟨false, 6899438104975520⟩, ⟨false, 7233018806918606⟩), (⟨false, 31871740626524136⟩, ⟨false, 33074332694191698⟩), (⟨false, 89974205839479390⟩, ⟨false, 92423575795957120⟩), (⟨false, 173180440443245950⟩, ⟨false, 176093376791856810⟩), (⟨false, 240000504189488757⟩, ⟨false, 241565980321516851⟩), (⟨false, 245467927140216924⟩, ⟨false, 246372198990981492⟩), (⟨false, 187074675750032928⟩, ⟨false, 189684790373588796⟩), (⟨false, 106929247482672615⟩, ⟨false, 109530376742270484⟩), (⟨false, 45273518880329025⟩, ⟨false, 46849276187696840⟩), (⟨false, 13801442759994604⟩, ⟨false, 14427918684352888⟩), (⟨false, 2868621863210688⟩, ⟨false, 3029514703633236⟩), (⟨false, 364369737397536⟩, ⟨false, 388743037191886⟩), (⟨false, 21360882605820⟩, ⟨false, 23022902815312⟩)],
    cumHiTbl := [⟨false, 730055699942429⟩, ⟨false, 7963074506861035⟩, ⟨false, 41037407201052733⟩, ⟨false, 133460982997009853⟩, ⟨false, 309554359788866663⟩, ⟨false, 551120340110383514⟩, ⟨false, 796588267250603870⟩, ⟨false, 983662943000638514⟩, ⟨false, 1090592190483313703⟩, ⟨false, 1135865709363643443⟩, ⟨false, 1149667152123638333⟩, ⟨false, 1152535773986849177⟩, ⟨false, 1152900143724246739⟩, ⟨false, 1152921504606852560⟩],
    cdfMidTbl := [⟨⟨false, 709425075551789⟩, ⟨false, 709425075551791⟩⟩, ⟨⟨false, 7773920695450506⟩, ⟨false, 7773920695450534⟩⟩, ⟨⟨false, 40242529703461812⟩, ⟨false, 40242529703461996⟩⟩, ⟨⟨false, 131436555151275672⟩, ⟨false, 131436555151276428⟩⟩, ⟨⟨false, 306074120440411907⟩, ⟨false, 306074120440413378⟩⟩, ⟨⟨false, 546865783309274012⟩, ⟨false, 546865783309276770⟩⟩, ⟨⟨false, 792795752449802828⟩, ⟨false, 792795752449807302⟩⟩, ⟨⟨false, 981179194594977104⟩, ⟨false, 981179194594983294⟩⟩, ⟨⟨false, 1089406105893611375⟩, ⟨false, 1089406105893618852⟩⟩, ⟨⟨false, 1135462934714590065⟩, ⟨false, 1135462934714598257⟩⟩, ⟨⟨false, 1149574828401900913⟩, ⟨false, 1149574828401909391⟩⟩, ⟨⟨false, 1152522948275168131⟩, ⟨false, 1152522948275176687⟩⟩, ⟨⟨false, 1152899327081652201⟩, ⟨false, 1152899327081660783⟩⟩, ⟨⟨false, 1152921504606843231⟩, ⟨false, 1152921504606851814⟩⟩] }

private theorem pc_b0_p43_12_eq :
    pc_b0_p43_12 = buildProbSlabCache spec_b0_p43.n ⟨173, 400⟩ ⟨174, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p43_13 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18578504], [0, 0, 0, 17671021], [0, 0, 0, 16763539], [0, 0, 0, 15856056], [0, 0, 0, 14948573]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18583402], [0, 0, 0, 17681374], [0, 0, 0, 16779345], [0, 0, 0, 15877317], [0, 0, 0, 14975288]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [10], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6219678], [0, 0, 0, 6002175], [0, 0, 0, 5784672], [0, 0, 0, 5567169], [0, 0, 0, 5453513]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14799008], [0, 0, 0, 13895672], [0, 0, 0, 12992337], [0, 0, 0, 12089001], [0, 0, 0, 11422635]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p43_13 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_11 spec_b0_p43 5
      { pL := ⟨172, 400⟩, pU := ⟨173, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨73731, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_14 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18546201], [0, 0, 0, 17653892], [0, 0, 0, 16761584], [0, 0, 0, 15869275], [0, 0, 0, 14976966]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6236224], [0, 0, 0, 6020044], [0, 0, 0, 5803864], [0, 0, 0, 5587683], [0, 0, 0, 5471068]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8856686], [0, 0, 0, 8552395], [0, 0, 0, 8248104], [0, 0, 0, 7943813], [0, 0, 0, 7775556]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14838568], [0, 0, 0, 13946260], [0, 0, 0, 13053951], [0, 0, 0, 12161642], [0, 0, 0, 11488961]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))))

private theorem ok_b0_p43_14 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_12 spec_b0_p43 5
      { pL := ⟨173, 400⟩, pU := ⟨174, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨73731, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_15 : SlimCountTreeJ := .split 0 t_b0_p43_13 t_b0_p43_14

private theorem ok_b0_p43_15 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_8 spec_b0_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨73731, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_15 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨172, 400⟩, pU := ⟨173, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨73731, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨173, 400⟩, pU := ⟨174, 400⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨73731, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_11_eq pc_b0_p43_12_eq ok_b0_p43_13 ok_b0_p43_14

private def t_b0_p43_16 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18679661], [0, 0, 0, 16872989], [0, 0, 0, 15066318], [0, 0, 0, 13259647], [0, 0, 0, 11622361]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18593456], [0, 0, 0, 16786784], [0, 0, 0, 14980113], [0, 0, 0, 13173442], [0, 0, 0, 11742402]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18671481], [0, 0, 0, 16886863], [0, 0, 0, 15102245], [0, 0, 0, 13317628], [0, 0, 0, 11686881]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18585554], [0, 0, 0, 16800937], [0, 0, 0, 15016319], [0, 0, 0, 13231701], [0, 0, 0, 11805192]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p43_16 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_8 spec_b0_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨73731, 4000000⟩, lamU := ⟨147462, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_17 : SlimCountTreeJ := .split 1 t_b0_p43_15 t_b0_p43_16

private theorem ok_b0_p43_17 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_8 spec_b0_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨73731, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨73731, 4000000⟩, lamU := ⟨147462, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_15 ok_b0_p43_16

private def t_b0_p43_18 : SlimCountTreeJ := .split 3 t_b0_p43_10 t_b0_p43_17

private theorem ok_b0_p43_18 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_8 spec_b0_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_10 ok_b0_p43_17

private def t_b0_p43_19 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 17717688], [0, 0, 0, 16513997], [0, 0, 0, 15310306], [0, 0, 0, 14106614], [0, 0, 0, 12902923]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 25872166], [0, 0, 0, 24132359], [0, 0, 0, 22392551], [0, 0, 0, 20652743], [0, 0, 0, 18912935]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))))

private theorem ok_b0_p43_19 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_9 spec_b0_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_20 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18557243], [0, 0, 0, 17676081], [0, 0, 0, 16794919], [0, 0, 0, 15913757], [0, 0, 0, 15032594]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [10], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 10109881], [0, 0, 0, 9508896], [0, 0, 0, 8907912], [0, 0, 0, 8306927], [0, 0, 0, 7835371]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14798028], [0, 0, 0, 13928124], [0, 0, 0, 13058220], [0, 0, 0, 12188316], [0, 0, 0, 11498835]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))))

private theorem ok_b0_p43_20 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_9 spec_b0_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨73731, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_21 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18582117], [0, 0, 0, 16819792], [0, 0, 0, 15057468], [0, 0, 0, 13295144], [0, 0, 0, 11879647]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p43_21 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_9 spec_b0_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨73731, 4000000⟩, lamU := ⟨147462, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_22 : SlimCountTreeJ := .split 1 t_b0_p43_20 t_b0_p43_21

private theorem ok_b0_p43_22 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_9 spec_b0_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨73731, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨73731, 4000000⟩, lamU := ⟨147462, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_20 ok_b0_p43_21

private def t_b0_p43_23 : SlimCountTreeJ := .split 3 t_b0_p43_19 t_b0_p43_22

private theorem ok_b0_p43_23 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_9 spec_b0_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_19 ok_b0_p43_22

private def t_b0_p43_24 : SlimCountTreeJ := .split 0 t_b0_p43_18 t_b0_p43_23

private theorem ok_b0_p43_24 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_24 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_8_eq pc_b0_p43_9_eq ok_b0_p43_18 ok_b0_p43_23

private def t_b0_p43_25 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 19321173], [0, 0, 0, 17531398], [0, 0, 0, 15741622], [0, 0, 0, 13951847], [0, 0, 0, 12231912]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 17900050], [0, 0, 0, 16677609], [0, 0, 0, 15455168], [0, 0, 0, 14232728], [0, 0, 0, 13010287]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 18089288], [0, 0, 0, 16866847], [0, 0, 0, 15644406], [0, 0, 0, 14421966], [0, 0, 0, 13199525]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p43_25 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_8 spec_b0_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨73731, 2000000⟩, lamU := ⟨147462, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_26 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 26035326], [0, 0, 0, 24290547], [0, 0, 0, 22545768], [0, 0, 0, 20800990], [0, 0, 0, 19056211]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)))))

private theorem ok_b0_p43_26 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_9 spec_b0_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨73731, 2000000⟩, lamU := ⟨147462, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_27 : SlimCountTreeJ := .split 0 t_b0_p43_25 t_b0_p43_26

private theorem ok_b0_p43_27 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 2000000⟩, lamU := ⟨147462, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_27 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨73731, 2000000⟩, lamU := ⟨147462, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨73731, 2000000⟩, lamU := ⟨147462, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_8_eq pc_b0_p43_9_eq ok_b0_p43_25 ok_b0_p43_26

private def t_b0_p43_28 : SlimCountTreeJ := .split 1 t_b0_p43_24 t_b0_p43_27

private theorem ok_b0_p43_28 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 2000000⟩, lamU := ⟨147462, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_24 ok_b0_p43_27

private def t_b0_p43_29 : SlimCountTreeJ := .split 3 t_b0_p43_7 t_b0_p43_28

private theorem ok_b0_p43_29 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_7 ok_b0_p43_28

private def t_b0_p43_30 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23848726], [0, 0, 0, 22626286], [0, 0, 0, 21403845], [0, 0, 0, 20181404], [0, 0, 0, 18958964]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))

private theorem ok_b0_p43_30 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_31 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 27096798], [0, 0, 0, 25307023], [0, 0, 0, 23517247], [0, 0, 0, 21727472], [0, 0, 0, 19937696]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 27455095], [0, 0, 0, 25665320], [0, 0, 0, 23875545], [0, 0, 0, 22085769], [0, 0, 0, 20295994]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13443510], [0, 0, 0, 12221070], [0, 0, 0, 10998629], [0, 0, 0, 9776188], [0, 0, 0, 8573512]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13689668], [0, 0, 0, 12467227], [0, 0, 0, 11244786], [0, 0, 0, 10022346], [0, 0, 0, 8799905]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 26903290], [0, 0, 0, 25158512], [0, 0, 0, 23413733], [0, 0, 0, 21668954], [0, 0, 0, 19924176]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13404706], [0, 0, 0, 12212998], [0, 0, 0, 11021291], [0, 0, 0, 9829584], [0, 0, 0, 8653791]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13644159], [0, 0, 0, 12452451], [0, 0, 0, 11260744], [0, 0, 0, 10069037], [0, 0, 0, 8877330]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p43_31 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_32 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7169907], [0, 0, 0, 6543257], [0, 0, 0, 5916607], [0, 0, 0, 5289957], [0, 0, 0, 4765498]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 22718, 0], [0, 0, 206302, 0], [0, 0, 389885, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_b0_p43_32 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_32 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_33 : SlimCountTreeJ := .split 1 t_b0_p43_31 t_b0_p43_32

private theorem ok_b0_p43_33 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_33 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_31 ok_b0_p43_32

private def t_b0_p43_34 : SlimCountTreeJ := .split 3 t_b0_p43_30 t_b0_p43_33

private theorem ok_b0_p43_34 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_30 ok_b0_p43_33

private def t_b0_p43_35 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16617957], [0, 0, 0, 15746684], [0, 0, 0, 14875411], [0, 0, 0, 14004138], [0, 0, 0, 13132865]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16543678], [0, 0, 0, 15683041], [0, 0, 0, 14822403], [0, 0, 0, 13961766], [0, 0, 0, 13101129]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12162056], [0, 0, 0, 11529490], [0, 0, 0, 10896924], [0, 0, 0, 10264358], [0, 0, 0, 9631792]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23616742], [0, 0, 0, 22397825], [0, 0, 0, 21178907], [0, 0, 0, 19959989], [0, 0, 0, 18741071]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))

private theorem ok_b0_p43_35 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_36 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 18278440], [0, 0, 0, 17055999], [0, 0, 0, 15833558], [0, 0, 0, 14611117], [0, 0, 0, 13388677]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13039292], [0, 0, 0, 12176167], [0, 0, 0, 11313042], [0, 0, 0, 10449918], [0, 0, 0, 9586793]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13404974], [0, 0, 0, 12182533], [0, 0, 0, 10960092], [0, 0, 0, 9737652], [0, 0, 0, 9185834]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12942613], [0, 0, 0, 12101188], [0, 0, 0, 11259763], [0, 0, 0, 10418338], [0, 0, 0, 9576913]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13361555], [0, 0, 0, 12169848], [0, 0, 0, 10978141], [0, 0, 0, 9786433], [0, 0, 0, 9251818]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_b0_p43_36 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_36 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_37 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 23685803932871368⟩), (false, ⟨false, 21969802389686001⟩), (false, ⟨false, 21111801618093318⟩), (false, ⟨false, 21004551521644232⟩), (false, ⟨false, 20977738997531960⟩), (false, ⟨false, 20971035866503892⟩), (true, ⟨false, 36283103377888927⟩), (true, ⟨false, 34567101834703560⟩), (true, ⟨false, 33709101063110877⟩), (true, ⟨false, 33280100677314535⟩), (true, ⟨false, 33253288153202263⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13409517], [0, 0, 0, 11683267], [0, 0, 0, 9957018], [0, 0, 0, 8230768], [0, 0, 0, 6968707]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 8059259024625868⟩), (false, ⟨false, 4029629512312934⟩), (false, ⟨false, 3525925823273817⟩), (false, ⟨false, 3399999901014037⟩), (false, ⟨false, 3396064715943418⟩), (true, ⟨false, 41891895573234862⟩), (true, ⟨false, 39877080817078395⟩), (true, ⟨false, 38869673439000161⟩), (true, ⟨false, 38365969749961044⟩), (true, ⟨false, 38114117905441486⟩), (true, ⟨false, 37988191983181707⟩), (true, ⟨false, 37956710502616762⟩), (true, ⟨false, 37952775317546143⟩)], [(true, ⟨false, 37695266644487571⟩), (true, ⟨false, 37566512307958285⟩), (true, ⟨false, 37502135139693642⟩), (true, ⟨false, 37469946555561320⟩), (true, ⟨false, 37453852263495159⟩), (true, ⟨false, 37445805117462079⟩), (true, ⟨false, 37441781544445539⟩), (true, ⟨false, 37439769757937269⟩), (true, ⟨false, 37438763864683134⟩), (true, ⟨false, 37424677429854719⟩), (true, ⟨false, 37417634212440511⟩), (true, ⟨false, 37414112603733407⟩), (true, ⟨false, 37412351799379855⟩), (true, ⟨false, 37411471397203079⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18883553533161839⟩), (false, ⟨false, 14511118053816600⟩), (false, ⟨false, 12324900314143981⟩), (false, ⟨false, 12051623096684903⟩), (false, ⟨false, 11914984487955364⟩), (false, ⟨false, 11846665183590595⟩), (false, ⟨false, 11829585357499402⟩), (false, ⟨false, 11821045444453806⟩), (true, ⟨false, 30766386041848639⟩), (true, ⟨false, 26393950562503400⟩), (true, ⟨false, 24207732822830781⟩), (true, ⟨false, 23661178387912626⟩), (true, ⟨false, 23524539779183087⟩)], [(false, ⟨false, 11610750085706000⟩), (false, ⟨false, 11505602406332097⟩), (false, ⟨false, 11453028566645146⟩), (false, ⟨false, 11426741646801670⟩), (false, ⟨false, 11413598186879932⟩), (false, ⟨false, 11407026456919063⟩), (false, ⟨false, 11403740591938629⟩), (false, ⟨false, 11402097659448412⟩), (false, ⟨false, 11401276193203303⟩), (false, ⟨false, 11400865460080749⟩), (true, ⟨false, 23336661692179971⟩), (true, ⟨false, 23242722648678413⟩), (true, ⟨false, 23195753126927634⟩), (true, ⟨false, 23184010746489939⟩), (true, ⟨false, 23178139556271091⟩), (true, ⟨false, 23175203961161667⟩), (true, ⟨false, 23173736163606955⟩), (true, ⟨false, 23173002264829599⟩), (true, ⟨false, 23172635315440921⟩), (false, ⟨false, 11321979029730162⟩), (false, ⟨false, 11282535814554868⟩), (false, ⟨false, 11262814206967221⟩), (false, ⟨false, 11252953403173398⟩), (false, ⟨false, 11248023001276486⟩), (false, ⟨false, 11245557800328030⟩), (false, ⟨false, 11244325199853802⟩), (false, ⟨false, 11243708899616688⟩), (false, ⟨false, 11243400749498131⟩), (true, ⟨false, 23136662808182084⟩), (true, ⟨false, 23127669681367375⟩), (true, ⟨false, 23123173117960020⟩), (true, ⟨false, 23120924836256343⟩), (true, ⟨false, 23119800695404504⟩), (true, ⟨false, 23119238624978585⟩), (true, ⟨false, 23118957589765625⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 8308833475136617⟩), (false, ⟨false, 4154416737568308⟩), (false, ⟨false, 4024591214519298⟩), (false, ⟨false, 4016477119328734⟩), (false, ⟨false, 4012420071733452⟩), (true, ⟨false, 41341106099873861⟩), (true, ⟨false, 39263897731089706⟩), (true, ⟨false, 38225293546697629⟩), (true, ⟨false, 37965642500599609⟩), (true, ⟨false, 37933186119837356⟩), (true, ⟨false, 37916957929456230⟩), (true, ⟨false, 37912900881860948⟩)], [(true, ⟨false, 37607861615790716⟩), (true, ⟨false, 37455341982755600⟩), (true, ⟨false, 37417212074496821⟩), (true, ⟨false, 37398147120367431⟩), (true, ⟨false, 37388614643302736⟩), (true, ⟨false, 37383848404770389⟩), (true, ⟨false, 37381465285504215⟩)], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_b0_p43_37 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_38 : SlimCountTreeJ := .split 1 t_b0_p43_36 t_b0_p43_37

private theorem ok_b0_p43_38 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_36 ok_b0_p43_37

private def t_b0_p43_39 : SlimCountTreeJ := .split 3 t_b0_p43_35 t_b0_p43_38

private theorem ok_b0_p43_39 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_35 ok_b0_p43_38

private def t_b0_p43_40 : SlimCountTreeJ := .split 2 t_b0_p43_34 t_b0_p43_39

private theorem ok_b0_p43_40 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_40 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_34 ok_b0_p43_39

private def t_b0_p43_41 : SlimCountTreeJ := .split 1 t_b0_p43_29 t_b0_p43_40

private theorem ok_b0_p43_41 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_29 ok_b0_p43_40

private def t_b0_p43_42 : SlimCountTreeJ := .split 3 t_b0_p43_6 t_b0_p43_41

private theorem ok_b0_p43_42 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_42 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_6 ok_b0_p43_41

private def t_b0_p43_43 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p43_43 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_44 : SlimCountTreeJ := .split 1 t_b0_p43_42 t_b0_p43_43

private theorem ok_b0_p43_44 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨73731, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_42 ok_b0_p43_43

private def t_b0_p43_45 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5465758], [0, 0, 0, 6518238], [0, 0, 0, 7570718], [0, 0, 0, 8623197], [0, 0, 0, 9675677]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7788112], [0, 0, 0, 9271126], [0, 0, 0, 10754139], [0, 0, 0, 12237153], [0, 0, 0, 13720166]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p43_45 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_46 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5680203], [0, 0, 0, 7785163], [0, 0, 0, 9890123], [0, 0, 0, 11995082], [0, 0, 0, 14100042]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8040307], [0, 0, 0, 11006334], [0, 0, 0, 13972361], [0, 0, 0, 16938388], [0, 0, 0, 19904415]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p43_46 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 2000000⟩, lamU := ⟨147462, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_46 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_47 : SlimCountTreeJ := .split 1 t_b0_p43_45 t_b0_p43_46

private theorem ok_b0_p43_47 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 2000000⟩, lamU := ⟨147462, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_45 ok_b0_p43_46

private def t_b0_p43_48 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_b0_p43_48 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_48 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_49 : SlimCountTreeJ := .split 3 t_b0_p43_47 t_b0_p43_48

private theorem ok_b0_p43_49 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_49 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_47 ok_b0_p43_48

private def t_b0_p43_50 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8413848], [0, 0, 0, 9893545], [0, 0, 0, 11384169], [0, 0, 0, 12874793], [0, 0, 0, 14365417]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4439949], [0, 0, 0, 5184623], [0, 0, 0, 5948749], [0, 0, 0, 6712876], [0, 0, 0, 7477003]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5510316], [0, 0, 0, 6078419], [0, 0, 0, 6646521], [0, 0, 0, 7214624], [0, 0, 0, 7782726]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6148563], [0, 0, 0, 7161083], [0, 0, 0, 8208190], [0, 0, 0, 9255296], [0, 0, 0, 10302403]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5496495], [0, 0, 0, 6061697], [0, 0, 0, 6626899], [0, 0, 0, 7192101], [0, 0, 0, 7757303]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_b0_p43_50 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_50 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_51 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6409524], [0, 0, 0, 7296636], [0, 0, 0, 8349116], [0, 0, 0, 9401595], [0, 0, 0, 10454075]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 47393165470031164⟩), (false, ⟨false, 41122718012945349⟩), (false, ⟨false, 37987494284402442⟩), (false, ⟨false, 36419882420130988⟩), (false, ⟨false, 36223930937097056⟩), (false, ⟨false, 36174943066338573⟩), (false, ⟨false, 36150449130959331⟩), (true, ⟨false, 12540894914171629⟩), (true, ⟨false, 6270447457085814⟩), (true, ⟨false, 3135223728542907⟩), (true, ⟨false, 1567611864271453⟩), (true, ⟨false, 1175708898203589⟩), (true, ⟨false, 979757415169657⟩), (true, ⟨false, 881781673652691⟩), (true, ⟨false, 875658189807880⟩)], [(false, ⟨false, 35501359843409433⟩), (false, ⟨false, 35176815199634484⟩), (false, ⟨false, 35014542877747009⟩), (false, ⟨false, 34933406716803272⟩), (false, ⟨false, 34892838636331403⟩), (false, ⟨false, 34872554596095469⟩), (false, ⟨false, 34862412575977502⟩), (false, ⟨false, 34857341565918518⟩), (false, ⟨false, 34854806060889026⟩), (false, ⟨false, 34853538308374280⟩), (false, ⟨false, 34852904432116907⟩), (false, ⟨false, 34852587493988221⟩), (true, ⟨false, 437829094903940⟩), (true, ⟨false, 218914547451970⟩), (true, ⟨false, 109457273725985⟩), (true, ⟨false, 54728636862992⟩), (true, ⟨false, 27364318431496⟩), (true, ⟨false, 13682159215748⟩), (true, ⟨false, 6841079607874⟩), (true, ⟨false, 3420539803937⟩), (true, ⟨false, 1710269901968⟩), (true, ⟨false, 855134950984⟩), (true, ⟨false, 427567475492⟩), (true, ⟨false, 213783737746⟩), (false, ⟨false, 34852429024923878⟩), (false, ⟨false, 34852349790391706⟩), (false, ⟨false, 34852310173125620⟩), (false, ⟨false, 34852290364492577⟩), (false, ⟨false, 34852280460176056⟩), (false, ⟨false, 34852275508017795⟩), (false, ⟨false, 34852273031938665⟩), (false, ⟨false, 34852271793899100⟩), (false, ⟨false, 34852271174879317⟩), (false, ⟨false, 34852270865369426⟩), (false, ⟨false, 34852270710614480⟩), (false, ⟨false, 34852270633237007⟩), (true, ⟨false, 106891868873⟩), (true, ⟨false, 53445934436⟩), (true, ⟨false, 26722967218⟩), (true, ⟨false, 13361483609⟩), (true, ⟨false, 6680741804⟩), (true, ⟨false, 3340370902⟩), (true, ⟨false, 1670185451⟩), (true, ⟨false, 835092725⟩), (true, ⟨false, 417546362⟩), (true, ⟨false, 208773181⟩), (true, ⟨false, 104386590⟩), (true, ⟨false, 52193295⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7525224], [0, 0, 0, 8289351], [0, 0, 0, 9053477], [0, 0, 0, 9817604], [0, 0, 0, 10581731]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5679138], [0, 0, 0, 6247240], [0, 0, 0, 6815342], [0, 0, 0, 7383445], [0, 0, 0, 7951547]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35005885492936160⟩), (false, ⟨false, 29120366265087925⟩), (false, ⟨false, 26177606651163807⟩), (false, ⟨false, 25441916747682777⟩), (false, ⟨false, 25257994271812519⟩), (false, ⟨false, 25235003962328736⟩), (false, ⟨false, 25223508807586845⟩), (true, ⟨false, 24928174891266633⟩), (true, ⟨false, 19042655663418398⟩), (true, ⟨false, 16099896049494280⟩), (true, ⟨false, 15364206146013250⟩), (true, ⟨false, 14996361194272735⟩), (true, ⟨false, 14812438718402478⟩), (true, ⟨false, 14800943563660586⟩), (true, ⟨false, 14795195986289640⟩)], [(false, ⟨false, 24726343365000056⟩), (false, ⟨false, 24602052004353358⟩), (false, ⟨false, 24539906324030009⟩), (false, ⟨false, 24508833483868335⟩), (false, ⟨false, 24493297063787498⟩), (false, ⟨false, 24485528853747079⟩), (false, ⟨false, 24481644748726870⟩), (false, ⟨false, 24479702696216765⟩), (false, ⟨false, 24478731669961713⟩), (false, ⟨false, 24478246156834187⟩), (true, ⟨false, 14385681098609770⟩), (true, ⟨false, 14334491737649786⟩), (true, ⟨false, 14321694397409790⟩), (true, ⟨false, 14315295727289792⟩), (true, ⟨false, 14312096392229793⟩), (true, ⟨false, 14310496724699793⟩), (true, ⟨false, 14309696890934793⟩), (true, ⟨false, 14309296974052293⟩), (false, ⟨false, 24400533711859530⟩), (false, ⟨false, 24381105600615866⟩), (false, ⟨false, 24371391544994034⟩), (false, ⟨false, 24366534517183118⟩), (false, ⟨false, 24364106003277660⟩), (false, ⟨false, 24362891746324931⟩), (false, ⟨false, 24362284617848566⟩), (false, ⟨false, 24361981053610384⟩), (true, ⟨false, 14273291957224726⟩), (true, ⟨false, 14264290703017834⟩), (true, ⟨false, 14262040389466111⟩), (true, ⟨false, 14261759100272145⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 38026047454798235⟩), (false, ⟨false, 34328247350408598⟩), (false, ⟨false, 32479347298213780⟩), (false, ⟨false, 31554897272116371⟩), (false, ⟨false, 31497119145485282⟩), (false, ⟨false, 31468230082169738⟩), (false, ⟨false, 31453785550511966⟩), (false, ⟨false, 31446563284683080⟩), (true, ⟨false, 27948336853128708⟩), (true, ⟨false, 20552736644349435⟩), (true, ⟨false, 20321624137825082⟩), (true, ⟨false, 20206067884562906⟩), (true, ⟨false, 20148289757931818⟩), (true, ⟨false, 20141067492102932⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))

private theorem ok_b0_p43_51 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_8 spec_b0_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_52 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 45063494718296572⟩), (false, ⟨false, 41401632969575951⟩), (false, ⟨false, 39570702095215641⟩), (false, ⟨false, 39112969376625563⟩), (false, ⟨false, 38884103017330524⟩), (false, ⟨false, 38769669837683005⟩), (true, ⟨false, 14647446994882481⟩), (true, ⟨false, 7323723497441240⟩), (true, ⟨false, 6408258060261085⟩), (true, ⟨false, 6179391700966046⟩), (true, ⟨false, 6150783406054166⟩)], [(false, ⟨false, 38247568455541197⟩), (false, ⟨false, 37986517764470293⟩), (false, ⟨false, 37855992418934841⟩), (false, ⟨false, 37823361082550978⟩), (false, ⟨false, 37807045414359046⟩), (false, ⟨false, 37798887580263080⟩), (false, ⟨false, 37796848121739088⟩), (false, ⟨false, 37795046168516840⟩)], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35267604420988950⟩), (false, ⟨false, 29462265214044400⟩), (false, ⟨false, 26559595610572125⟩), (false, ⟨false, 25108260808835987⟩), (false, ⟨false, 24926843958618969⟩), (false, ⟨false, 24836135533510460⟩), (false, ⟨false, 24830466256941178⟩), (true, ⟨false, 24456562212398029⟩), (true, ⟨false, 18651223005453479⟩), (true, ⟨false, 15748553401981204⟩), (true, ⟨false, 14297218600245066⟩), (true, ⟨false, 13934384899811031⟩), (true, ⟨false, 13843676474702522⟩), (true, ⟨false, 13832337921563958⟩), (true, ⟨false, 13826668644994676⟩)], [(false, ⟨false, 24243696132020514⟩), (false, ⟨false, 24097003600790348⟩), (false, ⟨false, 24023657335175265⟩), (false, ⟨false, 23986984202367723⟩), (false, ⟨false, 23968647635963952⟩), (false, ⟨false, 23959479352762067⟩), (false, ⟨false, 23954895211161124⟩), (false, ⟨false, 23952603140360653⟩), (false, ⟨false, 23951457104960417⟩), (false, ⟨false, 23950884087260299⟩), (false, ⟨false, 23950597578410240⟩), (true, ⟨false, 13336276221751802⟩), (true, ⟨false, 13091080010130365⟩), (true, ⟨false, 12968481904319647⟩), (true, ⟨false, 12937832377866967⟩), (true, ⟨false, 12934001187060382⟩), (true, ⟨false, 12932085591657089⟩), (true, ⟨false, 12931127793955443⟩), (true, ⟨false, 12930648895104620⟩), (true, ⟨false, 12930409445679208⟩), (false, ⟨false, 23803761792755045⟩), (false, ⟨false, 23730343899927447⟩), (false, ⟨false, 23693634953513648⟩), (false, ⟨false, 23675280480306749⟩), (false, ⟨false, 23666103243703299⟩), (false, ⟨false, 23661514625401574⟩), (false, ⟨false, 23659220316250712⟩), (false, ⟨false, 23658073161675281⟩), (false, ⟨false, 23657499584387565⟩), (false, ⟨false, 23657212795743707⟩), (false, ⟨false, 23657069401421778⟩), (false, ⟨false, 23656997704260814⟩), (true, ⟨false, 12888146622094068⟩), (true, ⟨false, 12867015210301498⟩), (true, ⟨false, 12856449504405213⟩), (true, ⟨false, 12851166651457071⟩), (true, ⟨false, 12848525224983000⟩), (true, ⟨false, 12847204511745964⟩), (true, ⟨false, 12846544155127446⟩), (true, ⟨false, 12846213976818187⟩), (true, ⟨false, 12846048887663558⟩), (true, ⟨false, 12845966343086243⟩), (true, ⟨false, 12845925070797586⟩), (true, ⟨false, 12845904434653257⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p43_52 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_9 spec_b0_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_52 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_53 : SlimCountTreeJ := .split 0 t_b0_p43_51 t_b0_p43_52

private theorem ok_b0_p43_53 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_53 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_8_eq pc_b0_p43_9_eq ok_b0_p43_51 ok_b0_p43_52

private def t_b0_p43_54 : SlimCountTreeJ := .split 1 t_b0_p43_50 t_b0_p43_53

private theorem ok_b0_p43_54 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_54 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_50 ok_b0_p43_53

private def t_b0_p43_55 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4593280], [0, 0, 0, 5259302], [0, 0, 0, 5925325], [0, 0, 0, 6591347], [0, 0, 0, 7257370]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 3645082], [0, 0, 0, 4167686], [0, 0, 0, 4690290], [0, 0, 0, 5212895], [0, 0, 0, 5735499]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4558881], [0, 0, 0, 5221503], [0, 0, 0, 5884126], [0, 0, 0, 6546748], [0, 0, 0, 7209370]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5967183], [0, 0, 0, 6824973], [0, 0, 0, 7682763], [0, 0, 0, 8540552], [0, 0, 0, 9398342]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))))

private theorem ok_b0_p43_55 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_55 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_56 : SlimCountTreeJ := .split 3 t_b0_p43_54 t_b0_p43_55

private theorem ok_b0_p43_56 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_54 ok_b0_p43_55

private def t_b0_p43_57 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6193092], [0, 0, 0, 7245571], [0, 0, 0, 8298051], [0, 0, 0, 9350531], [0, 0, 0, 10403011]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7487500], [0, 0, 0, 8251626], [0, 0, 0, 9015753], [0, 0, 0, 9779880], [0, 0, 0, 10544007]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3288944], [0, 0, 0, 4419348], [0, 0, 0, 5549752], [0, 0, 0, 6680156], [0, 0, 0, 7810560]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6611269], [0, 0, 0, 7663749], [0, 0, 0, 8716229], [0, 0, 0, 9768709], [0, 0, 0, 10821189]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5793386], [0, 0, 0, 6361489], [0, 0, 0, 6929591], [0, 0, 0, 7497694], [0, 0, 0, 8065796]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7764846], [0, 0, 0, 8525072], [0, 0, 0, 9285297], [0, 0, 0, 10045523], [0, 0, 0, 10805748]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p43_57 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_57 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_58 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.slim (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 41429486883930969⟩), (false, ⟨false, 36214352832354368⟩), (false, ⟨false, 33606785806566067⟩), (false, ⟨false, 33443812867454298⟩), (false, ⟨false, 33362326397898413⟩), (false, ⟨false, 33321583163120471⟩), (false, ⟨false, 33301211545731500⟩), (true, ⟨false, 53312319392617769⟩), (true, ⟨false, 48097185341041168⟩), (true, ⟨false, 45489618315252867⟩), (true, ⟨false, 45163672437029329⟩), (true, ⟨false, 45153486628334843⟩)], [], (.normalized 17 (.active ⟨[0, 0, 0, 3740127], [0, 0, 0, 4000095], [0, 0, 0, 4260063], [0, 0, 0, 4520031], [0, 0, 0, 4779999]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_b0_p43_58 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_58 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_59 : SlimCountTreeJ := .split 3 t_b0_p43_57 t_b0_p43_58

private theorem ok_b0_p43_59 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_57 ok_b0_p43_58

private def t_b0_p43_60 : SlimCountTreeJ := .split 2 t_b0_p43_56 t_b0_p43_59

private theorem ok_b0_p43_60 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_60 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_56 ok_b0_p43_59

private def t_b0_p43_61 : SlimCountTreeJ := .split 1 t_b0_p43_49 t_b0_p43_60

private theorem ok_b0_p43_61 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_49 ok_b0_p43_60

private def t_b0_p43_62 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p43_62 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_63 : SlimCountTreeJ := .split 3 t_b0_p43_61 t_b0_p43_62

private theorem ok_b0_p43_63 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_63 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_61 ok_b0_p43_62

private def t_b0_p43_64 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 51963380180656052⟩), (false, ⟨false, 45689530223224389⟩), (false, ⟨false, 42552605244508558⟩), (false, ⟨false, 40984142755150642⟩), (false, ⟨false, 40592027132811163⟩), (false, ⟨false, 40493998227226293⟩), (false, ⟨false, 40444983774433858⟩), (false, ⟨false, 40432730161235749⟩), (false, ⟨false, 40426603354636694⟩), (true, ⟨false, 12547699914863325⟩), (true, ⟨false, 6273849957431662⟩), (true, ⟨false, 3136924978715831⟩), (true, ⟨false, 1568462489357915⟩), (true, ⟨false, 784231244678957⟩), (true, ⟨false, 686202339094087⟩), (true, ⟨false, 673948725895978⟩), (true, ⟨false, 667821919296923⟩)], [(false, ⟨false, 39921141810214710⟩), (false, ⟨false, 39668411038003718⟩), (false, ⟨false, 39542045651898222⟩), (false, ⟨false, 39478862958845474⟩), (false, ⟨false, 39447271612319100⟩), (false, ⟨false, 39431475939055913⟩), (false, ⟨false, 39423578102424320⟩), (false, ⟨false, 39419629184108523⟩), (false, ⟨false, 39417654724950625⟩), (false, ⟨false, 39416667495371676⟩), (false, ⟨false, 39416173880582201⟩), (false, ⟨false, 39415927073187464⟩), (true, ⟨false, 333910959648461⟩), (true, ⟨false, 166955479824230⟩), (true, ⟨false, 83477739912115⟩), (true, ⟨false, 41738869956057⟩), (true, ⟨false, 20869434978028⟩), (true, ⟨false, 10434717489014⟩), (true, ⟨false, 5217358744507⟩), (true, ⟨false, 2608679372253⟩), (true, ⟨false, 1304339686126⟩), (true, ⟨false, 652169843063⟩), (true, ⟨false, 326084921531⟩), (true, ⟨false, 163042460765⟩), (false, ⟨false, 39415803669490095⟩), (false, ⟨false, 39415741967641411⟩), (false, ⟨false, 39415711116717069⟩), (false, ⟨false, 39415695691254898⟩), (false, ⟨false, 39415687978523812⟩), (false, ⟨false, 39415684122158269⟩), (false, ⟨false, 39415682193975498⟩), (false, ⟨false, 39415681229884112⟩), (false, ⟨false, 39415680747838419⟩), (false, ⟨false, 39415680506815573⟩), (false, ⟨false, 39415680386304150⟩), (false, ⟨false, 39415680326048438⟩), (true, ⟨false, 81521230382⟩), (true, ⟨false, 40760615191⟩), (true, ⟨false, 20380307595⟩), (true, ⟨false, 10190153797⟩), (true, ⟨false, 5095076898⟩), (true, ⟨false, 2547538449⟩), (true, ⟨false, 1273769224⟩), (true, ⟨false, 636884612⟩), (true, ⟨false, 318442306⟩), (true, ⟨false, 159221153⟩), (true, ⟨false, 79610576⟩), (true, ⟨false, 39805288⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p43_64 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_64 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_65 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 51963380180656052⟩), (false, ⟨false, 45689530223224389⟩), (false, ⟨false, 42552605244508558⟩), (false, ⟨false, 40984142755150642⟩), (false, ⟨false, 40592027132811163⟩), (false, ⟨false, 40493998227226293⟩), (false, ⟨false, 40444983774433858⟩), (false, ⟨false, 40432730161235749⟩), (false, ⟨false, 40426603354636694⟩), (true, ⟨false, 12547699914863325⟩), (true, ⟨false, 6273849957431662⟩), (true, ⟨false, 3136924978715831⟩), (true, ⟨false, 1568462489357915⟩), (true, ⟨false, 784231244678957⟩), (true, ⟨false, 686202339094087⟩), (true, ⟨false, 673948725895978⟩), (true, ⟨false, 667821919296923⟩)], [(false, ⟨false, 39921141810214710⟩), (false, ⟨false, 39668411038003718⟩), (false, ⟨false, 39542045651898222⟩), (false, ⟨false, 39478862958845474⟩), (false, ⟨false, 39447271612319100⟩), (false, ⟨false, 39431475939055913⟩), (false, ⟨false, 39423578102424320⟩), (false, ⟨false, 39419629184108523⟩), (false, ⟨false, 39417654724950625⟩), (false, ⟨false, 39416667495371676⟩), (false, ⟨false, 39416173880582201⟩), (false, ⟨false, 39415927073187464⟩), (true, ⟨false, 333910959648461⟩), (true, ⟨false, 166955479824230⟩), (true, ⟨false, 83477739912115⟩), (true, ⟨false, 41738869956057⟩), (true, ⟨false, 20869434978028⟩), (true, ⟨false, 10434717489014⟩), (true, ⟨false, 5217358744507⟩), (true, ⟨false, 2608679372253⟩), (true, ⟨false, 1304339686126⟩), (true, ⟨false, 652169843063⟩), (true, ⟨false, 326084921531⟩), (true, ⟨false, 163042460765⟩), (false, ⟨false, 39415803669490095⟩), (false, ⟨false, 39415741967641411⟩), (false, ⟨false, 39415711116717069⟩), (false, ⟨false, 39415695691254898⟩), (false, ⟨false, 39415687978523812⟩), (false, ⟨false, 39415684122158269⟩), (false, ⟨false, 39415682193975498⟩), (false, ⟨false, 39415681229884112⟩), (false, ⟨false, 39415680747838419⟩), (false, ⟨false, 39415680506815573⟩), (false, ⟨false, 39415680386304150⟩), (false, ⟨false, 39415680326048438⟩), (true, ⟨false, 81521230382⟩), (true, ⟨false, 40760615191⟩), (true, ⟨false, 20380307595⟩), (true, ⟨false, 10190153797⟩), (true, ⟨false, 5095076898⟩), (true, ⟨false, 2547538449⟩), (true, ⟨false, 1273769224⟩), (true, ⟨false, 636884612⟩), (true, ⟨false, 318442306⟩), (true, ⟨false, 159221153⟩), (true, ⟨false, 79610576⟩), (true, ⟨false, 39805288⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p43_65 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_65 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_66 : SlimCountTreeJ := .split 3 t_b0_p43_64 t_b0_p43_65

private theorem ok_b0_p43_66 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_66 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_64 ok_b0_p43_65

private def t_b0_p43_67 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p43_67 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_67 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_68 : SlimCountTreeJ := .split 2 t_b0_p43_66 t_b0_p43_67

private theorem ok_b0_p43_68 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_68 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_66 ok_b0_p43_67

private def t_b0_p43_69 : SlimCountTreeJ := .split 1 t_b0_p43_63 t_b0_p43_68

private theorem ok_b0_p43_69 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨73731, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_69 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_63 ok_b0_p43_68

private def t_b0_p43_70 : SlimCountTreeJ := .split 3 t_b0_p43_44 t_b0_p43_69

private theorem ok_b0_p43_70 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      spec_b0_p43.rootBoxShift t_b0_p43_70 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨73731, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨73731, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_44 ok_b0_p43_69

private def t_b0_p43_71 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p43_71 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_71 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_72 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 57290411069994944⟩), (false, ⟨false, 51121570083152908⟩), (false, ⟨false, 49579359836442399⟩), (false, ⟨false, 48808254713087144⟩), (true, ⟨false, 48023803462631296⟩), (true, ⟨false, 41854962475789260⟩), (true, ⟨false, 38770541982368242⟩), (true, ⟨false, 37228331735657733⟩), (true, ⟨false, 36842779173980105⟩), (true, ⟨false, 36794585103770401⟩), (true, ⟨false, 36770488068665549⟩), (true, ⟨false, 36758439551113123⟩)], [], .fast⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p43_72 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_72 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_73 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p43_73 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_73 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_74 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 20983095], [0, 0, 0, 20217064], [0, 0, 0, 19451034], [0, 0, 0, 18685004], [0, 0, 0, 17918973]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 21000847], [0, 0, 0, 20237725], [0, 0, 0, 19474603], [0, 0, 0, 18711481], [0, 0, 0, 17948359]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))))

private theorem ok_b0_p43_74 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_74 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_75 : SlimCountTreeJ := .split 1 t_b0_p43_73 t_b0_p43_74

private theorem ok_b0_p43_75 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_75 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_73 ok_b0_p43_74

private def t_b0_p43_76 : SlimCountTreeJ := .split 3 t_b0_p43_72 t_b0_p43_75

private theorem ok_b0_p43_76 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_76 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_72 ok_b0_p43_75

private def t_b0_p43_77 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 46052267561486185⟩), (false, ⟨false, 40036521565803227⟩), (false, ⟨false, 39284553316342857⟩), (false, ⟨false, 38908569191612672⟩), (false, ⟨false, 38814573160430125⟩), (false, ⟨false, 38767575144838852⟩), (false, ⟨false, 38744076137043215⟩), (true, ⟨false, 58649567006503744⟩), (true, ⟨false, 52633821010820786⟩), (true, ⟨false, 51881852761360416⟩), (true, ⟨false, 51505868636630231⟩), (true, ⟨false, 51411872605447684⟩)], [], .fast⟩, [], [6], 5, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_b0_p43_77 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_77 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_78 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p43_78 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_78 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_79 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward))) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25741040111483233⟩), (false, ⟨false, 22262895834499905⟩), (false, ⟨false, 21393359765254073⟩), (false, ⟨false, 21284667756598344⟩), (false, ⟨false, 21230321752270479⟩), (false, ⟨false, 21203148750106547⟩), (false, ⟨false, 21189562249024581⟩), (false, ⟨false, 21182768998483598⟩), (true, ⟨false, 39604344704951167⟩), (true, ⟨false, 36126200427967839⟩), (true, ⟨false, 35256664358722007⟩), (true, ⟨false, 34821896324099091⟩), (true, ⟨false, 34713204315443362⟩)], [], .fast⟩, [], [4], 2, true⟩)))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward))))

private theorem ok_b0_p43_79 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_79 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_80 : SlimCountTreeJ := .split 1 t_b0_p43_78 t_b0_p43_79

private theorem ok_b0_p43_80 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_80 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_78 ok_b0_p43_79

private def t_b0_p43_81 : SlimCountTreeJ := .split 3 t_b0_p43_77 t_b0_p43_80

private theorem ok_b0_p43_81 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_81 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_77 ok_b0_p43_80

private def t_b0_p43_82 : SlimCountTreeJ := .split 2 t_b0_p43_76 t_b0_p43_81

private theorem ok_b0_p43_82 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_82 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_76 ok_b0_p43_81

private def t_b0_p43_83 : SlimCountTreeJ := .split 1 t_b0_p43_71 t_b0_p43_82

private theorem ok_b0_p43_83 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_83 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_71 ok_b0_p43_82

private def t_b0_p43_84 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 27518462], [0, 0, 0, 26024124], [0, 0, 0, 24529787], [0, 0, 0, 23035450], [0, 0, 0, 21541112]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19480786], [0, 0, 0, 18429690], [0, 0, 0, 17378594], [0, 0, 0, 16327498], [0, 0, 0, 15276402]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))))

private theorem ok_b0_p43_84 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_84 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_85 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 21161068], [0, 0, 0, 19672404], [0, 0, 0, 18183741], [0, 0, 0, 16695077], [0, 0, 0, 15206413]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 14989135], [0, 0, 0, 13500471], [0, 0, 0, 12011807], [0, 0, 0, 10523144], [0, 0, 0, 9034480]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p43_85 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_85 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_86 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10981151], [0, 0, 0, 9449091], [0, 0, 0, 7917030], [0, 0, 0, 6384969], [0, 0, 0, 4852909]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 21612148], [0, 0, 0, 18634820], [0, 0, 0, 15657493], [0, 0, 0, 12680165], [0, 0, 0, 9702837]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p43_86 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 2000000⟩, lamU := ⟨147462, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_86 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_87 : SlimCountTreeJ := .split 1 t_b0_p43_85 t_b0_p43_86

private theorem ok_b0_p43_87 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_87 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨73731, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 2000000⟩, lamU := ⟨147462, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_85 ok_b0_p43_86

private def t_b0_p43_88 : SlimCountTreeJ := .split 3 t_b0_p43_84 t_b0_p43_87

private theorem ok_b0_p43_88 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_88 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_84 ok_b0_p43_87

private def t_b0_p43_89 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19863158], [0, 0, 0, 18808056], [0, 0, 0, 17752954], [0, 0, 0, 16697852], [0, 0, 0, 15642750]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 81390050412441292⟩), (false, ⟨false, 80785409678369343⟩), (false, ⟨false, 80709829586610349⟩), (false, ⟨false, 80672039540730852⟩), (false, ⟨false, 80653144517791104⟩), (true, ⟨false, 67719762216058232⟩), (true, ⟨false, 62882636343482644⟩), (true, ⟨false, 61673354875338747⟩), (true, ⟨false, 61597774783579753⟩), (true, ⟨false, 61559984737700256⟩), (true, ⟨false, 61541089714760507⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 20128526], [0, 0, 0, 19077430], [0, 0, 0, 18026333], [0, 0, 0, 16975237], [0, 0, 0, 15924141]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17797892], [0, 0, 0, 16265831], [0, 0, 0, 14733771], [0, 0, 0, 13201710], [0, 0, 0, 11669649]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53013671881941683⟩), (false, ⟨false, 47557620759775190⟩), (false, ⟨false, 44829595198691944⟩), (false, ⟨false, 44147588808421132⟩), (false, ⟨false, 43806585613285726⟩), (false, ⟨false, 43636084015718023⟩), (false, ⟨false, 43593458616326097⟩), (false, ⟨false, 43572145916630134⟩), (false, ⟨false, 43561489566782153⟩), (true, ⟨false, 32834962030245050⟩), (true, ⟨false, 32152955639974238⟩), (true, ⟨false, 31982454042406535⟩), (true, ⟨false, 31939828643014609⟩), (true, ⟨false, 31918515943318646⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18051827], [0, 0, 0, 16525583], [0, 0, 0, 14999339], [0, 0, 0, 13473095], [0, 0, 0, 11946851]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p43_89 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_89 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_90 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15657080], [0, 0, 0, 13546876], [0, 0, 0, 11436672], [0, 0, 0, 9326468], [0, 0, 0, 7216265]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11393435], [0, 0, 0, 9867191], [0, 0, 0, 8340947], [0, 0, 0, 6814703], [0, 0, 0, 5288459]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16085899], [0, 0, 0, 13987823], [0, 0, 0, 11889747], [0, 0, 0, 9791671], [0, 0, 0, 7693595]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))

private theorem ok_b0_p43_90 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_90 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_91 : SlimCountTreeJ := .split 3 t_b0_p43_89 t_b0_p43_90

private theorem ok_b0_p43_91 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_91 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_89 ok_b0_p43_90

private def t_b0_p43_92 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19616669], [0, 0, 0, 18561567], [0, 0, 0, 17506465], [0, 0, 0, 16451363], [0, 0, 0, 15396261]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14364154], [0, 0, 0, 13598124], [0, 0, 0, 12832094], [0, 0, 0, 12066063], [0, 0, 0, 11300033]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_b0_p43_92 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_8 spec_b0_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_92 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_93 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19648213], [0, 0, 0, 18597117], [0, 0, 0, 17546021], [0, 0, 0, 16494925], [0, 0, 0, 15443829]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14386549], [0, 0, 0, 13623427], [0, 0, 0, 12860305], [0, 0, 0, 12097183], [0, 0, 0, 11334061]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p43_93 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_9 spec_b0_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_93 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_94 : SlimCountTreeJ := .split 0 t_b0_p43_92 t_b0_p43_93

private theorem ok_b0_p43_94 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_94 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_8_eq pc_b0_p43_9_eq ok_b0_p43_92 ok_b0_p43_93

private def t_b0_p43_95 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17656583], [0, 0, 0, 16890553], [0, 0, 0, 16124522], [0, 0, 0, 15358492], [0, 0, 0, 14592462]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14627911], [0, 0, 0, 13861881], [0, 0, 0, 13095851], [0, 0, 0, 12329820], [0, 0, 0, 11563790]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17550137], [0, 0, 0, 16784107], [0, 0, 0, 16018077], [0, 0, 0, 15252046], [0, 0, 0, 14486016]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 10796656], [0, 0, 0, 10227138], [0, 0, 0, 9657620], [0, 0, 0, 9088103], [0, 0, 0, 8518585]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17668520], [0, 0, 0, 16905398], [0, 0, 0, 16142276], [0, 0, 0, 15379154], [0, 0, 0, 14616032]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13238972], [0, 0, 0, 12671617], [0, 0, 0, 12104261], [0, 0, 0, 11536906], [0, 0, 0, 10969550]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 42220933082139530⟩), (false, ⟨false, 36873891330861502⟩), (false, ⟨false, 35537130893041995⟩), (false, ⟨false, 34868750674132241⟩), (false, ⟨false, 34534560564677364⟩), (false, ⟨false, 34367465509949926⟩), (false, ⟨false, 34283917982586207⟩), (false, ⟨false, 34242144218904347⟩), (false, ⟨false, 34221257337063417⟩), (false, ⟨false, 34210813896142952⟩), (true, ⟨false, 54103765590826330⟩), (true, ⟨false, 48756723839548302⟩), (true, ⟨false, 47419963401728795⟩), (true, ⟨false, 46751583182819041⟩), (true, ⟨false, 46417393073364164⟩), (true, ⟨false, 46250298018636726⟩), (true, ⟨false, 46166750491273007⟩), (true, ⟨false, 46124976727591147⟩), (true, ⟨false, 46104089845750217⟩), (true, ⟨false, 46093646404829752⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11039893], [0, 0, 0, 10472538], [0, 0, 0, 9905182], [0, 0, 0, 9337827], [0, 0, 0, 8770471]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13055674], [0, 0, 0, 12488319], [0, 0, 0, 11920963], [0, 0, 0, 11353608], [0, 0, 0, 10786252]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 8205122], [0, 0, 0, 7774593], [0, 0, 0, 7344065], [0, 0, 0, 6913536], [0, 0, 0, 6483007]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p43_95 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_95 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_96 : SlimCountTreeJ := .split 1 t_b0_p43_94 t_b0_p43_95

private theorem ok_b0_p43_96 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_96 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨147462, 2000000⟩, lamU := ⟨221193, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨221193, 2000000⟩, lamU := ⟨294924, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_94 ok_b0_p43_95

private def t_b0_p43_97 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11224711], [0, 0, 0, 9692650], [0, 0, 0, 8160589], [0, 0, 0, 6628529], [0, 0, 0, 5096468]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11248661], [0, 0, 0, 9722417], [0, 0, 0, 8196173], [0, 0, 0, 6669929], [0, 0, 0, 5143685]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 0 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 8525985], [0, 0, 0, 7386950], [0, 0, 0, 6247914], [0, 0, 0, 5108879], [0, 0, 0, 3969843]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p43_97 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_97 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_98 : SlimCountTreeJ := .split 3 t_b0_p43_96 t_b0_p43_97

private theorem ok_b0_p43_98 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_98 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_96 ok_b0_p43_97

private def t_b0_p43_99 : SlimCountTreeJ := .split 2 t_b0_p43_91 t_b0_p43_98

private theorem ok_b0_p43_99 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_99 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_91 ok_b0_p43_98

private def t_b0_p43_100 : SlimCountTreeJ := .split 1 t_b0_p43_88 t_b0_p43_99

private theorem ok_b0_p43_100 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_100 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨73731, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 1000000⟩, lamU := ⟨147462, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_88 ok_b0_p43_99

private def t_b0_p43_101 : SlimCountTreeJ := .split 3 t_b0_p43_83 t_b0_p43_100

private theorem ok_b0_p43_101 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_101 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_83 ok_b0_p43_100

private def t_b0_p43_102 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 51963380180656052⟩), (false, ⟨false, 45689530223224389⟩), (false, ⟨false, 42552605244508558⟩), (false, ⟨false, 40984142755150642⟩), (false, ⟨false, 40592027132811163⟩), (false, ⟨false, 40493998227226293⟩), (false, ⟨false, 40444983774433858⟩), (false, ⟨false, 40432730161235749⟩), (false, ⟨false, 40426603354636694⟩), (true, ⟨false, 12547699914863325⟩), (true, ⟨false, 6273849957431662⟩), (true, ⟨false, 3136924978715831⟩), (true, ⟨false, 1568462489357915⟩), (true, ⟨false, 784231244678957⟩), (true, ⟨false, 686202339094087⟩), (true, ⟨false, 673948725895978⟩), (true, ⟨false, 667821919296923⟩)], [(false, ⟨false, 39921141810214710⟩), (false, ⟨false, 39668411038003718⟩), (false, ⟨false, 39542045651898222⟩), (false, ⟨false, 39478862958845474⟩), (false, ⟨false, 39447271612319100⟩), (false, ⟨false, 39431475939055913⟩), (false, ⟨false, 39423578102424320⟩), (false, ⟨false, 39419629184108523⟩), (false, ⟨false, 39417654724950625⟩), (false, ⟨false, 39416667495371676⟩), (false, ⟨false, 39416173880582201⟩), (false, ⟨false, 39415927073187464⟩), (true, ⟨false, 333910959648461⟩), (true, ⟨false, 166955479824230⟩), (true, ⟨false, 83477739912115⟩), (true, ⟨false, 41738869956057⟩), (true, ⟨false, 20869434978028⟩), (true, ⟨false, 10434717489014⟩), (true, ⟨false, 5217358744507⟩), (true, ⟨false, 2608679372253⟩), (true, ⟨false, 1304339686126⟩), (true, ⟨false, 652169843063⟩), (true, ⟨false, 326084921531⟩), (true, ⟨false, 163042460765⟩), (false, ⟨false, 39415803669490095⟩), (false, ⟨false, 39415741967641411⟩), (false, ⟨false, 39415711116717069⟩), (false, ⟨false, 39415695691254898⟩), (false, ⟨false, 39415687978523812⟩), (false, ⟨false, 39415684122158269⟩), (false, ⟨false, 39415682193975498⟩), (false, ⟨false, 39415681229884112⟩), (false, ⟨false, 39415680747838419⟩), (false, ⟨false, 39415680506815573⟩), (false, ⟨false, 39415680386304150⟩), (false, ⟨false, 39415680326048438⟩), (true, ⟨false, 81521230382⟩), (true, ⟨false, 40760615191⟩), (true, ⟨false, 20380307595⟩), (true, ⟨false, 10190153797⟩), (true, ⟨false, 5095076898⟩), (true, ⟨false, 2547538449⟩), (true, ⟨false, 1273769224⟩), (true, ⟨false, 636884612⟩), (true, ⟨false, 318442306⟩), (true, ⟨false, 159221153⟩), (true, ⟨false, 79610576⟩), (true, ⟨false, 39805288⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p43_102 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_102 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_103 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11990025], [0, 0, 0, 10457964], [0, 0, 0, 8925904], [0, 0, 0, 7393843], [0, 0, 0, 5861782]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 8920230], [0, 0, 0, 7785519], [0, 0, 0, 6650808], [0, 0, 0, 5516097], [0, 0, 0, 4381386]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p43_103 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_103 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_104 : SlimCountTreeJ := .split 3 t_b0_p43_102 t_b0_p43_103

private theorem ok_b0_p43_104 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_104 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_102 ok_b0_p43_103

private def t_b0_p43_105 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p43_105 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_105 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_106 : SlimCountTreeJ := .split 2 t_b0_p43_104 t_b0_p43_105

private theorem ok_b0_p43_106 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_106 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_104 ok_b0_p43_105

private def t_b0_p43_107 : SlimCountTreeJ := .split 1 t_b0_p43_101 t_b0_p43_106

private theorem ok_b0_p43_107 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨73731, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_107 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_101 ok_b0_p43_106

private def t_b0_p43_108 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4184924], [0, 0, 0, 4041361], [0, 0, 0, 5058597], [0, 0, 0, 6075833], [0, 0, 0, 7093069]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p43_108 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_108 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_109 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_b0_p43_109 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_109 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_110 : SlimCountTreeJ := .split 1 t_b0_p43_108 t_b0_p43_109

private theorem ok_b0_p43_110 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨73731, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ } t_b0_p43_110 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨73731, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨73731, 500000⟩, lamU := ⟨147462, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_108 ok_b0_p43_109

private def t_b0_p43_111 : SlimCountTreeJ := .split 3 t_b0_p43_107 t_b0_p43_110

private theorem ok_b0_p43_111 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      spec_b0_p43.rootBoxShift t_b0_p43_111 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨73731, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨73731, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111909, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_107 ok_b0_p43_110

private def t_b0_p43_112 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p43_112 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 7
      spec_b0_p43.rootBoxShift t_b0_p43_112 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_113 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_113 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 8
      spec_b0_p43.rootBoxShift t_b0_p43_113 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_114 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_114 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 9
      spec_b0_p43.rootBoxShift t_b0_p43_114 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_115 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_115 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 10
      spec_b0_p43.rootBoxShift t_b0_p43_115 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_116 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_116 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 11
      spec_b0_p43.rootBoxShift t_b0_p43_116 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_117 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_117 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 12
      spec_b0_p43.rootBoxShift t_b0_p43_117 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_118 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_118 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 13
      spec_b0_p43.rootBoxShift t_b0_p43_118 = true := by
  prawitz_kernel_rfl

private def roots_b0_p43 : List SlimCountTreeJ :=
  [t_b0_p43_1, t_b0_p43_2, t_b0_p43_3, t_b0_p43_4, t_b0_p43_5, t_b0_p43_70, t_b0_p43_111, t_b0_p43_112, t_b0_p43_113, t_b0_p43_114, t_b0_p43_115, t_b0_p43_116, t_b0_p43_117, t_b0_p43_118]

private theorem roots_b0_p43_ok :
    checkJointCountForestFast spec_b0_p43 roots_b0_p43 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p43_eq rc0_b0_p43_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p43_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p43_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p43_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p43_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p43_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p43_70
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p43_111
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p43_112
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p43_113
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p43_114
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p43_115
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p43_116
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p43_117
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p43_118
    (by decide)))))))))))))))

theorem b0_p43_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p43 P H) :
    Real.sqrt (spec_b0_p43.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p43.n H - gaussianCDF (H / Real.sqrt (spec_b0_p43.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p43_ok

end BerryEsseen.Data.Finite12To14.N13

end
