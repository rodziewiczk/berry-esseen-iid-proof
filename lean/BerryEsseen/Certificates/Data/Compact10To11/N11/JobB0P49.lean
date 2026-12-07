module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_b0_p49 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨49, 100⟩, pU := ⟨50, 100⟩,
    lamMax := ⟨131751, 500000⟩, d0 := ⟨100959, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨9, 5⟩, rPos := ⟨19, 10⟩,
    outer0 := ⟨431483, 1000000⟩, outer1 := ⟨118169, 250000⟩,
    hMinus := ⟨94023, 62500⟩, hPlus := ⟨94023, 62500⟩,
    dCap := ⟨50291, 50000⟩,
    bCharge := ⟨5811, 50000⟩, gCharge := ⟨4405763, 500000⟩, hCharge := ⟨3376073, 1000000⟩,
    gapA := ⟨152019, 200000⟩, gapB := ⟨779437, 1000000⟩,
    quads := [
    { a := ⟨false, 184413, 250000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 46083, 1000000⟩, ⟨false, 65161, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p49 : FiniteCountSpec :=
  { spec_b0_p49 with rhoLo := ⟨1, 1⟩, thetaHiOpt := (some ⟨45607892, 1000000000⟩) }

private theorem tight_b0_p49_ok :
    checkScalarTightSpec spec_b0_p49 ⟨1000000000, 1000000000⟩ ⟨1, 1⟩
      (some ⟨45607892, 1000000000⟩) [⟨12374485, 1000000000⟩, ⟨11957943, 1000000000⟩, ⟨11942627, 1000000000⟩, ⟨11942064, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p49 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_b0_p49_eq :
    sqN_b0_p49 = sqrtCheckedF (DInterval.ofNat specTight_b0_p49.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p49 : ProbSlabCache :=
  { n := 11, pL := ⟨49, 100⟩, pU := ⟨50, 100⟩,
    massTbl := [(⟨false, 562949953421312⟩, ⟨false, 699957508996026⟩), (⟨false, 6192449487634432⟩, ⟨false, 7397590144095261⟩), (⟨false, 30962247438172160⟩, ⟨false, 35537442849085045⟩), (⟨false, 92886742314516480⟩, ⟨false, 102431452917950970⟩), (⟨false, 185773484629032960⟩, ⟨false, 196829066391356850⟩), (⟨false, 260082878480646144⟩, ⟨false, 264754391263668306⟩), (⟨false, 254371866116073090⟩, ⟨false, 260082878480646144⟩), (⟨false, 174568927726716600⟩, ⟨false, 185773484629032960⟩), (⟨false, 83861543711854095⟩, ⟨false, 92886742314516480⟩), (⟨false, 26857618574384620⟩, ⟨false, 30962247438172160⟩), (⟨false, 5160875726058228⟩, ⟨false, 6192449487634432⟩), (⟨false, 450771676607581⟩, ⟨false, 562949953421312⟩)],
    cumHiTbl := [⟨false, 699957508996026⟩, ⟨false, 8097547653091287⟩, ⟨false, 43634990502176332⟩, ⟨false, 146066443420127302⟩, ⟨false, 342895509811484152⟩, ⟨false, 607649901075152458⟩, ⟨false, 862021767191226010⟩, ⟨false, 1036590694917943270⟩, ⟨false, 1120452238629797530⟩, ⟨false, 1147309857204182260⟩, ⟨false, 1152470732930240499⟩, ⟨false, 1152921504606848082⟩],
    cdfMidTbl := [⟨⟨false, 628065443788871⟩, ⟨false, 628065443788873⟩⟩, ⟨⟨false, 7399978991175815⟩, ⟨false, 7399978991175828⟩⟩, ⟨⟨false, 40589060238270225⟩, ⟨false, 40589060238270293⟩⟩, ⟨⟨false, 138184675390617240⟩, ⟨false, 138184675390617473⟩⟩, ⟨⟨false, 329510732817990570⟩, ⟨false, 329510732817991133⟩⟩, ⟨⟨false, 592063124495554404⟩, ⟨false, 592063124495555429⟩⟩, ⟨⟨false, 849416458912176078⟩, ⟨false, 849416458912177565⟩⟩, ⟨⟨false, 1029600193758325728⟩, ⟨false, 1029600193758327545⟩⟩, ⟨⟨false, 1117908063806686218⟩, ⟨false, 1117908063806688200⟩⟩, ⟨⟨false, 1146761130258130728⟩, ⟨false, 1146761130258132765⟩⟩, ⟨⟨false, 1152417473978314896⟩, ⟨false, 1152417473978316955⟩⟩, ⟨⟨false, 1152921504606846158⟩, ⟨false, 1152921504606848219⟩⟩] }

private theorem rc0_b0_p49_eq :
    rc0_b0_p49 = buildProbSlabCache specTight_b0_p49.n
      specTight_b0_p49.rootBoxShift.pL specTight_b0_p49.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p49_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_1 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 0
      specTight_b0_p49.rootBoxShift t_b0_p49_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_2 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 1
      specTight_b0_p49.rootBoxShift t_b0_p49_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_3 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 2
      specTight_b0_p49.rootBoxShift t_b0_p49_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_4 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 3
      specTight_b0_p49.rootBoxShift t_b0_p49_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_5 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 4
      specTight_b0_p49.rootBoxShift t_b0_p49_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_6 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 76931705897952174⟩), (true, ⟨false, 56308728524551711⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75026780409542178⟩), (true, ⟨false, 54075597043016208⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41437650806424224⟩), (true, ⟨false, 4471588863916418⟩)], [(false, ⟨false, 40460667837730712⟩), (false, ⟨false, 40209421796610438⟩), (false, ⟨false, 40143230288059535⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 36201361262470862⟩), (true, ⟨false, 22326228273691268⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38322232874405508⟩), (true, ⟨false, 1574998727130796⟩)], [(false, ⟨false, 37143645955939275⟩), (true, ⟨false, 634227871929839⟩), (false, ⟨false, 36796291962256872⟩), (true, ⟨false, 531783754265021⟩), (false, ⟨false, 36690414356855840⟩), (true, ⟨false, 500236834878939⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 34018519283086847⟩), (true, ⟨false, 19733921576918812⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 66510262250062092⟩), (true, ⟨false, 84810597720177315⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64091754419536359⟩), (true, ⟨false, 82706371354083591⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 30939955575848026⟩), (true, ⟨false, 41405873591137179⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24976554637491527⟩), (true, ⟨false, 62119292359652951⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 29475439066268339⟩), (true, ⟨false, 39261996212690702⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24059587288345442⟩), (true, ⟨false, 60426276602873755⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))))

private theorem ok_b0_p49_6 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨131751, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_7 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84732686672630283⟩), (true, ⟨false, 73365180754807595⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78361892932086584⟩), (true, ⟨false, 88373209650963972⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82521996962929536⟩), (true, ⟨false, 71069230007659093⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76548555788120353⟩), (true, ⟨false, 86364421343571663⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p49_7 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨131751, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_8 : SlimCountTree1011 :=
  (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 88387085288824672⟩), (true, ⟨false, 82426737832415594⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84924683205316352⟩), (true, ⟨false, 90162357151656781⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 87339724083851380⟩), (true, ⟨false, 81355175116266373⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83980105751376216⟩), (true, ⟨false, 89165300625316086⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 93034079996657290⟩), (true, ⟨false, 93034079996657290⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 92515475664171467⟩), (true, ⟨false, 92515475664171467⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 93034080120681441⟩), (true, ⟨false, 93034080120681441⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 92014359860100114⟩), (true, ⟨false, 92014359860100114⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 91496905472505576⟩), (true, ⟨false, 91496905472505576⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92014360274427335⟩), (true, ⟨false, 92014360274427335⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 94097072306224131⟩), (true, ⟨false, 94097072306224131⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 86289357180730762⟩), (true, ⟨false, 80287679615749251⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83087262152938219⟩), (true, ⟨false, 88177058427351679⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 90958790234918658⟩), (true, ⟨false, 90958790234918658⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90958790234918658⟩), (true, ⟨false, 90958790234918658⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 1567719], [0, 0, 0, 1808124], [0, 0, 0, 2048530], [0, 0, 0, 2288936], [0, 0, 0, 2417186]⟩) (.active ⟨[0, 0, 0, 1681034], [0, 0, 0, 1440629], [0, 0, 0, 1200223], [0, 0, 0, 959817], [0, 0, 0, 831567]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 89867603538330761⟩), (true, ⟨false, 89867603538330761⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89867603538330761⟩), (true, ⟨false, 89867603538330761⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 91999662244665346⟩), (true, ⟨false, 91999662244665346⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p49_8 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨131751, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_9 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 84732686672630283⟩), (true, ⟨false, 73365180754807595⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84732686672630283⟩), (true, ⟨false, 73365180754807595⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 77225763532361047⟩), (true, ⟨false, 87326672101863215⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69624643093166207⟩), (true, ⟨false, 84353934695533375⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 78361892932086584⟩), (true, ⟨false, 88373209650963972⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 82521996962929536⟩), (true, ⟨false, 71069230007659093⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1338507], [0, 0, 0, 3115801], [0, 0, 0, 4783114]⟩) (.active ⟨[0, 0, 0, 5379588], [0, 0, 0, 3602294], [0, 0, 0, 1825001], [0, 0, 0, 47708], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75419989759391190⟩), (true, ⟨false, 85322424867569275⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67951741821438760⟩), (true, ⟨false, 82392846092617348⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 76548555788120353⟩), (true, ⟨false, 86364421343571663⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p49_9 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨131751, 4000000⟩, lamU := ⟨263502, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_10 : SlimCountTree1011 := .split 1 t_b0_p49_8 t_b0_p49_9

private theorem ok_b0_p49_10 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨131751, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_10 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨131751, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨131751, 4000000⟩, lamU := ⟨263502, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_8 ok_b0_p49_9

private def t_b0_p49_11 : SlimCountTree1011 := .split 3 t_b0_p49_7 t_b0_p49_10

private theorem ok_b0_p49_11 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨131751, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_11 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨131751, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨131751, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_7 ok_b0_p49_10

private def t_b0_p49_12 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 74773019855805112⟩), (true, ⟨false, 53784033844103456⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74773019855805112⟩), (true, ⟨false, 53784033844103456⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 72427405017398294⟩), (true, ⟨false, 51310523531258540⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 72427405017398294⟩), (true, ⟨false, 51310523531258540⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41437650806424224⟩), (true, ⟨false, 4471588863916418⟩)], [(false, ⟨false, 40460667837730712⟩), (false, ⟨false, 40209421796610438⟩), (false, ⟨false, 40143230288059535⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 36201361262470862⟩), (true, ⟨false, 22326228273691268⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38322232874405508⟩), (true, ⟨false, 1574998727130796⟩)], [(false, ⟨false, 37143645955939275⟩), (true, ⟨false, 634227871929839⟩), (false, ⟨false, 36796291962256872⟩), (true, ⟨false, 531783754265021⟩), (false, ⟨false, 36690414356855840⟩), (true, ⟨false, 500236834878939⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 34018519283086847⟩), (true, ⟨false, 19733921576918812⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 74773019855805112⟩), (true, ⟨false, 53784033844103456⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74773019855805112⟩), (true, ⟨false, 53784033844103456⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1579335], [0, 0, 0, 2467581], [0, 0, 0, 3355827], [0, 0, 0, 4244073], [0, 0, 0, 5132319]⟩) (.active ⟨[0, 0, 0, 1529918], [0, 0, 0, 641672], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 72427405017398294⟩), (true, ⟨false, 51310523531258540⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 72427405017398294⟩), (true, ⟨false, 51310523531258540⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 63723848265607171⟩), (true, ⟨false, 34968246403242616⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11429743], [0, 0, 0, 9904244], [0, 0, 0, 8378745], [0, 0, 0, 6853246], [0, 0, 0, 5336075]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61263883927421107⟩), (true, ⟨false, 32333749339611055⟩)], [(false, ⟨false, 61197400007205057⟩), (false, ⟨false, 61192258928951027⟩), (false, ⟨false, 61191860793882597⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 11296166], [0, 0, 0, 9800203], [0, 0, 0, 8304240], [0, 0, 0, 6808277], [0, 0, 0, 5312314]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p49_12 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨131751, 2000000⟩, lamU := ⟨263502, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_13 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 63442075518479170⟩), (true, ⟨false, 82354216370748138⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 62220109450506784⟩), (true, ⟨false, 81299495017217234⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 55003519262548806⟩), (true, ⟨false, 78154181029745011⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 61885647928949039⟩), (true, ⟨false, 80431155478825957⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 60673665691687739⟩), (true, ⟨false, 79380642073530477⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53577529502733088⟩), (true, ⟨false, 76276389342171643⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 30939955575848026⟩), (true, ⟨false, 41405873591137179⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17466009], [0, 0, 0, 16703259], [0, 0, 0, 15940510], [0, 0, 0, 15177760], [0, 0, 0, 14415011]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 30939955575848026⟩), (true, ⟨false, 41405873591137179⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 23650804866047622⟩), (true, ⟨false, 61086067436354525⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 13171712930117903⟩), (true, ⟨false, 54737204439025215⟩)], [(true, ⟨false, 54496265861573440⟩), (true, ⟨false, 54463870725461357⟩), (true, ⟨false, 54459500981754069⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 24976554637491527⟩), (true, ⟨false, 62119292359652951⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4492410], [0, 0, 0, 4251071], [0, 0, 0, 4009733], [0, 0, 0, 3768394], [0, 0, 0, 3527055]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29475439066268339⟩), (true, ⟨false, 39261996212690702⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17211119], [0, 0, 0, 15715156], [0, 0, 0, 14219193], [0, 0, 0, 12723230], [0, 0, 0, 11227267]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24059587288345442⟩), (true, ⟨false, 60426276602873755⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9173160], [0, 0, 0, 8365677], [0, 0, 0, 7558193], [0, 0, 0, 6750710], [0, 0, 0, 5943226]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 63442075518479170⟩), (true, ⟨false, 82354216370748138⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10866917], [0, 0, 0, 9341418], [0, 0, 0, 7815919], [0, 0, 0, 6290420], [0, 0, 0, 4764922]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61885647928949039⟩), (true, ⟨false, 80431155478825957⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10736876], [0, 0, 0, 9240913], [0, 0, 0, 7744950], [0, 0, 0, 6248987], [0, 0, 0, 4753024]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30939955575848026⟩), (true, ⟨false, 41405873591137179⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11364013], [0, 0, 0, 9838514], [0, 0, 0, 8313015], [0, 0, 0, 6787516], [0, 0, 0, 5742862]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24976554637491527⟩), (true, ⟨false, 62119292359652951⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29475439066268339⟩), (true, ⟨false, 39261996212690702⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11227267], [0, 0, 0, 9731304], [0, 0, 0, 8235341], [0, 0, 0, 6739378], [0, 0, 0, 5693755]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24059587288345442⟩), (true, ⟨false, 60426276602873755⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p49_13 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨131751, 2000000⟩, lamU := ⟨263502, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_14 : SlimCountTree1011 := .split 2 t_b0_p49_12 t_b0_p49_13

private theorem ok_b0_p49_14 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨131751, 2000000⟩, lamU := ⟨263502, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_14 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨131751, 2000000⟩, lamU := ⟨263502, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨131751, 2000000⟩, lamU := ⟨263502, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_12 ok_b0_p49_13

private def t_b0_p49_15 : SlimCountTree1011 := .split 1 t_b0_p49_11 t_b0_p49_14

private theorem ok_b0_p49_15 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨131751, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_15 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨131751, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨131751, 2000000⟩, lamU := ⟨263502, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_11 ok_b0_p49_14

private def t_b0_p49_16 : SlimCountTree1011 := .split 3 t_b0_p49_6 t_b0_p49_15

private theorem ok_b0_p49_16 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨131751, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_16 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨131751, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨131751, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_6 ok_b0_p49_15

private def t_b0_p49_17 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p49_17 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨131751, 1000000⟩, lamU := ⟨263502, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_18 : SlimCountTree1011 := .split 1 t_b0_p49_16 t_b0_p49_17

private theorem ok_b0_p49_18 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨131751, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_18 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨131751, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨131751, 1000000⟩, lamU := ⟨263502, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_16 ok_b0_p49_17

private def t_b0_p49_19 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 94114506122950295⟩), (true, ⟨false, 94114506122950295⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 96213387175992736⟩), (true, ⟨false, 96213387175992736⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75026780409542178⟩), (true, ⟨false, 54075597043016208⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1615800], [0, 0, 0, 2175363], [0, 0, 0, 2734926], [0, 0, 0, 3294489], [0, 0, 0, 3854052]⟩) (.active ⟨[0, 0, 0, 1493003], [0, 0, 0, 933440], [0, 0, 0, 373877], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41437650806424224⟩), (true, ⟨false, 4471588863916418⟩)], [(false, ⟨false, 40460667837730712⟩), (false, ⟨false, 40209421796610438⟩), (false, ⟨false, 40143230288059535⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 36201361262470862⟩), (true, ⟨false, 22326228273691268⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38322232874405508⟩), (true, ⟨false, 1574998727130796⟩)], [(false, ⟨false, 37143645955939275⟩), (true, ⟨false, 634227871929839⟩), (false, ⟨false, 36796291962256872⟩), (true, ⟨false, 531783754265021⟩), (false, ⟨false, 36690414356855840⟩), (true, ⟨false, 500236834878939⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 34018519283086847⟩), (true, ⟨false, 19733921576918812⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 76931705897952174⟩), (true, ⟨false, 56308728524551711⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64091754419536359⟩), (true, ⟨false, 82706371354083591⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50170759498980209⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1735707], [0, 0, 0, 2295270], [0, 0, 0, 2854833], [0, 0, 0, 3414396], [0, 0, 0, 3973958]⟩) (.active ⟨[0, 0, 0, 1320484], [0, 0, 0, 760921], [0, 0, 0, 201358], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 66510262250062092⟩), (true, ⟨false, 84810597720177315⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)

private theorem ok_b0_p49_19 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨131751, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_20 : SlimCountTree1011 := .split 3 t_b0_p49_18 t_b0_p49_19

private theorem ok_b0_p49_20 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      specTight_b0_p49.rootBoxShift t_b0_p49_20 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨131751, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨131751, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_18 ok_b0_p49_19

private def t_b0_p49_21 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41437650806424224⟩), (true, ⟨false, 4471588863916418⟩)], [(false, ⟨false, 40460667837730712⟩), (false, ⟨false, 40209421796610438⟩), (false, ⟨false, 40143230288059535⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 36201361262470862⟩), (true, ⟨false, 22326228273691268⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38322232874405508⟩), (true, ⟨false, 1574998727130796⟩)], [(false, ⟨false, 37143645955939275⟩), (true, ⟨false, 634227871929839⟩), (false, ⟨false, 36796291962256872⟩), (true, ⟨false, 531783754265021⟩), (false, ⟨false, 36690414356855840⟩), (true, ⟨false, 500236834878939⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 34018519283086847⟩), (true, ⟨false, 19733921576918812⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 66510262250062092⟩), (true, ⟨false, 84810597720177315⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64091754419536359⟩), (true, ⟨false, 82706371354083591⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30939955575848026⟩), (true, ⟨false, 41405873591137179⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 14790063], [0, 0, 0, 13832738], [0, 0, 0, 12875414], [0, 0, 0, 11918089], [0, 0, 0, 10960765]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24976554637491527⟩), (true, ⟨false, 62119292359652951⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29475439066268339⟩), (true, ⟨false, 39261996212690702⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 14866405], [0, 0, 0, 13907594], [0, 0, 0, 12948783], [0, 0, 0, 11989973], [0, 0, 0, 11031162]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24059587288345442⟩), (true, ⟨false, 60426276602873755⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))))

private theorem ok_b0_p49_21 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨131751, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_22 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 96195774856342266⟩), (true, ⟨false, 96195774856342266⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 82521996962929536⟩), (true, ⟨false, 71069230007659093⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76548555788120353⟩), (true, ⟨false, 86364421343571663⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 94114506122950295⟩), (true, ⟨false, 94114506122950295⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 96213387175992736⟩), (true, ⟨false, 96213387175992736⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75026780409542178⟩), (true, ⟨false, 54075597043016208⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64118131357801988⟩), (true, ⟨false, 35385953974552083⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 76931705897952174⟩), (true, ⟨false, 56308728524551711⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64091754419536359⟩), (true, ⟨false, 82706371354083591⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10631159], [0, 0, 0, 9678670], [0, 0, 0, 8726180], [0, 0, 0, 7773691], [0, 0, 0, 6821201]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 49193987383244372⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 6303868], [0, 0, 0, 5742702], [0, 0, 0, 5181536], [0, 0, 0, 4620370], [0, 0, 0, 4059204]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 47917281695075003⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10810287], [0, 0, 0, 9851476], [0, 0, 0, 8892665], [0, 0, 0, 7933854], [0, 0, 0, 6975043]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 66510262250062092⟩), (true, ⟨false, 84810597720177315⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p49_22 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨131751, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_23 : SlimCountTree1011 := .split 3 t_b0_p49_21 t_b0_p49_22

private theorem ok_b0_p49_23 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨131751, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_23 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨131751, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨131751, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_21 ok_b0_p49_22

private def t_b0_p49_24 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p49_24 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨131751, 1000000⟩, lamU := ⟨263502, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_25 : SlimCountTree1011 := .split 1 t_b0_p49_23 t_b0_p49_24

private theorem ok_b0_p49_25 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨131751, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_25 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨131751, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨131751, 1000000⟩, lamU := ⟨263502, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_23 ok_b0_p49_24

private def t_b0_p49_26 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 100454237296971569⟩), (true, ⟨false, 100454237296971569⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)

private theorem ok_b0_p49_26 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨131751, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ } t_b0_p49_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_27 : SlimCountTree1011 := .split 3 t_b0_p49_25 t_b0_p49_26

private theorem ok_b0_p49_27 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 6
      specTight_b0_p49.rootBoxShift t_b0_p49_27 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨131751, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨131751, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨100959, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_25 ok_b0_p49_26

private def t_b0_p49_28 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_28 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 7
      specTight_b0_p49.rootBoxShift t_b0_p49_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_29 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_29 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 8
      specTight_b0_p49.rootBoxShift t_b0_p49_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_30 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_30 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 9
      specTight_b0_p49.rootBoxShift t_b0_p49_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_31 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_31 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 10
      specTight_b0_p49.rootBoxShift t_b0_p49_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_32 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_32 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 11
      specTight_b0_p49.rootBoxShift t_b0_p49_32 = true := by
  prawitz_kernel_rfl

private def roots_b0_p49 : List SlimCountTree1011 :=
  [t_b0_p49_1, t_b0_p49_2, t_b0_p49_3, t_b0_p49_4, t_b0_p49_5, t_b0_p49_20, t_b0_p49_27, t_b0_p49_28, t_b0_p49_29, t_b0_p49_30, t_b0_p49_31, t_b0_p49_32]

private theorem roots_b0_p49_ok :
    checkSlimCountForest1011Fast specTight_b0_p49 roots_b0_p49 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p49_eq rc0_b0_p49_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p49_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p49_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p49_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p49_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p49_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p49_20
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p49_27
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p49_28
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p49_29
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p49_30
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p49_31
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p49_32
    (by decide)))))))))))))

theorem b0_p49_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p49 P H) :
    Real.sqrt (spec_b0_p49.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p49.n H - gaussianCDF (H / Real.sqrt (spec_b0_p49.n : ℝ))) ≤
      spec_b0_p49.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p49) (checkScalarTightSpec_sound tight_b0_p49_ok hyp) roots_b0_p49_ok

theorem b0_p49_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p49 P H) :
    Real.sqrt (spec_b0_p49.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p49.n H - gaussianCDF (H / Real.sqrt (spec_b0_p49.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p49) (checkScalarTightSpec_sound tight_b0_p49_ok hyp) (by prawitz_kernel_rfl) roots_b0_p49_ok

end BerryEsseen.Data.Compact10To11.N11

end
