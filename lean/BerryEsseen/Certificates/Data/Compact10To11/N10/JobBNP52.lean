module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N10

@[expose] def spec_bn_p52 : FiniteCountSpec :=
  { n := 10, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨52, 100⟩, pU := ⟨53, 100⟩,
    lamMax := ⟨1897, 5000⟩, d0 := ⟨3673, 25000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨21, 10⟩, rPos := ⟨2, 1⟩,
    outer0 := ⟨285717, 500000⟩, outer1 := ⟨569461, 1000000⟩,
    hMinus := ⟨50489, 31250⟩, hPlus := ⟨50489, 31250⟩,
    dCap := ⟨1315481, 1000000⟩,
    bCharge := ⟨112069, 500000⟩, gCharge := ⟨7428159, 1000000⟩, hCharge := ⟨2876497, 1000000⟩,
    gapA := ⟨717551, 1000000⟩, gapB := ⟨311127, 500000⟩,
    quads := [
    { a := ⟨false, 876967, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 8213, 62500⟩, ⟨false, 9751, 250000⟩)),
    useAlloc := true }

private def specTight_bn_p52 : FiniteCountSpec :=
  { spec_bn_p52 with rhoLo := ⟨11, 10⟩, thetaHiOpt := (some ⟨71624608, 1000000000⟩) }

private theorem tight_bn_p52_ok :
    checkScalarTightSpec spec_bn_p52 ⟨1002402242, 1000000000⟩ ⟨11, 10⟩
      (some ⟨71624608, 1000000000⟩) [⟨20186990, 1000000000⟩, ⟨19269824, 1000000000⟩, ⟨19220808, 1000000000⟩, ⟨19218184, 1000000000⟩] = true := by
  decide +kernel

private def sqN_bn_p52 : Option DInterval := some ⟨⟨false, 3645857917945947428⟩, ⟨false, 3645857917945947429⟩⟩

private theorem sqN_bn_p52_eq :
    sqN_bn_p52 = sqrtCheckedF (DInterval.ofNat specTight_bn_p52.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p52 : ProbSlabCache :=
  { n := 10, pL := ⟨52, 100⟩, pU := ⟨53, 100⟩,
    massTbl := [(⟨false, 606426706783476⟩, ⟨false, 748535002928768⟩), (⟨false, 6838428821175370⟩, ⟨false, 8109129198394990⟩), (⟨false, 34701388805326095⟩, ⟨false, 39532004842175550⟩), (⟨false, 104350275556441560⟩, ⟨false, 114203569544062680⟩), (⟨false, 205925277826807560⟩, ⟨false, 216510933927285480⟩), (⟨false, 278656333399680012⟩, ⟨false, 281464214105471040⟩), (⟨false, 254099637734105520⟩, ⟨false, 261857901953600400⟩), (⟨false, 157299775740160560⟩, ⟨false, 168735183021772920⟩), (⟨false, 63903033894440250⟩, ⟨false, 71353441756547595⟩), (⟨false, 15384063715328210⟩, ⟨false, 17880531504004830⟩), (⟨false, 1666606902493889⟩, ⟨false, 2016315254706928⟩)],
    cumHiTbl := [⟨false, 748535002928768⟩, ⟨false, 8857664201323758⟩, ⟨false, 48389669043499308⟩, ⟨false, 162593238587561988⟩, ⟨false, 379104172514847468⟩, ⟨false, 660568386620318508⟩, ⟨false, 914668024354424448⟩, ⟨false, 1071967800094585248⟩, ⟨false, 1135870833989025543⟩, ⟨false, 1151254897704353763⟩, ⟨false, 1152921504606847654⟩],
    cdfMidTbl := [⟨⟨false, 674117864111728⟩, ⟨false, 674117864111729⟩⟩, ⟨⟨false, 8124894256925558⟩, ⟨false, 8124894256925579⟩⟩, ⟨⟨false, 45182703158025968⟩, ⟨false, 45182703158026034⟩⟩, ⟨⟨false, 154405718866532408⟩, ⟨false, 154405718866532594⟩⟩, ⟨⟨false, 365666025565880468⟩, ⟨false, 365666025565880864⟩⟩, ⟨⟨false, 645863906030278868⟩, ⟨false, 645863906030279516⟩⟩, ⟨⟨false, 903940901194856408⟩, ⟨false, 903940901194857266⟩⟩, ⟨⟨false, 1066936898140905368⟩, ⟨false, 1066936898140906346⟩⟩, ⟨⟨false, 1134494449506701993⟩, ⟨false, 1134494449506703016⟩⟩, ⟨⟨false, 1151087532298301163⟩, ⟨false, 1151087532298302196⟩⟩, ⟨⟨false, 1152921504606846334⟩, ⟨false, 1152921504606847369⟩⟩] }

private theorem rc0_bn_p52_eq :
    rc0_bn_p52 = buildProbSlabCache specTight_bn_p52.n
      specTight_bn_p52.rootBoxShift.pL specTight_bn_p52.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p52_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_1 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 0
      specTight_bn_p52.rootBoxShift t_bn_p52_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_2 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 1
      specTight_bn_p52.rootBoxShift t_bn_p52_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_3 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 2
      specTight_bn_p52.rootBoxShift t_bn_p52_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_4 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 3
      specTight_bn_p52.rootBoxShift t_bn_p52_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_5 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67473158382149532⟩), (true, ⟨false, 28655391994114235⟩)], [(false, ⟨false, 66700826891481991⟩), (false, ⟨false, 66585315214583666⟩), (false, ⟨false, 66567892903444149⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59398190880331452⟩), (true, ⟨false, 94894751867471437⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 2 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37221591967282058⟩), (true, ⟨false, 80885173615713428⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward))) .leafJointInward)))

private theorem ok_bn_p52_5 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 4
      specTight_bn_p52.rootBoxShift t_bn_p52_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_6 : SlimCountTree1011 :=
  (.split 3 (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[(false, ⟨false, 122580275278637374⟩), (true, ⟨false, 122580275278637374⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 122580275278637374⟩), (true, ⟨false, 122580275278637374⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))

private theorem ok_bn_p52_6 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1897, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ } t_bn_p52_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_7 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83072206280937352⟩), (true, ⟨false, 53003419078743298⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73664427425674999⟩), (true, ⟨false, 38855451021147931⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 73339868308203771⟩), (true, ⟨false, 99919475555470755⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64548631071809245⟩), (true, ⟨false, 96025944090536200⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 79478781344034462⟩), (true, ⟨false, 49491886804382514⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69849961511699059⟩), (true, ⟨false, 35259660192200481⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 71624638086400798⟩), (true, ⟨false, 97410426764461210⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62315004574273469⟩), (true, ⟨false, 93213613607533977⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63708199155701269⟩), (true, ⟨false, 25209612040092306⟩)], [(false, ⟨false, 63289596379959772⟩), (false, ⟨false, 63222127969178784⟩), (false, ⟨false, 63211193849732437⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53064754651614253⟩), (true, ⟨false, 12029581382991297⟩)], [(false, ⟨false, 51350049841629788⟩), (false, ⟨false, 50882522371925839⟩), (false, ⟨false, 50750879061278308⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 62819493322203036⟩), (true, ⟨false, 24177473153112756⟩)], [(false, ⟨false, 61754020837700992⟩), (false, ⟨false, 61576909970296722⟩), (false, ⟨false, 61547066131848419⟩)], (.ownSingle 11)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63708199155701269⟩), (true, ⟨false, 25209612040092306⟩)], [(false, ⟨false, 63289596379959772⟩), (false, ⟨false, 63222127969178784⟩), (false, ⟨false, 63211193849732437⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53064754651614253⟩), (true, ⟨false, 12029581382991297⟩)], [(false, ⟨false, 51350049841629788⟩), (false, ⟨false, 50882522371925839⟩), (false, ⟨false, 50750879061278308⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 59869108182060556⟩), (true, ⟨false, 21535257401543182⟩)], [(false, ⟨false, 59170104823136761⟩), (false, ⟨false, 59047032114111225⟩), (false, ⟨false, 59025154254343293⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48606866073795443⟩), (true, ⟨false, 8281926087336911⟩)], [(false, ⟨false, 46533445424948339⟩), (false, ⟨false, 45878267395426880⟩), (false, ⟨false, 45661469849371133⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 58097485148268192⟩), (true, ⟨false, 93945856641462976⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 55984053278489084⟩), (true, ⟨false, 91172599331013902⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 55411602879896467⟩), (true, ⟨false, 91553717304252398⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 55411602879896467⟩), (true, ⟨false, 91553717304252398⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 7727666557470653⟩), (true, ⟨false, 59025520954558730⟩)], [(true, ⟨false, 57836620208901705⟩), (true, ⟨false, 57530407552111130⟩), (true, ⟨false, 57450114907850414⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 7727666557470653⟩), (true, ⟨false, 59025520954558730⟩)], [(true, ⟨false, 57836620208901705⟩), (true, ⟨false, 57530407552111130⟩), (true, ⟨false, 57450114907850414⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 53320524910844900⟩), (true, ⟨false, 88789867255717057⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53320524910844900⟩), (true, ⟨false, 88789867255717057⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6274244032890594⟩), (true, ⟨false, 56348326702497720⟩)], [(true, ⟨false, 55062453573661323⟩), (true, ⟨false, 54711600708634241⟩), (true, ⟨false, 54613829002152212⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))))

private theorem ok_bn_p52_7 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨1897, 20000⟩, lamU := ⟨3794, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ } t_bn_p52_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_8 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 85388083990462387⟩), (true, ⟨false, 55539946374854623⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 73339868308203771⟩), (true, ⟨false, 99919475555470755⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 37815525585534593⟩), (true, ⟨false, 48322274609521936⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34613860748792565⟩), (true, ⟨false, 77680795680780489⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 62884837403273546⟩), (true, ⟨false, 94242856526898597⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 64548631071809245⟩), (true, ⟨false, 96025944090536200⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 81785524850678875⟩), (true, ⟨false, 52027053285017015⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 71624638086400798⟩), (true, ⟨false, 97410426764461210⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 61749400736625862⟩), (true, ⟨false, 92814434923864394⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60574866821868534⟩), (true, ⟨false, 91347248248803542⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 62315004574273469⟩), (true, ⟨false, 93213613607533977⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 85388083990462387⟩), (true, ⟨false, 55539946374854623⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75908691652492875⟩), (true, ⟨false, 102256957316165113⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 81785524850678875⟩), (true, ⟨false, 52027053285017015⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74170691026566761⟩), (true, ⟨false, 99736061750215971⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63708199155701269⟩), (true, ⟨false, 25209612040092306⟩)], [(false, ⟨false, 63289596379959772⟩), (false, ⟨false, 63222127969178784⟩), (false, ⟨false, 63211193849732437⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53064754651614253⟩), (true, ⟨false, 12029581382991297⟩)], [(false, ⟨false, 51350049841629788⟩), (false, ⟨false, 50882522371925839⟩), (false, ⟨false, 50750879061278308⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 59869108182060556⟩), (true, ⟨false, 21535257401543182⟩)], [(false, ⟨false, 59170104823136761⟩), (false, ⟨false, 59047032114111225⟩), (false, ⟨false, 59025154254343293⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48606866073795443⟩), (true, ⟨false, 8281926087336911⟩)], [(false, ⟨false, 46533445424948339⟩), (false, ⟨false, 45878267395426880⟩), (false, ⟨false, 45661469849371133⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63708199155701269⟩), (true, ⟨false, 25209612040092306⟩)], [(false, ⟨false, 63289596379959772⟩), (false, ⟨false, 63222127969178784⟩), (false, ⟨false, 63211193849732437⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53064754651614253⟩), (true, ⟨false, 12029581382991297⟩)], [(false, ⟨false, 51350049841629788⟩), (false, ⟨false, 50882522371925839⟩), (false, ⟨false, 50750879061278308⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 59869108182060556⟩), (true, ⟨false, 21535257401543182⟩)], [(false, ⟨false, 59170104823136761⟩), (false, ⟨false, 59047032114111225⟩), (false, ⟨false, 59025154254343293⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48606866073795443⟩), (true, ⟨false, 8281926087336911⟩)], [(false, ⟨false, 46533445424948339⟩), (false, ⟨false, 45878267395426880⟩), (false, ⟨false, 45661469849371133⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 22160323698939646⟩), (true, ⟨false, 34243142267828408⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 21298131562041308⟩), (true, ⟨false, 68719947075010197⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 55411602879896467⟩), (true, ⟨false, 91553717304252398⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7727666557470653⟩), (true, ⟨false, 59025520954558730⟩)], [(true, ⟨false, 57836620208901705⟩), (true, ⟨false, 57530407552111130⟩), (true, ⟨false, 57450114907850414⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 19165572422927859⟩), (true, ⟨false, 30722666767369864⟩)], [(false, ⟨false, 18712841643250623⟩), (true, ⟨false, 30696521881068027⟩), (false, ⟨false, 18564465756368799⟩), (true, ⟨false, 30641596754280160⟩), (false, ⟨false, 18503071627141606⟩), (true, ⟨false, 30607700530647469⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 19662015665059966⟩), (true, ⟨false, 66027754948514259⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 53320524910844900⟩), (true, ⟨false, 88789867255717057⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6274244032890594⟩), (true, ⟨false, 56348326702497720⟩)], [(true, ⟨false, 55062453573661323⟩), (true, ⟨false, 54711600708634241⟩), (true, ⟨false, 54613829002152212⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55411602879896467⟩), (true, ⟨false, 91553717304252398⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7727666557470653⟩), (true, ⟨false, 59025520954558730⟩)], [(true, ⟨false, 57836620208901705⟩), (true, ⟨false, 57530407552111130⟩), (true, ⟨false, 57450114907850414⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53320524910844900⟩), (true, ⟨false, 88789867255717057⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6274244032890594⟩), (true, ⟨false, 56348326702497720⟩)], [(true, ⟨false, 55062453573661323⟩), (true, ⟨false, 54711600708634241⟩), (true, ⟨false, 54613829002152212⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))))

private theorem ok_bn_p52_8 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨1897, 20000⟩, lamU := ⟨3794, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ } t_bn_p52_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_9 : SlimCountTree1011 := .split 3 t_bn_p52_7 t_bn_p52_8

private theorem ok_bn_p52_9 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨1897, 20000⟩, lamU := ⟨3794, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ } t_bn_p52_9 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨1897, 20000⟩, lamU := ⟨3794, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨1897, 20000⟩, lamU := ⟨3794, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_7 ok_bn_p52_8

private def t_bn_p52_10 : SlimCountTree1011 := .split 1 t_bn_p52_6 t_bn_p52_9

private theorem ok_bn_p52_10 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 10000⟩, lamU := ⟨1897, 10000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ } t_bn_p52_10 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1897, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨1897, 20000⟩, lamU := ⟨3794, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_6 ok_bn_p52_9

private def t_bn_p52_11 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 122580275278637374⟩), (true, ⟨false, 122580275278637374⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 81785524850678875⟩), (true, ⟨false, 52027053285017015⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74170691026566761⟩), (true, ⟨false, 99736061750215971⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 67473158382149532⟩), (true, ⟨false, 28655391994114235⟩)], [(false, ⟨false, 66700826891481991⟩), (false, ⟨false, 66585315214583666⟩), (false, ⟨false, 66567892903444149⟩)], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55411602879896467⟩), (true, ⟨false, 91553717304252398⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 46580808693258184⟩), (true, ⟨false, 86821097118309782⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53320524910844900⟩), (true, ⟨false, 88789867255717057⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44623705158660250⟩), (true, ⟨false, 84098722966368310⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 59398190880331452⟩), (true, ⟨false, 94894751867471437⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59398190880331452⟩), (true, ⟨false, 94894751867471437⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))))

private theorem ok_bn_p52_11 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 10000⟩, lamU := ⟨1897, 10000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ } t_bn_p52_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_12 : SlimCountTree1011 := .split 3 t_bn_p52_10 t_bn_p52_11

private theorem ok_bn_p52_12 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 10000⟩, lamU := ⟨1897, 10000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ } t_bn_p52_12 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 10000⟩, lamU := ⟨1897, 10000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 10000⟩, lamU := ⟨1897, 10000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_10 ok_bn_p52_11

private def t_bn_p52_13 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)) (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward))) .leafJointInward) (.split 1 (.split 3 (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 33763108601608028⟩), (true, ⟨false, 76897420399861552⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) .leafJointInward)) (.split 2 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37221591967282058⟩), (true, ⟨false, 80885173615713428⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward))) .leafJointInward))

private theorem ok_bn_p52_13 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨1897, 10000⟩, lamU := ⟨3794, 10000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ } t_bn_p52_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_14 : SlimCountTree1011 := .split 1 t_bn_p52_12 t_bn_p52_13

private theorem ok_bn_p52_14 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      specTight_bn_p52.rootBoxShift t_bn_p52_14 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 10000⟩, lamU := ⟨1897, 10000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨1897, 10000⟩, lamU := ⟨3794, 10000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 25000⟩, a0U := ⟨3673, 25000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_12 ok_bn_p52_13

private def t_bn_p52_15 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 122580275278637374⟩), (true, ⟨false, 122580275278637374⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 67473158382149532⟩), (true, ⟨false, 28655391994114235⟩)], [(false, ⟨false, 66700826891481991⟩), (false, ⟨false, 66585315214583666⟩), (false, ⟨false, 66567892903444149⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67473158382149532⟩), (true, ⟨false, 28655391994114235⟩)], [(false, ⟨false, 66700826891481991⟩), (false, ⟨false, 66585315214583666⟩), (false, ⟨false, 66567892903444149⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 58097485148268192⟩), (true, ⟨false, 93945856641462976⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 55984053278489084⟩), (true, ⟨false, 91172599331013902⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55411602879896467⟩), (true, ⟨false, 91553717304252398⟩)], [], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7727666557470653⟩), (true, ⟨false, 59025520954558730⟩)], [(true, ⟨false, 57836620208901705⟩), (true, ⟨false, 57530407552111130⟩), (true, ⟨false, 57450114907850414⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53320524910844900⟩), (true, ⟨false, 88789867255717057⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6274244032890594⟩), (true, ⟨false, 56348326702497720⟩)], [(true, ⟨false, 55062453573661323⟩), (true, ⟨false, 54711600708634241⟩), (true, ⟨false, 54613829002152212⟩)], .emptyVarId⟩, [], [], 0, false⟩))))))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 59398190880331452⟩), (true, ⟨false, 94894751867471437⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) (.split 3 (.split 1 (.split 3 (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)) (.split 2 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 37221591967282058⟩), (true, ⟨false, 80885173615713428⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) .leafJointInward) (.split 1 (.split 3 (.split 2 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 37221591967282058⟩), (true, ⟨false, 80885173615713428⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p52_15 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      specTight_bn_p52.rootBoxShift t_bn_p52_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_16 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_16 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 7
      specTight_bn_p52.rootBoxShift t_bn_p52_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_17 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_17 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 8
      specTight_bn_p52.rootBoxShift t_bn_p52_17 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_18 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_18 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 9
      specTight_bn_p52.rootBoxShift t_bn_p52_18 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_19 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_19 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 10
      specTight_bn_p52.rootBoxShift t_bn_p52_19 = true := by
  prawitz_kernel_rfl

private def roots_bn_p52 : List SlimCountTree1011 :=
  [t_bn_p52_1, t_bn_p52_2, t_bn_p52_3, t_bn_p52_4, t_bn_p52_5, t_bn_p52_14, t_bn_p52_15, t_bn_p52_16, t_bn_p52_17, t_bn_p52_18, t_bn_p52_19]

private theorem roots_bn_p52_ok :
    checkSlimCountForest1011Fast specTight_bn_p52 roots_bn_p52 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p52_eq rc0_bn_p52_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p52_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p52_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p52_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p52_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p52_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p52_14
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p52_15
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p52_16
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p52_17
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p52_18
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p52_19
    (by decide))))))))))))

theorem bn_p52_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p52 P H) :
    Real.sqrt (spec_bn_p52.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p52.n H - gaussianCDF (H / Real.sqrt (spec_bn_p52.n : ℝ))) ≤
      spec_bn_p52.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_bn_p52) (checkScalarTightSpec_sound tight_bn_p52_ok hyp) roots_bn_p52_ok

theorem bn_p52_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p52 P H) :
    Real.sqrt (spec_bn_p52.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p52.n H - gaussianCDF (H / Real.sqrt (spec_bn_p52.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_bn_p52) (checkScalarTightSpec_sound tight_bn_p52_ok hyp) (by prawitz_kernel_rfl) roots_bn_p52_ok

end BerryEsseen.Data.Compact10To11.N10

end
