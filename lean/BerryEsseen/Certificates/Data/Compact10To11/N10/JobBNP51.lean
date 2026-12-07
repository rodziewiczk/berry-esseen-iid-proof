module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N10

@[expose] def spec_bn_p51 : FiniteCountSpec :=
  { n := 10, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨51, 100⟩, pU := ⟨52, 100⟩,
    lamMax := ⟨413737, 1000000⟩, d0 := ⟨82267, 500000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨21, 10⟩, rPos := ⟨2, 1⟩,
    outer0 := ⟨586439, 1000000⟩, outer1 := ⟨141057, 250000⟩,
    hMinus := ⟨1637513, 1000000⟩, hPlus := ⟨1637513, 1000000⟩,
    dCap := ⟨1325503, 1000000⟩,
    bCharge := ⟨179741, 1000000⟩, gCharge := ⟨1740919, 250000⟩, hCharge := ⟨1384651, 500000⟩,
    gapA := ⟨330739, 500000⟩, gapB := ⟨151143, 250000⟩,
    quads := [
    { a := ⟨false, 8837, 10000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 119951, 1000000⟩, ⟨false, 16237, 250000⟩)),
    useAlloc := true }

private def specTight_bn_p51 : FiniteCountSpec :=
  { spec_bn_p51 with rhoLo := ⟨11, 10⟩, thetaHiOpt := (some ⟨74411538, 1000000000⟩) }

private theorem tight_bn_p51_ok :
    checkScalarTightSpec spec_bn_p51 ⟨1000600140, 1000000000⟩ ⟨11, 10⟩
      (some ⟨74411538, 1000000000⟩) [⟨21267011, 1000000000⟩, ⟨20136055, 1000000000⟩, ⟨20070132, 1000000000⟩, ⟨20066282, 1000000000⟩] = true := by
  decide +kernel

private def sqN_bn_p51 : Option DInterval := some ⟨⟨false, 3645857917945947428⟩, ⟨false, 3645857917945947429⟩⟩

private theorem sqN_bn_p51_eq :
    sqN_bn_p51 = sqrtCheckedF (DInterval.ofNat specTight_bn_p51.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p51 : ProbSlabCache :=
  { n := 10, pL := ⟨51, 100⟩, pU := ⟨52, 100⟩,
    massTbl := [(⟨false, 748535002928766⟩, ⟨false, 919942197158331⟩), (⟨false, 8109129198394970⟩, ⟨false, 9574908582668350⟩), (⟨false, 39532004842175460⟩, ⟨false, 44845745300456850⟩), (⟨false, 114203569544062560⟩, ⟨false, 124469823691063800⟩), (⟨false, 216510933927285270⟩, ⟨false, 226712893151580570⟩), (⟨false, 281464214105470788⟩, ⟨false, 283159776752586216⟩), (⟨false, 245597765550712470⟩, ⟨false, 254099637734105940⟩), (⟨false, 146069808082639440⟩, ⟨false, 157299775740160800⟩), (⟨false, 57011940399601620⟩, ⟨false, 63903033894440295⟩), (⟨false, 13186435194465680⟩, ⟨false, 15384063715328220⟩), (⟨false, 1372465703913775⟩, ⟨false, 1666606902493891⟩)],
    cumHiTbl := [⟨false, 919942197158331⟩, ⟨false, 10494850779826681⟩, ⟨false, 55340596080283531⟩, ⟨false, 179810419771347331⟩, ⟨false, 406523312922927901⟩, ⟨false, 689683089675514117⟩, ⟨false, 935280855226226797⟩, ⟨false, 1081350663308866357⟩, ⟨false, 1138362603708468022⟩, ⟨false, 1151549038902933722⟩, ⟨false, 1152921504606847498⟩],
    cdfMidTbl := [⟨⟨false, 830265755774502⟩, ⟨false, 830265755774504⟩⟩, ⟨⟨false, 9646489760390352⟩, ⟨false, 9646489760390364⟩⟩, ⟨⟨false, 51773498277291882⟩, ⟨false, 51773498277291939⟩⟩, ⟨⟨false, 171060972565700322⟩, ⟨false, 171060972565700499⟩⟩, ⟨⟨false, 392726614220191272⟩, ⟨false, 392726614220191659⟩⟩, ⟨⟨false, 675178916369625192⟩, ⟨false, 675178916369625831⟩⟩, ⟨⟨false, 925115231845498722⟩, ⟨false, 925115231845499571⟩⟩, ⟨⟨false, 1076770256847059682⟩, ⟨false, 1076770256847060651⟩⟩, ⟨⟨false, 1137158662421134872⟩, ⟨false, 1137158662421135886⟩⟩, ⟨⟨false, 1151408389280538632⟩, ⟨false, 1151408389280539666⟩⟩, ⟨⟨false, 1152921504606846455⟩, ⟨false, 1152921504606847490⟩⟩] }

private theorem rc0_bn_p51_eq :
    rc0_bn_p51 = buildProbSlabCache specTight_bn_p51.n
      specTight_bn_p51.rootBoxShift.pL specTight_bn_p51.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p51_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_1 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 0
      specTight_bn_p51.rootBoxShift t_bn_p51_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_2 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 1
      specTight_bn_p51.rootBoxShift t_bn_p51_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_3 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 2
      specTight_bn_p51.rootBoxShift t_bn_p51_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_4 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 3
      specTight_bn_p51.rootBoxShift t_bn_p51_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_5 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 130564908482777964⟩), (true, ⟨false, 130564908482777964⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 70615277501770018⟩), (true, ⟨false, 29434557297924109⟩)], [(false, ⟨false, 69886178565975162⟩), (false, ⟨false, 69768684704993420⟩), (false, ⟨false, 69749605777613992⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59339834108988674⟩), (true, ⟨false, 98685894572574202⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 135842789324266590⟩), (true, ⟨false, 135842789324266590⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70615277501770018⟩), (true, ⟨false, 29434557297924109⟩)], [(false, ⟨false, 69886178565975162⟩), (false, ⟨false, 69768684704993420⟩), (false, ⟨false, 69749605777613992⟩)], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59339834108988674⟩), (true, ⟨false, 98685894572574202⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))))) .leafJointInward)

private theorem ok_bn_p51_5 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 4
      specTight_bn_p51.rootBoxShift t_bn_p51_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_6 : SlimCountTree1011 :=
  (.split 3 (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 130564908482777964⟩), (true, ⟨false, 130564908482777964⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 130564908482777964⟩), (true, ⟨false, 130564908482777964⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))

private theorem ok_bn_p51_6 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413737, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ } t_bn_p51_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_7 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 135842789324266590⟩), (true, ⟨false, 135842789324266590⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88122555647664973⟩), (true, ⟨false, 55857651380159102⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78010238572693660⟩), (true, ⟨false, 40826750143159671⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76186460216676985⟩), (true, ⟨false, 105527101259861682⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65690383863762746⟩), (true, ⟨false, 100703750898715439⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65690383863762746⟩), (true, ⟨false, 100703750898715439⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84781242626069596⟩), (true, ⟨false, 52610595992274539⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74441464374538303⟩), (true, ⟨false, 37492410254560704⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74169184805774539⟩), (true, ⟨false, 102986921148143052⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 63839097598395830⟩), (true, ⟨false, 98228506327704421⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63839097598395830⟩), (true, ⟨false, 98228506327704421⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))))) (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67229230896728098⟩), (true, ⟨false, 26361566727735271⟩)], [(false, ⟨false, 66797643078714503⟩), (false, ⟨false, 66723447533978043⟩), (false, ⟨false, 66710627937498396⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54868745996059791⟩), (true, ⟨false, 11735067595852353⟩)], [(false, ⟨false, 53038733263291521⟩), (false, ⟨false, 52493552454571931⟩), (false, ⟨false, 52325555008205252⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63646228962879125⟩), (true, ⟨false, 22946154607035612⟩)], [(false, ⟨false, 62921887468497236⟩), (false, ⟨false, 62787437787825501⟩), (false, ⟨false, 62762250214987905⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50599719199014608⟩), (true, ⟨false, 8231346008918474⟩)], [(false, ⟨false, 48395580663496776⟩), (false, ⟨false, 47643124165486541⟩), (false, ⟨false, 47373665534815066⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67229230896728098⟩), (true, ⟨false, 26361566727735271⟩)], [(false, ⟨false, 66797643078714503⟩), (false, ⟨false, 66723447533978043⟩), (false, ⟨false, 66710627937498396⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54868745996059791⟩), (true, ⟨false, 11735067595852353⟩)], [(false, ⟨false, 53038733263291521⟩), (false, ⟨false, 52493552454571931⟩), (false, ⟨false, 52325555008205252⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63646228962879125⟩), (true, ⟨false, 22946154607035612⟩)], [(false, ⟨false, 62921887468497236⟩), (false, ⟨false, 62787437787825501⟩), (false, ⟨false, 62762250214987905⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50599719199014608⟩), (true, ⟨false, 8231346008918474⟩)], [(false, ⟨false, 48395580663496776⟩), (false, ⟨false, 47643124165486541⟩), (false, ⟨false, 47373665534815066⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55593143635591021⟩), (true, ⟨false, 95612750914735643⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 2225575582093708⟩), (true, ⟨false, 57911725283110919⟩)], [(false, ⟨false, 1064897873432224⟩), (true, ⟨false, 55958821062188979⟩), (false, ⟨false, 483907432709363⟩), (true, ⟨false, 55347197847708290⟩), (false, ⟨false, 295831761392857⟩), (true, ⟨false, 55149220914595306⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53896433319655770⟩), (true, ⟨false, 93198181636930195⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1211401601839930⟩), (true, ⟨false, 55546624563919869⟩)], [(false, ⟨false, 288820647⟩), (true, ⟨false, 53849975644417721⟩), (false, ⟨false, 67⟩), (true, ⟨false, 53849975239905096⟩), (false, ⟨false, 0⟩), (true, ⟨false, 53849975239905001⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 55593143635591021⟩), (true, ⟨false, 95612750914735643⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18460203984377336⟩), (true, ⟨false, 33606557293281557⟩)], [(false, ⟨false, 17411528338566869⟩), (true, ⟨false, 32752953271109560⟩), (false, ⟨false, 16774003636475720⟩), (true, ⟨false, 32248252912060623⟩), (false, ⟨false, 16362236080551224⟩), (true, ⟨false, 31919221357731408⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 15254760961183902⟩), (true, ⟨false, 67375826687614379⟩)], [(true, ⟨false, 67211999232726464⟩), (true, ⟨false, 67179662844608685⟩), (true, ⟨false, 67173269561058298⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 7661690974695345⟩), (true, ⟨false, 61899259777943581⟩)], [(true, ⟨false, 60921601974617595⟩), (true, ⟨false, 60675488407249488⟩), (true, ⟨false, 60612681092477848⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 16279724503916675⟩), (true, ⟨false, 68011938301860425⟩)], [(true, ⟨false, 67583912857097901⟩), (true, ⟨false, 67500402741993196⟩), (true, ⟨false, 67484036858114673⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 2225575582093708⟩), (true, ⟨false, 57911725283110919⟩)], [(false, ⟨false, 1064897873432224⟩), (true, ⟨false, 55958821062188979⟩), (false, ⟨false, 483907432709363⟩), (true, ⟨false, 55347197847708290⟩), (false, ⟨false, 295831761392857⟩), (true, ⟨false, 55149220914595306⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 53896433319655770⟩), (true, ⟨false, 93198181636930195⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 16641833072252877⟩), (true, ⟨false, 67630497586727890⟩)], [(true, ⟨false, 67248865066480736⟩), (true, ⟨false, 67174718790478722⟩), (true, ⟨false, 67160253387492075⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1211401601839930⟩), (true, ⟨false, 55546624563919869⟩)], [(false, ⟨false, 288820647⟩), (true, ⟨false, 53849975644417721⟩), (false, ⟨false, 67⟩), (true, ⟨false, 53849975239905096⟩), (false, ⟨false, 0⟩), (true, ⟨false, 53849975239905001⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))))

private theorem ok_bn_p51_7 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨413737, 4000000⟩, lamU := ⟨827474, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ } t_bn_p51_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_8 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88122555647664973⟩), (true, ⟨false, 55857651380159102⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78010238572693660⟩), (true, ⟨false, 40826750143159671⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 76186460216676985⟩), (true, ⟨false, 105527101259861682⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76186460216676985⟩), (true, ⟨false, 105527101259861682⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 36693057736994003⟩), (true, ⟨false, 49173094523659740⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32491354807236576⟩), (true, ⟨false, 79896203106672224⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 35609206793126851⟩), (true, ⟨false, 47753204755193695⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 31809731889173404⟩), (true, ⟨false, 78753968966808281⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 65690383863762746⟩), (true, ⟨false, 100703750898715439⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84781242626069596⟩), (true, ⟨false, 52610595992274539⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74441464374538303⟩), (true, ⟨false, 37492410254560704⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 74169184805774539⟩), (true, ⟨false, 102986921148143052⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74169184805774539⟩), (true, ⟨false, 102986921148143052⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34475225477448656⟩), (true, ⟨false, 46316662539914581⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 31085608432735608⟩), (true, ⟨false, 77566767725728776⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 33290073923760471⟩), (true, ⟨false, 44832584103037460⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 30319339662963789⟩), (true, ⟨false, 76334619782056253⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 63839097598395830⟩), (true, ⟨false, 98228506327704421⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88122555647664973⟩), (true, ⟨false, 55857651380159102⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78010238572693660⟩), (true, ⟨false, 40826750143159671⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76186460216676985⟩), (true, ⟨false, 105527101259861682⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65690383863762746⟩), (true, ⟨false, 100703750898715439⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84781242626069596⟩), (true, ⟨false, 52610595992274539⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74441464374538303⟩), (true, ⟨false, 37492410254560704⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74169184805774539⟩), (true, ⟨false, 102986921148143052⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63839097598395830⟩), (true, ⟨false, 98228506327704421⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))))

private theorem ok_bn_p51_8 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨827474, 8000000⟩, lamU := ⟨1241211, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ } t_bn_p51_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_9 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67229230896728098⟩), (true, ⟨false, 26361566727735271⟩)], [(false, ⟨false, 66797643078714503⟩), (false, ⟨false, 66723447533978043⟩), (false, ⟨false, 66710627937498396⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54868745996059791⟩), (true, ⟨false, 11735067595852353⟩)], [(false, ⟨false, 53038733263291521⟩), (false, ⟨false, 52493552454571931⟩), (false, ⟨false, 52325555008205252⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63646228962879125⟩), (true, ⟨false, 22946154607035612⟩)], [(false, ⟨false, 62921887468497236⟩), (false, ⟨false, 62787437787825501⟩), (false, ⟨false, 62762250214987905⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50599719199014608⟩), (true, ⟨false, 8231346008918474⟩)], [(false, ⟨false, 48395580663496776⟩), (false, ⟨false, 47643124165486541⟩), (false, ⟨false, 47373665534815066⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 67229230896728098⟩), (true, ⟨false, 26361566727735271⟩)], [(false, ⟨false, 66797643078714503⟩), (false, ⟨false, 66723447533978043⟩), (false, ⟨false, 66710627937498396⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67229230896728098⟩), (true, ⟨false, 26361566727735271⟩)], [(false, ⟨false, 66797643078714503⟩), (false, ⟨false, 66723447533978043⟩), (false, ⟨false, 66710627937498396⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 54868745996059791⟩), (true, ⟨false, 11735067595852353⟩)], [(false, ⟨false, 53038733263291521⟩), (false, ⟨false, 52493552454571931⟩), (false, ⟨false, 52325555008205252⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 63646228962879125⟩), (true, ⟨false, 22946154607035612⟩)], [(false, ⟨false, 62921887468497236⟩), (false, ⟨false, 62787437787825501⟩), (false, ⟨false, 62762250214987905⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63646228962879125⟩), (true, ⟨false, 22946154607035612⟩)], [(false, ⟨false, 62921887468497236⟩), (false, ⟨false, 62787437787825501⟩), (false, ⟨false, 62762250214987905⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 50599719199014608⟩), (true, ⟨false, 8231346008918474⟩)], [(false, ⟨false, 48395580663496776⟩), (false, ⟨false, 47643124165486541⟩), (false, ⟨false, 47373665534815066⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18460203984377336⟩), (true, ⟨false, 33606557293281557⟩)], [(false, ⟨false, 17411528338566869⟩), (true, ⟨false, 32752953271109560⟩), (false, ⟨false, 16774003636475720⟩), (true, ⟨false, 32248252912060623⟩), (false, ⟨false, 16362236080551224⟩), (true, ⟨false, 31919221357731408⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 15254760961183902⟩), (true, ⟨false, 67375826687614379⟩)], [(true, ⟨false, 67211999232726464⟩), (true, ⟨false, 67179662844608685⟩), (true, ⟨false, 67173269561058298⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 7661690974695345⟩), (true, ⟨false, 61899259777943581⟩)], [(true, ⟨false, 60921601974617595⟩), (true, ⟨false, 60675488407249488⟩), (true, ⟨false, 60612681092477848⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 16279724503916675⟩), (true, ⟨false, 68011938301860425⟩)], [(true, ⟨false, 67583912857097901⟩), (true, ⟨false, 67500402741993196⟩), (true, ⟨false, 67484036858114673⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18460203984377336⟩), (true, ⟨false, 33606557293281557⟩)], [(false, ⟨false, 17411528338566869⟩), (true, ⟨false, 32752953271109560⟩), (false, ⟨false, 16774003636475720⟩), (true, ⟨false, 32248252912060623⟩), (false, ⟨false, 16362236080551224⟩), (true, ⟨false, 31919221357731408⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17845028344133635⟩), (true, ⟨false, 69859736005993353⟩)], [(true, ⟨false, 69539270861163097⟩), (true, ⟨false, 69478942372302168⟩), (true, ⟨false, 69467547320915767⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 2225575582093708⟩), (true, ⟨false, 57911725283110919⟩)], [(false, ⟨false, 1064897873432224⟩), (true, ⟨false, 55958821062188979⟩), (false, ⟨false, 483907432709363⟩), (true, ⟨false, 55347197847708290⟩), (false, ⟨false, 295831761392857⟩), (true, ⟨false, 55149220914595306⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 15662437580544721⟩), (true, ⟨false, 66871303208951869⟩)], [(true, ⟨false, 66410857709730334⟩), (true, ⟨false, 66319494341844576⟩), (true, ⟨false, 66301271184106412⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 15002471464012559⟩), (true, ⟨false, 65684357976235639⟩)], [(true, ⟨false, 65187458635331749⟩), (true, ⟨false, 65087033649416500⟩), (true, ⟨false, 65066621941564870⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 16641833072252877⟩), (true, ⟨false, 67630497586727890⟩)], [(true, ⟨false, 67248865066480736⟩), (true, ⟨false, 67174718790478722⟩), (true, ⟨false, 67160253387492075⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1211401601839930⟩), (true, ⟨false, 55546624563919869⟩)], [(false, ⟨false, 288820647⟩), (true, ⟨false, 53849975644417721⟩), (false, ⟨false, 67⟩), (true, ⟨false, 53849975239905096⟩), (false, ⟨false, 0⟩), (true, ⟨false, 53849975239905001⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 55593143635591021⟩), (true, ⟨false, 95612750914735643⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 55593143635591021⟩), (true, ⟨false, 95612750914735643⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 2225575582093708⟩), (true, ⟨false, 57911725283110919⟩)], [(false, ⟨false, 1064897873432224⟩), (true, ⟨false, 55958821062188979⟩), (false, ⟨false, 483907432709363⟩), (true, ⟨false, 55347197847708290⟩), (false, ⟨false, 295831761392857⟩), (true, ⟨false, 55149220914595306⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 53896433319655770⟩), (true, ⟨false, 93198181636930195⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53896433319655770⟩), (true, ⟨false, 93198181636930195⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1211401601839930⟩), (true, ⟨false, 55546624563919869⟩)], [(false, ⟨false, 288820647⟩), (true, ⟨false, 53849975644417721⟩), (false, ⟨false, 67⟩), (true, ⟨false, 53849975239905096⟩), (false, ⟨false, 0⟩), (true, ⟨false, 53849975239905001⟩)], .emptySharpBox⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p51_9 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨1241211, 8000000⟩, lamU := ⟨1654948, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ } t_bn_p51_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_10 : SlimCountTree1011 := .split 1 t_bn_p51_8 t_bn_p51_9

private theorem ok_bn_p51_10 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨413737, 4000000⟩, lamU := ⟨827474, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ } t_bn_p51_10 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨827474, 8000000⟩, lamU := ⟨1241211, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨1241211, 8000000⟩, lamU := ⟨1654948, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_8 ok_bn_p51_9

private def t_bn_p51_11 : SlimCountTree1011 := .split 3 t_bn_p51_7 t_bn_p51_10

private theorem ok_bn_p51_11 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨413737, 4000000⟩, lamU := ⟨827474, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ } t_bn_p51_11 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨413737, 4000000⟩, lamU := ⟨827474, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨413737, 4000000⟩, lamU := ⟨827474, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_7 ok_bn_p51_10

private def t_bn_p51_12 : SlimCountTree1011 := .split 1 t_bn_p51_6 t_bn_p51_11

private theorem ok_bn_p51_12 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413737, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ } t_bn_p51_12 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413737, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨413737, 4000000⟩, lamU := ⟨827474, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_6 ok_bn_p51_11

private def t_bn_p51_13 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 130564908482777964⟩), (true, ⟨false, 130564908482777964⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 91262138876021097⟩), (true, ⟨false, 59278316099403757⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80102641832195309⟩), (true, ⟨false, 108823134819240225⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 135842789324266590⟩), (true, ⟨false, 135842789324266590⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 70615277501770018⟩), (true, ⟨false, 29434557297924109⟩)], [(false, ⟨false, 69886178565975162⟩), (false, ⟨false, 69768684704993420⟩), (false, ⟨false, 69749605777613992⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70615277501770018⟩), (true, ⟨false, 29434557297924109⟩)], [(false, ⟨false, 69886178565975162⟩), (false, ⟨false, 69768684704993420⟩), (false, ⟨false, 69749605777613992⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55593143635591021⟩), (true, ⟨false, 95612750914735643⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 2225575582093708⟩), (true, ⟨false, 57911725283110919⟩)], [(false, ⟨false, 1064897873432224⟩), (true, ⟨false, 55958821062188979⟩), (false, ⟨false, 483907432709363⟩), (true, ⟨false, 55347197847708290⟩), (false, ⟨false, 295831761392857⟩), (true, ⟨false, 55149220914595306⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53896433319655770⟩), (true, ⟨false, 93198181636930195⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1211401601839930⟩), (true, ⟨false, 55546624563919869⟩)], [(false, ⟨false, 288820647⟩), (true, ⟨false, 53849975644417721⟩), (false, ⟨false, 67⟩), (true, ⟨false, 53849975239905096⟩), (false, ⟨false, 0⟩), (true, ⟨false, 53849975239905001⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 59339834108988674⟩), (true, ⟨false, 98685894572574202⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59339834108988674⟩), (true, ⟨false, 98685894572574202⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))))

private theorem ok_bn_p51_13 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413737, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ } t_bn_p51_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_14 : SlimCountTree1011 := .split 3 t_bn_p51_12 t_bn_p51_13

private theorem ok_bn_p51_14 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413737, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ } t_bn_p51_14 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413737, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413737, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_12 ok_bn_p51_13

private def t_bn_p51_15 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p51_15 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨413737, 2000000⟩, lamU := ⟨827474, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ } t_bn_p51_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_16 : SlimCountTree1011 := .split 1 t_bn_p51_14 t_bn_p51_15

private theorem ok_bn_p51_16 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      specTight_bn_p51.rootBoxShift t_bn_p51_16 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413737, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨413737, 2000000⟩, lamU := ⟨827474, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨82267, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_14 ok_bn_p51_15

private def t_bn_p51_17 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 130564908482777964⟩), (true, ⟨false, 130564908482777964⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 135842789324266590⟩), (true, ⟨false, 135842789324266590⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 70615277501770018⟩), (true, ⟨false, 29434557297924109⟩)], [(false, ⟨false, 69886178565975162⟩), (false, ⟨false, 69768684704993420⟩), (false, ⟨false, 69749605777613992⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70615277501770018⟩), (true, ⟨false, 29434557297924109⟩)], [(false, ⟨false, 69886178565975162⟩), (false, ⟨false, 69768684704993420⟩), (false, ⟨false, 69749605777613992⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55593143635591021⟩), (true, ⟨false, 95612750914735643⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 2225575582093708⟩), (true, ⟨false, 57911725283110919⟩)], [(false, ⟨false, 1064897873432224⟩), (true, ⟨false, 55958821062188979⟩), (false, ⟨false, 483907432709363⟩), (true, ⟨false, 55347197847708290⟩), (false, ⟨false, 295831761392857⟩), (true, ⟨false, 55149220914595306⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53896433319655770⟩), (true, ⟨false, 93198181636930195⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1211401601839930⟩), (true, ⟨false, 55546624563919869⟩)], [(false, ⟨false, 288820647⟩), (true, ⟨false, 53849975644417721⟩), (false, ⟨false, 67⟩), (true, ⟨false, 53849975239905096⟩), (false, ⟨false, 0⟩), (true, ⟨false, 53849975239905001⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55593143635591021⟩), (true, ⟨false, 95612750914735643⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 2225575582093708⟩), (true, ⟨false, 57911725283110919⟩)], [(false, ⟨false, 1064897873432224⟩), (true, ⟨false, 55958821062188979⟩), (false, ⟨false, 483907432709363⟩), (true, ⟨false, 55347197847708290⟩), (false, ⟨false, 295831761392857⟩), (true, ⟨false, 55149220914595306⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53896433319655770⟩), (true, ⟨false, 93198181636930195⟩)], [], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1211401601839930⟩), (true, ⟨false, 55546624563919869⟩)], [(false, ⟨false, 288820647⟩), (true, ⟨false, 53849975644417721⟩), (false, ⟨false, 67⟩), (true, ⟨false, 53849975239905096⟩), (false, ⟨false, 0⟩), (true, ⟨false, 53849975239905001⟩)], .emptySharpBox⟩, [], [], 0, false⟩))))))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 135842789324266590⟩), (true, ⟨false, 135842789324266590⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)

private theorem ok_bn_p51_17 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 6
      specTight_bn_p51.rootBoxShift t_bn_p51_17 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_18 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_18 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 7
      specTight_bn_p51.rootBoxShift t_bn_p51_18 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_19 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_19 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 8
      specTight_bn_p51.rootBoxShift t_bn_p51_19 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_20 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_20 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 9
      specTight_bn_p51.rootBoxShift t_bn_p51_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_21 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_21 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 10
      specTight_bn_p51.rootBoxShift t_bn_p51_21 = true := by
  prawitz_kernel_rfl

private def roots_bn_p51 : List SlimCountTree1011 :=
  [t_bn_p51_1, t_bn_p51_2, t_bn_p51_3, t_bn_p51_4, t_bn_p51_5, t_bn_p51_16, t_bn_p51_17, t_bn_p51_18, t_bn_p51_19, t_bn_p51_20, t_bn_p51_21]

private theorem roots_bn_p51_ok :
    checkSlimCountForest1011Fast specTight_bn_p51 roots_bn_p51 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p51_eq rc0_bn_p51_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p51_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p51_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p51_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p51_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p51_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p51_16
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p51_17
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p51_18
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p51_19
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p51_20
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p51_21
    (by decide))))))))))))

theorem bn_p51_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p51 P H) :
    Real.sqrt (spec_bn_p51.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p51.n H - gaussianCDF (H / Real.sqrt (spec_bn_p51.n : ℝ))) ≤
      spec_bn_p51.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_bn_p51) (checkScalarTightSpec_sound tight_bn_p51_ok hyp) roots_bn_p51_ok

theorem bn_p51_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p51 P H) :
    Real.sqrt (spec_bn_p51.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p51.n H - gaussianCDF (H / Real.sqrt (spec_bn_p51.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_bn_p51) (checkScalarTightSpec_sound tight_bn_p51_ok hyp) (by prawitz_kernel_rfl) roots_bn_p51_ok

end BerryEsseen.Data.Compact10To11.N10

end
