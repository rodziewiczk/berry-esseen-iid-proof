module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N10

@[expose] def spec_b0_p51 : FiniteCountSpec :=
  { n := 10, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨51, 100⟩, pU := ⟨52, 100⟩,
    lamMax := ⟨11101, 40000⟩, d0 := ⟨111089, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨2, 1⟩, rPos := ⟨19, 10⟩,
    outer0 := ⟨3239, 6250⟩, outer1 := ⟨124207, 250000⟩,
    hMinus := ⟨196087, 125000⟩, hPlus := ⟨196087, 125000⟩,
    dCap := ⟨141199, 125000⟩,
    bCharge := ⟨188257, 1000000⟩, gCharge := ⟨847371, 100000⟩, hCharge := ⟨3391897, 1000000⟩,
    gapA := ⟨775781, 1000000⟩, gapB := ⟨71799, 100000⟩,
    quads := [
    { a := ⟨false, 753263, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 9237, 100000⟩, ⟨false, 35643, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p51 : FiniteCountSpec :=
  { spec_b0_p51 with rhoLo := ⟨1000600140, 1000000000⟩, thetaHiOpt := (some ⟨49173815, 1000000000⟩) }

private theorem tight_b0_p51_ok :
    checkScalarTightSpec spec_b0_p51 ⟨1000600140, 1000000000⟩ ⟨1000600140, 1000000000⟩
      (some ⟨49173815, 1000000000⟩) [⟨13503808, 1000000000⟩, ⟨12932938, 1000000000⟩, ⟨12909508, 1000000000⟩, ⟨12908546, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p51 : Option DInterval := some ⟨⟨false, 3645857917945947428⟩, ⟨false, 3645857917945947429⟩⟩

private theorem sqN_b0_p51_eq :
    sqN_b0_p51 = sqrtCheckedF (DInterval.ofNat specTight_b0_p51.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p51 : ProbSlabCache :=
  { n := 10, pL := ⟨51, 100⟩, pU := ⟨52, 100⟩,
    massTbl := [(⟨false, 748535002928766⟩, ⟨false, 919942197158331⟩), (⟨false, 8109129198394970⟩, ⟨false, 9574908582668350⟩), (⟨false, 39532004842175460⟩, ⟨false, 44845745300456850⟩), (⟨false, 114203569544062560⟩, ⟨false, 124469823691063800⟩), (⟨false, 216510933927285270⟩, ⟨false, 226712893151580570⟩), (⟨false, 281464214105470788⟩, ⟨false, 283159776752586216⟩), (⟨false, 245597765550712470⟩, ⟨false, 254099637734105940⟩), (⟨false, 146069808082639440⟩, ⟨false, 157299775740160800⟩), (⟨false, 57011940399601620⟩, ⟨false, 63903033894440295⟩), (⟨false, 13186435194465680⟩, ⟨false, 15384063715328220⟩), (⟨false, 1372465703913775⟩, ⟨false, 1666606902493891⟩)],
    cumHiTbl := [⟨false, 919942197158331⟩, ⟨false, 10494850779826681⟩, ⟨false, 55340596080283531⟩, ⟨false, 179810419771347331⟩, ⟨false, 406523312922927901⟩, ⟨false, 689683089675514117⟩, ⟨false, 935280855226226797⟩, ⟨false, 1081350663308866357⟩, ⟨false, 1138362603708468022⟩, ⟨false, 1151549038902933722⟩, ⟨false, 1152921504606847498⟩],
    cdfMidTbl := [⟨⟨false, 830265755774502⟩, ⟨false, 830265755774504⟩⟩, ⟨⟨false, 9646489760390352⟩, ⟨false, 9646489760390364⟩⟩, ⟨⟨false, 51773498277291882⟩, ⟨false, 51773498277291939⟩⟩, ⟨⟨false, 171060972565700322⟩, ⟨false, 171060972565700499⟩⟩, ⟨⟨false, 392726614220191272⟩, ⟨false, 392726614220191659⟩⟩, ⟨⟨false, 675178916369625192⟩, ⟨false, 675178916369625831⟩⟩, ⟨⟨false, 925115231845498722⟩, ⟨false, 925115231845499571⟩⟩, ⟨⟨false, 1076770256847059682⟩, ⟨false, 1076770256847060651⟩⟩, ⟨⟨false, 1137158662421134872⟩, ⟨false, 1137158662421135886⟩⟩, ⟨⟨false, 1151408389280538632⟩, ⟨false, 1151408389280539666⟩⟩, ⟨⟨false, 1152921504606846455⟩, ⟨false, 1152921504606847490⟩⟩] }

private theorem rc0_b0_p51_eq :
    rc0_b0_p51 = buildProbSlabCache specTight_b0_p51.n
      specTight_b0_p51.rootBoxShift.pL specTight_b0_p51.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p51_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_1 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 0
      specTight_b0_p51.rootBoxShift t_b0_p51_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_2 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 1
      specTight_b0_p51.rootBoxShift t_b0_p51_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_3 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 2
      specTight_b0_p51.rootBoxShift t_b0_p51_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_4 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 3
      specTight_b0_p51.rootBoxShift t_b0_p51_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_5 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 69900699036193097⟩), (true, ⟨false, 89986041000103100⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) .leafJointInward))

private theorem ok_b0_p51_5 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 4
      specTight_b0_p51.rootBoxShift t_b0_p51_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_6 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 78904680641588447⟩), (true, ⟨false, 56514130709246137⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76874786853647420⟩), (true, ⟨false, 54237646078122887⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 30703100771553868⟩), (true, ⟨false, 17453243656262525⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 27320460595413972⟩), (true, ⟨false, 14106285879981218⟩)], [(false, ⟨false, 26802305335643784⟩), (true, ⟨false, 14033417916524127⟩), (false, ⟨false, 26619287508062154⟩), (true, ⟨false, 13961257889893651⟩), (false, ⟨false, 26546296895087372⟩), (true, ⟨false, 13925896857939215⟩)], .emptyVarId⟩, [], [], 0, false⟩))))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 69900699036193097⟩), (true, ⟨false, 89986041000103100⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67601810286019345⟩), (true, ⟨false, 87942443043246765⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 28502629668843445⟩), (true, ⟨false, 39763207593935520⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24263832966548779⟩), (true, ⟨false, 64167963014716681⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 26368138268601481⟩), (true, ⟨false, 36984989858821093⟩)], [], (.ownSingle 8)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 22786772216374050⟩), (true, ⟨false, 61829772997714030⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))))))

private theorem ok_b0_p51_6 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨11101, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ } t_b0_p51_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_7 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 88559095525954636⟩), (true, ⟨false, 76102978679305888⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82838225159183418⟩), (true, ⟨false, 93823609648871173⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85732288220125121⟩), (true, ⟨false, 73234189250326595⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80458080969115665⟩), (true, ⟨false, 91231516761430723⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99783816552100956⟩), (true, ⟨false, 99783816552100956⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 98381970703294431⟩), (true, ⟨false, 98381970703294431⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 98381970703294431⟩), (true, ⟨false, 98381970703294431⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 97055201970783260⟩), (true, ⟨false, 97055201970783260⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 97055201970783260⟩), (true, ⟨false, 97055201970783260⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 99783816552100956⟩), (true, ⟨false, 99783816552100956⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 97097689303511382⟩), (true, ⟨false, 97097689303511382⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 95693236819203728⟩), (true, ⟨false, 95693236819203728⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 95693236819203728⟩), (true, ⟨false, 95693236819203728⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 94296367247911517⟩), (true, ⟨false, 94296367247911517⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 94296367247911517⟩), (true, ⟨false, 94296367247911517⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 97097689303511382⟩), (true, ⟨false, 97097689303511382⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 0 (.split 2 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 81281377503297023⟩), (true, ⟨false, 63284798802181644⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 734548], [0, 0, 0, 2315346], [0, 0, 0, 3896144], [0, 0, 0, 5476942]⟩) (.active ⟨[0, 0, 0, 3994077], [0, 0, 0, 2413279], [0, 0, 0, 832481], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78586304275391857⟩), (true, ⟨false, 71708783593521814⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81355858725578833⟩), (true, ⟨false, 92441759407911143⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73202503317298524⟩), (true, ⟨false, 89321538199611068⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 82838225159183418⟩), (true, ⟨false, 93823609648871173⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 78378792099841747⟩), (true, ⟨false, 60333884137912962⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 704815], [0, 0, 0, 2296407], [0, 0, 0, 3887999], [0, 0, 0, 5479591]⟩) (.active ⟨[0, 0, 0, 4036903], [0, 0, 0, 2445311], [0, 0, 0, 853719], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75922637480190637⟩), (true, ⟨false, 68889341009888848⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 78985701764989325⟩), (true, ⟨false, 89856378807921850⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70974424819405228⟩), (true, ⟨false, 86781096952435383⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 80458080969115665⟩), (true, ⟨false, 91231516761430723⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))))

private theorem ok_b0_p51_7 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 160000⟩, lamU := ⟨11101, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ } t_b0_p51_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_8 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 76511917887373204⟩), (true, ⟨false, 53832730903569660⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76511917887373204⟩), (true, ⟨false, 53832730903569660⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 73506095574491595⟩), (true, ⟨false, 50801097489507695⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73506095574491595⟩), (true, ⟨false, 50801097489507695⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 30703100771553868⟩), (true, ⟨false, 17453243656262525⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 27320460595413972⟩), (true, ⟨false, 14106285879981218⟩)], [(false, ⟨false, 26802305335643784⟩), (true, ⟨false, 14033417916524127⟩), (false, ⟨false, 26619287508062154⟩), (true, ⟨false, 13961257889893651⟩), (false, ⟨false, 26546296895087372⟩), (true, ⟨false, 13925896857939215⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 60824456724245189⟩), (true, ⟨false, 30078535220366362⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11491374], [0, 0, 0, 10000222], [0, 0, 0, 8509071], [0, 0, 0, 7017919], [0, 0, 0, 5797092]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49106715963875351⟩), (true, ⟨false, 33085215908107397⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11460264], [0, 0, 0, 9969112], [0, 0, 0, 8477961], [0, 0, 0, 6986809], [0, 0, 0, 5925834]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 47634244131206705⟩), (true, ⟨false, 40701384211354921⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3601165], [0, 0, 0, 3129356], [0, 0, 0, 2657546], [0, 0, 0, 2185736], [0, 0, 0, 1880090]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 427566], [0, 0, 0, 899376], [0, 0, 0, 1205021]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 62908118133539788⟩), (true, ⟨false, 32458572095552463⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3645797], [0, 0, 0, 3173987], [0, 0, 0, 2702178], [0, 0, 0, 2230368], [0, 0, 0, 1846717]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 338725], [0, 0, 0, 810535], [0, 0, 0, 1194185]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 66863845162191830⟩), (true, ⟨false, 87495407228089259⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 65282387388975886⟩), (true, ⟨false, 86099202888585011⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 57584340461789559⟩), (true, ⟨false, 82763158413541237⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13985484], [0, 0, 0, 13233641], [0, 0, 0, 12481798], [0, 0, 0, 11729955], [0, 0, 0, 10978112]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 64757922157008928⟩), (true, ⟨false, 84992057470178318⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63188946582569942⟩), (true, ⟨false, 83601990504909456⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 55618621878586795⟩), (true, ⟨false, 80306978937245546⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13883792], [0, 0, 0, 13141818], [0, 0, 0, 12399844], [0, 0, 0, 11657870], [0, 0, 0, 10915896]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28502629668843445⟩), (true, ⟨false, 39763207593935520⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17497753], [0, 0, 0, 15994068], [0, 0, 0, 14490382], [0, 0, 0, 12986696], [0, 0, 0, 11483010]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 23459059820719957⟩), (true, ⟨false, 63508366353782363⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 11336625452311580⟩), (true, ⟨false, 55487908315920308⟩)], [(true, ⟨false, 55256871654160699⟩), (true, ⟨false, 55218839061059461⟩), (true, ⟨false, 55212556242860313⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 24263832966548779⟩), (true, ⟨false, 64167963014716681⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4504279], [0, 0, 0, 4266391], [0, 0, 0, 4028503], [0, 0, 0, 3790616], [0, 0, 0, 3552728]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 26368138268601481⟩), (true, ⟨false, 36984989858821093⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 21996581845958248⟩), (true, ⟨false, 61175556023008305⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10038240553324592⟩), (true, ⟨false, 53201891533059999⟩)], [(true, ⟨false, 52911771456215433⟩), (true, ⟨false, 52861675068855872⟩), (true, ⟨false, 52852989263357910⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 22786772216374050⟩), (true, ⟨false, 61829772997714030⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4470638], [0, 0, 0, 4235873], [0, 0, 0, 4001108], [0, 0, 0, 3766343], [0, 0, 0, 3531578]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 65282387388975886⟩), (true, ⟨false, 86099202888585011⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 57584340461789559⟩), (true, ⟨false, 82763158413541237⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 66863845162191830⟩), (true, ⟨false, 87495407228089259⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2506369], [0, 0, 0, 2268481], [0, 0, 0, 2030594], [0, 0, 0, 1792706], [0, 0, 0, 1554819]⟩) (.active ⟨[0, 0, 0, 578742], [0, 0, 0, 816630], [0, 0, 0, 1054518], [0, 0, 0, 1292406], [0, 0, 0, 1530294]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63188946582569942⟩), (true, ⟨false, 83601990504909456⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 55618621878586795⟩), (true, ⟨false, 80306978937245546⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 64757922157008928⟩), (true, ⟨false, 84992057470178318⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2499533], [0, 0, 0, 2264768], [0, 0, 0, 2030002], [0, 0, 0, 1795237], [0, 0, 0, 1560472]⟩) (.active ⟨[0, 0, 0, 587803], [0, 0, 0, 822568], [0, 0, 0, 1057333], [0, 0, 0, 1292098], [0, 0, 0, 1526863]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28502629668843445⟩), (true, ⟨false, 39763207593935520⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24263832966548779⟩), (true, ⟨false, 64167963014716681⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 26368138268601481⟩), (true, ⟨false, 36984989858821093⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 22786772216374050⟩), (true, ⟨false, 61829772997714030⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))))

private theorem ok_b0_p51_8 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨11101, 160000⟩, lamU := ⟨22202, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ } t_b0_p51_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_9 : SlimCountTree1011 := .split 1 t_b0_p51_7 t_b0_p51_8

private theorem ok_b0_p51_9 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨11101, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ } t_b0_p51_9 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 160000⟩, lamU := ⟨11101, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨11101, 160000⟩, lamU := ⟨22202, 160000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_7 ok_b0_p51_8

private def t_b0_p51_10 : SlimCountTree1011 := .split 3 t_b0_p51_6 t_b0_p51_9

private theorem ok_b0_p51_10 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨11101, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ } t_b0_p51_10 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨11101, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨11101, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_6 ok_b0_p51_9

private def t_b0_p51_11 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p51_11 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨11101, 80000⟩, lamU := ⟨22202, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ } t_b0_p51_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_12 : SlimCountTree1011 := .split 1 t_b0_p51_10 t_b0_p51_11

private theorem ok_b0_p51_12 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨11101, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ } t_b0_p51_12 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 80000⟩, lamU := ⟨11101, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨11101, 80000⟩, lamU := ⟨22202, 80000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_10 ok_b0_p51_11

private def t_b0_p51_13 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 99861105844695178⟩), (true, ⟨false, 99861105844695178⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102633578578188479⟩), (true, ⟨false, 102633578578188479⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76874786853647420⟩), (true, ⟨false, 54237646078122887⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 62364925737929499⟩), (true, ⟨false, 31905623083703926⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59141549798114243⟩), (true, ⟨false, 28720665091848334⟩)], [(false, ⟨false, 59075849971281094⟩), (false, ⟨false, 59069016704599405⟩), (false, ⟨false, 59068302797400518⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 78904680641588447⟩), (true, ⟨false, 56514130709246137⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67601810286019345⟩), (true, ⟨false, 87942443043246765⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51882945966741736⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 69900699036193097⟩), (true, ⟨false, 89986041000103100⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)

private theorem ok_b0_p51_13 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨11101, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ } t_b0_p51_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_14 : SlimCountTree1011 := .split 3 t_b0_p51_12 t_b0_p51_13

private theorem ok_b0_p51_14 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 5
      specTight_b0_p51.rootBoxShift t_b0_p51_14 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨11101, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 40000⟩, lamU := ⟨11101, 40000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨111089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_12 ok_b0_p51_13

private def t_b0_p51_15 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 102633578655120466⟩), (true, ⟨false, 102633578655120466⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78904680641588447⟩), (true, ⟨false, 56514130709246137⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 69900699036193097⟩), (true, ⟨false, 89986041000103100⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28502629668843445⟩), (true, ⟨false, 39763207593935520⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24263832966548779⟩), (true, ⟨false, 64167963014716681⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 26368138268601481⟩), (true, ⟨false, 36984989858821093⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 22786772216374050⟩), (true, ⟨false, 61829772997714030⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 102633578655120466⟩), (true, ⟨false, 102633578655120466⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102633578655120466⟩), (true, ⟨false, 102633578655120466⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 78904680641588447⟩), (true, ⟨false, 56514130709246137⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67601810286019345⟩), (true, ⟨false, 87942443043246765⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51882945966741736⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 69900699036193097⟩), (true, ⟨false, 89986041000103100⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))) .leafJointInward) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p51_15 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 6
      specTight_b0_p51.rootBoxShift t_b0_p51_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_16 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_16 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 7
      specTight_b0_p51.rootBoxShift t_b0_p51_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_17 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_17 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 8
      specTight_b0_p51.rootBoxShift t_b0_p51_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_18 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_18 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 9
      specTight_b0_p51.rootBoxShift t_b0_p51_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_19 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_19 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 10
      specTight_b0_p51.rootBoxShift t_b0_p51_19 = true := by
  prawitz_kernel_rfl

private def roots_b0_p51 : List SlimCountTree1011 :=
  [t_b0_p51_1, t_b0_p51_2, t_b0_p51_3, t_b0_p51_4, t_b0_p51_5, t_b0_p51_14, t_b0_p51_15, t_b0_p51_16, t_b0_p51_17, t_b0_p51_18, t_b0_p51_19]

private theorem roots_b0_p51_ok :
    checkSlimCountForest1011Fast specTight_b0_p51 roots_b0_p51 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p51_eq rc0_b0_p51_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p51_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p51_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p51_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p51_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p51_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p51_14
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p51_15
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p51_16
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p51_17
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p51_18
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p51_19
    (by decide))))))))))))

theorem b0_p51_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p51 P H) :
    Real.sqrt (spec_b0_p51.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p51.n H - gaussianCDF (H / Real.sqrt (spec_b0_p51.n : ℝ))) ≤
      spec_b0_p51.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p51) (checkScalarTightSpec_sound tight_b0_p51_ok hyp) roots_b0_p51_ok

theorem b0_p51_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p51 P H) :
    Real.sqrt (spec_b0_p51.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p51.n H - gaussianCDF (H / Real.sqrt (spec_b0_p51.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p51) (checkScalarTightSpec_sound tight_b0_p51_ok hyp) (by prawitz_kernel_rfl) roots_b0_p51_ok

end BerryEsseen.Data.Compact10To11.N10

end
