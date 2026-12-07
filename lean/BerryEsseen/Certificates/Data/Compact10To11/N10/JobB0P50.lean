module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N10

@[expose] def spec_b0_p50 : FiniteCountSpec :=
  { n := 10, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨50, 100⟩, pU := ⟨51, 100⟩,
    lamMax := ⟨144687, 500000⟩, d0 := ⟨118861, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨2, 1⟩, rPos := ⟨2, 1⟩,
    outer0 := ⟨530281, 1000000⟩, outer1 := ⟨540281, 1000000⟩,
    hMinus := ⟨1570921, 1000000⟩, hPlus := ⟨1570921, 1000000⟩,
    dCap := ⟨141199, 125000⟩,
    bCharge := ⟨29677, 200000⟩, gCharge := ⟨8255127, 1000000⟩, hCharge := ⟨3390789, 1000000⟩,
    gapA := ⟨73983, 100000⟩, gapB := ⟨22519, 31250⟩,
    quads := [
    { a := ⟨false, 75327, 100000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 76759, 1000000⟩, ⟨false, 57917, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p50 : FiniteCountSpec :=
  { spec_b0_p50 with rhoLo := ⟨1, 1⟩, thetaHiOpt := (some ⟨49548793, 1000000000⟩) }

private theorem tight_b0_p50_ok :
    checkScalarTightSpec spec_b0_p50 ⟨1000000000, 1000000000⟩ ⟨1, 1⟩
      (some ⟨49548793, 1000000000⟩) [⟨13695018, 1000000000⟩, ⟨13056347, 1000000000⟩, ⟨13028930, 1000000000⟩, ⟨13027752, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p50 : Option DInterval := some ⟨⟨false, 3645857917945947428⟩, ⟨false, 3645857917945947429⟩⟩

private theorem sqN_b0_p50_eq :
    sqN_b0_p50 = sqrtCheckedF (DInterval.ofNat specTight_b0_p50.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p50 : ProbSlabCache :=
  { n := 10, pL := ⟨50, 100⟩, pU := ⟨51, 100⟩,
    massTbl := [(⟨false, 919942197158330⟩, ⟨false, 1125899906842624⟩), (⟨false, 9574908582668330⟩, ⟨false, 11258999068426240⟩), (⟨false, 44845745300456760⟩, ⟨false, 50665495807918080⟩), (⟨false, 124469823691063680⟩, ⟨false, 135107988821114880⟩), (⟨false, 226712893151580360⟩, ⟨false, 236438980436951040⟩), (⟨false, 283159776752585964⟩, ⟨false, 283726776524341248⟩), (⟨false, 236438980436951040⟩, ⟨false, 245597765550712680⟩), (⟨false, 135107988821114880⟩, ⟨false, 146069808082639560⟩), (⟨false, 50665495807918080⟩, ⟨false, 57011940399601665⟩), (⟨false, 11258999068426240⟩, ⟨false, 13186435194465700⟩), (⟨false, 1125899906842624⟩, ⟨false, 1372465703913776⟩)],
    cumHiTbl := [⟨false, 1125899906842624⟩, ⟨false, 12384898975268864⟩, ⟨false, 63050394783186944⟩, ⟨false, 198158383604301824⟩, ⟨false, 434597364041252864⟩, ⟨false, 718324140565594112⟩, ⟨false, 954763121002545152⟩, ⟨false, 1089871109823660032⟩, ⟨false, 1140536605631578112⟩, ⟨false, 1151795604700004352⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 1018243694002551⟩, ⟨false, 1018243694002553⟩⟩, ⟨⟨false, 11406386430796261⟩, ⟨false, 11406386430796273⟩⟩, ⟨⟨false, 59097405358803721⟩, ⟨false, 59097405358803823⟩⟩, ⟨⟨false, 188842668974393041⟩, ⟨false, 188842668974393263⟩⟩, ⟨⟨false, 420483834065861971⟩, ⟨false, 420483834065862403⟩⟩, ⟨⟨false, 704068775571781339⟩, ⟨false, 704068775571782275⟩⟩, ⟨⟨false, 945163717424457019⟩, ⟨false, 945163717424458165⟩⟩, ⟨⟨false, 1085715458417936059⟩, ⟨false, 1085715458417937325⟩⟩, ⟨⟨false, 1139487147207107944⟩, ⟨false, 1139487147207109255⟩⟩, ⟨⟨false, 1151677810658749604⟩, ⟨false, 1151677810658750935⟩⟩, ⟨⟨false, 1152921504606846380⟩, ⟨false, 1152921504606847712⟩⟩] }

private theorem rc0_b0_p50_eq :
    rc0_b0_p50 = buildProbSlabCache specTight_b0_p50.n
      specTight_b0_p50.rootBoxShift.pL specTight_b0_p50.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p50_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_1 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 0
      specTight_b0_p50.rootBoxShift t_b0_p50_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_2 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 1
      specTight_b0_p50.rootBoxShift t_b0_p50_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_3 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 2
      specTight_b0_p50.rootBoxShift t_b0_p50_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_4 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 3
      specTight_b0_p50.rootBoxShift t_b0_p50_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_5 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 107799625876928519⟩), (true, ⟨false, 107799625876928519⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 83254122170084834⟩), (true, ⟨false, 60132816524517694⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 73396478430329328⟩), (true, ⟨false, 93821653887427063⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73396478430329328⟩), (true, ⟨false, 93821653887427063⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))) .leafJointInward))

private theorem ok_b0_p50_5 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 4
      specTight_b0_p50.rootBoxShift t_b0_p50_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_6 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 83254122170084834⟩), (true, ⟨false, 60132816524517694⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81478373307365992⟩), (true, ⟨false, 58151472333129799⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 33604603507569420⟩), (true, ⟨false, 19588771135260029⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 30721377256486946⟩), (true, ⟨false, 16628738810214489⟩)], [], .emptyVarId⟩, [], [], 0, false⟩))))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 73396478430329328⟩), (true, ⟨false, 93821653887427063⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 71404926505511477⟩), (true, ⟨false, 92034482966094473⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 30838585892061066⟩), (true, ⟨false, 41694621295269153⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 26066238765387447⟩), (true, ⟨false, 66202386807501993⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 28978477094294468⟩), (true, ⟨false, 39251525346699161⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24875792199362177⟩), (true, ⟨false, 64216824656060086⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))))))

private theorem ok_b0_p50_6 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨144687, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ } t_b0_p50_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_7 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 93415283289772517⟩), (true, ⟨false, 80565267622574651⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 87261007553163088⟩), (true, ⟨false, 98418576334892808⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83334761903350787⟩), (true, ⟨false, 64735730574583803⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85166631570557727⟩), (true, ⟨false, 96123072002441157⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 97728380065552037⟩), (true, ⟨false, 90954002790816190⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 94316738266209009⟩), (true, ⟨false, 100168677217713680⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 96510165922957078⟩), (true, ⟨false, 89722604670018623⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 93214222655667987⟩), (true, ⟨false, 99011978184312544⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 103390347650606917⟩), (true, ⟨false, 103390347650606917⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 103390347650606917⟩), (true, ⟨false, 103390347650606917⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 102207056993266602⟩), (true, ⟨false, 102207056993266602⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102207056993266602⟩), (true, ⟨false, 102207056993266602⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 104844170487541895⟩), (true, ⟨false, 104844170487541895⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 95255582141907082⟩), (true, ⟨false, 88454583519509440⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92074581927093122⟩), (true, ⟨false, 97818642397205420⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 93964898162295129⟩), (true, ⟨false, 87150180370084477⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90898094899159322⟩), (true, ⟨false, 96588938718880586⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 100987445198824408⟩), (true, ⟨false, 100987445198824408⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100987445198824408⟩), (true, ⟨false, 100987445198824408⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 99731781811897044⟩), (true, ⟨false, 99731781811897044⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99731781811897044⟩), (true, ⟨false, 99731781811897044⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 102445288353419567⟩), (true, ⟨false, 102445288353419567⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 93415283289772517⟩), (true, ⟨false, 80565267622574651⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 725868], [0, 0, 0, 1503485], [0, 0, 0, 2281103]⟩) (.active ⟨[0, 0, 0, 3969924], [0, 0, 0, 3192306], [0, 0, 0, 2414689], [0, 0, 0, 1637072], [0, 0, 0, 859454]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 93415283289772517⟩), (true, ⟨false, 80565267622574651⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 2281103], [0, 0, 0, 3058720], [0, 0, 0, 3836337], [0, 0, 0, 4613955], [0, 0, 0, 5391572]⟩) (.active ⟨[0, 0, 0, 859454], [0, 0, 0, 81837], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85708574252643969⟩), (true, ⟨false, 96963268669556266⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77253382571190281⟩), (true, ⟨false, 93600735587974484⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 87261007553163088⟩), (true, ⟨false, 98418576334892808⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2665905], [0, 0, 0, 2422310], [0, 0, 0, 2178715], [0, 0, 0, 1935121], [0, 0, 0, 1691526]⟩) (.active ⟨[0, 0, 0, 474652], [0, 0, 0, 718247], [0, 0, 0, 961841], [0, 0, 0, 1205436], [0, 0, 0, 1449031]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 90871408440159718⟩), (true, ⟨false, 77981811271637466⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 696462], [0, 0, 0, 1480796], [0, 0, 0, 2265131]⟩) (.active ⟨[0, 0, 0, 4013221], [0, 0, 0, 3228887], [0, 0, 0, 2444553], [0, 0, 0, 1660218], [0, 0, 0, 875884]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90871408440159718⟩), (true, ⟨false, 77981811271637466⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 2265131], [0, 0, 0, 3049465], [0, 0, 0, 3833799], [0, 0, 0, 4618133], [0, 0, 0, 5402468]⟩) (.active ⟨[0, 0, 0, 875884], [0, 0, 0, 91550], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83623980225406342⟩), (true, ⟨false, 94674332827850562⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75309933171442541⟩), (true, ⟨false, 91361871928047048⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 85166631570557727⟩), (true, ⟨false, 96123072002441157⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2662431], [0, 0, 0, 2421598], [0, 0, 0, 2180765], [0, 0, 0, 1939932], [0, 0, 0, 1699099]⟩) (.active ⟨[0, 0, 0, 478583], [0, 0, 0, 719417], [0, 0, 0, 960250], [0, 0, 0, 1201083], [0, 0, 0, 1441916]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))))

private theorem ok_b0_p50_7 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨144687, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ } t_b0_p50_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_8 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 79685188535621144⟩), (true, ⟨false, 56134294859990087⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73091073344247751⟩), (true, ⟨false, 45194028906822153⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 79685188535621144⟩), (true, ⟨false, 56134294859990087⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73091073344247751⟩), (true, ⟨false, 45194028906822153⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76969331334630526⟩), (true, ⟨false, 53386723616757484⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70258322682318355⟩), (true, ⟨false, 42369695203083769⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76969331334630526⟩), (true, ⟨false, 53386723616757484⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70258322682318355⟩), (true, ⟨false, 42369695203083769⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 33604603507569420⟩), (true, ⟨false, 19588771135260029⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 30721377256486946⟩), (true, ⟨false, 16628738810214489⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 81478373307365992⟩), (true, ⟨false, 58151472333129799⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12006602], [0, 0, 0, 11241682], [0, 0, 0, 10476762], [0, 0, 0, 9711842], [0, 0, 0, 8946922]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81478373307365992⟩), (true, ⟨false, 58151472333129799⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8946922], [0, 0, 0, 8182002], [0, 0, 0, 7417082], [0, 0, 0, 6652162], [0, 0, 0, 5887242]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 66889579435423058⟩), (true, ⟨false, 35452508952677070⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3891710], [0, 0, 0, 3407659], [0, 0, 0, 2923608], [0, 0, 0, 2439557], [0, 0, 0, 1955507]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 113672], [0, 0, 0, 597723], [0, 0, 0, 1081774]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))

private theorem ok_b0_p50_8 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨144687, 2000000⟩, lamU := ⟨289374, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ } t_b0_p50_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_9 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 70688745638961393⟩), (true, ⟨false, 91598794084657190⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 69040373395866407⟩), (true, ⟨false, 90128647432958332⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 7943890], [0, 0, 0, 7528328], [0, 0, 0, 7112766], [0, 0, 0, 6697204], [0, 0, 0, 6281642]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42132547010318031⟩), (true, ⟨false, 51881747352519169⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36936671833967769⟩), (true, ⟨false, 72714041408191908⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4733060], [0, 0, 0, 4488766], [0, 0, 0, 4244472], [0, 0, 0, 4000178], [0, 0, 0, 3755884]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41215712258574292⟩), (true, ⟨false, 50690674648676677⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36282779132115659⟩), (true, ⟨false, 71718300962866912⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4720835], [0, 0, 0, 4477844], [0, 0, 0, 4234854], [0, 0, 0, 3991864], [0, 0, 0, 3748873]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68866736367275337⟩), (true, ⟨false, 89402705056274960⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 52657407483318089⟩), (true, ⟨false, 60332762776037016⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48303014313501313⟩), (true, ⟨false, 77753436427351383⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 40256975763890783⟩), (true, ⟨false, 49458404994994612⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35588103507855633⟩), (true, ⟨false, 70681876354405092⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4707585], [0, 0, 0, 4465946], [0, 0, 0, 4224307], [0, 0, 0, 3982668], [0, 0, 0, 3741028]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 39256387385047748⟩), (true, ⟨false, 48184833493074987⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34852961358206460⟩), (true, ⟨false, 69604882653061089⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4693319], [0, 0, 0, 4453078], [0, 0, 0, 4212836], [0, 0, 0, 3972595], [0, 0, 0, 3732353]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))))) (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 30478822152175359⟩), (true, ⟨false, 41336486958606812⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 18405103], [0, 0, 0, 17635223], [0, 0, 0, 16865343], [0, 0, 0, 16095464], [0, 0, 0, 15325584]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 15189565752011328⟩), (true, ⟨false, 28291004843484609⟩)], [(false, ⟨false, 14593598430543511⟩), (true, ⟨false, 27727355936957745⟩), (false, ⟨false, 14239630255251538⟩), (true, ⟨false, 27451281703144984⟩), (false, ⟨false, 14033549473670684⟩), (true, ⟨false, 27298329193614069⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 30838585892061066⟩), (true, ⟨false, 41694621295269153⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 25686664996405257⟩), (true, ⟨false, 65885030227660746⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9793043], [0, 0, 0, 9377481], [0, 0, 0, 8961919], [0, 0, 0, 8546357], [0, 0, 0, 8130795]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 12670647174165788⟩), (true, ⟨false, 56558417345290474⟩)], [(true, ⟨false, 56554738205229459⟩), (true, ⟨false, 56554093944606169⟩), (true, ⟨false, 56553985323723029⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 25686664996405257⟩), (true, ⟨false, 65885030227660746⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4766123], [0, 0, 0, 4522528], [0, 0, 0, 4278934], [0, 0, 0, 4035339], [0, 0, 0, 3791744]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 12670647174165788⟩), (true, ⟨false, 56558417345290474⟩)], [(true, ⟨false, 56554738205229459⟩), (true, ⟨false, 56554093944606169⟩), (true, ⟨false, 56553985323723029⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 28610257158816857⟩), (true, ⟨false, 38891952080371326⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5784720], [0, 0, 0, 5543887], [0, 0, 0, 5303053], [0, 0, 0, 5062220], [0, 0, 0, 4821387]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 28978477094294468⟩), (true, ⟨false, 39251525346699161⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 24501098435914637⟩), (true, ⟨false, 63900661263664189⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9725884], [0, 0, 0, 9315033], [0, 0, 0, 8904182], [0, 0, 0, 8493331], [0, 0, 0, 8082481]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 11656958386623034⟩), (true, ⟨false, 54632197950574430⟩)], [(true, ⟨false, 54580918261429076⟩), (true, ⟨false, 54571646384881764⟩), (true, ⟨false, 54569966066689296⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 24501098435914637⟩), (true, ⟨false, 63900661263664189⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4737802], [0, 0, 0, 4496969], [0, 0, 0, 4256135], [0, 0, 0, 4015302], [0, 0, 0, 3774469]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 11656958386623034⟩), (true, ⟨false, 54632197950574430⟩)], [(true, ⟨false, 54580918261429076⟩), (true, ⟨false, 54571646384881764⟩), (true, ⟨false, 54569966066689296⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))))) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 69040373395866407⟩), (true, ⟨false, 90128647432958332⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61057540464426238⟩), (true, ⟨false, 86534279206701005⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3708160], [0, 0, 0, 3464565], [0, 0, 0, 3220970], [0, 0, 0, 2977376], [0, 0, 0, 2733781]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 98085], [0, 0, 0, 341679]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 70688745638961393⟩), (true, ⟨false, 91598794084657190⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2716660], [0, 0, 0, 2473065], [0, 0, 0, 2229470], [0, 0, 0, 1985875], [0, 0, 0, 1742281]⟩) (.active ⟨[0, 0, 0, 358800], [0, 0, 0, 602395], [0, 0, 0, 845990], [0, 0, 0, 1089585], [0, 0, 0, 1333179]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67230560540369783⟩), (true, ⟨false, 87938562559121164⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59374406637571309⟩), (true, ⟨false, 84391300887228690⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3692362], [0, 0, 0, 3451529], [0, 0, 0, 3210696], [0, 0, 0, 2969862], [0, 0, 0, 2729029]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 106040], [0, 0, 0, 346873]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 68866736367275337⟩), (true, ⟨false, 89402705056274960⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2712280], [0, 0, 0, 2471446], [0, 0, 0, 2230613], [0, 0, 0, 1989780], [0, 0, 0, 1748947]⟩) (.active ⟨[0, 0, 0, 363623], [0, 0, 0, 604456], [0, 0, 0, 845289], [0, 0, 0, 1086122], [0, 0, 0, 1326955]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30838585892061066⟩), (true, ⟨false, 41694621295269153⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 26066238765387447⟩), (true, ⟨false, 66202386807501993⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28978477094294468⟩), (true, ⟨false, 39251525346699161⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24875792199362177⟩), (true, ⟨false, 64216824656060086⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))))

private theorem ok_b0_p50_9 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨144687, 2000000⟩, lamU := ⟨289374, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ } t_b0_p50_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_10 : SlimCountTree1011 := .split 2 t_b0_p50_8 t_b0_p50_9

private theorem ok_b0_p50_10 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨144687, 2000000⟩, lamU := ⟨289374, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ } t_b0_p50_10 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨144687, 2000000⟩, lamU := ⟨289374, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨144687, 2000000⟩, lamU := ⟨289374, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_8 ok_b0_p50_9

private def t_b0_p50_11 : SlimCountTree1011 := .split 1 t_b0_p50_7 t_b0_p50_10

private theorem ok_b0_p50_11 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨144687, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ } t_b0_p50_11 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨144687, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨144687, 2000000⟩, lamU := ⟨289374, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_7 ok_b0_p50_10

private def t_b0_p50_12 : SlimCountTree1011 := .split 3 t_b0_p50_6 t_b0_p50_11

private theorem ok_b0_p50_12 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨144687, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ } t_b0_p50_12 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨144687, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨144687, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_6 ok_b0_p50_11

private def t_b0_p50_13 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p50_13 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨144687, 1000000⟩, lamU := ⟨289374, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ } t_b0_p50_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_14 : SlimCountTree1011 := .split 1 t_b0_p50_12 t_b0_p50_13

private theorem ok_b0_p50_14 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨144687, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ } t_b0_p50_14 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨144687, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨144687, 1000000⟩, lamU := ⟨289374, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_12 ok_b0_p50_13

private def t_b0_p50_15 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 104879134458915013⟩), (true, ⟨false, 104879134458915013⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 107799625535145077⟩), (true, ⟨false, 107799625535145077⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81478373307365992⟩), (true, ⟨false, 58151472333129799⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 66373935065272666⟩), (true, ⟨false, 34914718270647177⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63385421827638075⟩), (true, ⟨false, 32017133674099983⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 71404926505511477⟩), (true, ⟨false, 92034482966094473⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54671485351736143⟩), (true, ⟨false, 83763570407381348⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 73396478430329328⟩), (true, ⟨false, 93821653887427063⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)

private theorem ok_b0_p50_15 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨144687, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ } t_b0_p50_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_16 : SlimCountTree1011 := .split 3 t_b0_p50_14 t_b0_p50_15

private theorem ok_b0_p50_16 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 5
      specTight_b0_p50.rootBoxShift t_b0_p50_16 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨144687, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨144687, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨118861, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_14 ok_b0_p50_15

private def t_b0_p50_17 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 107799625876928519⟩), (true, ⟨false, 107799625876928519⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 53651066342711588⟩), (true, ⟨false, 83108635836283225⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24875792199362177⟩), (true, ⟨false, 64216824656060086⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 107799625876928519⟩), (true, ⟨false, 107799625876928519⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 83254122170084834⟩), (true, ⟨false, 60132816524517694⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73396478430329328⟩), (true, ⟨false, 93821653887427063⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) .leafJointInward) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_17 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 6
      specTight_b0_p50.rootBoxShift t_b0_p50_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_18 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_18 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 7
      specTight_b0_p50.rootBoxShift t_b0_p50_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_19 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_19 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 8
      specTight_b0_p50.rootBoxShift t_b0_p50_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_20 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_20 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 9
      specTight_b0_p50.rootBoxShift t_b0_p50_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_21 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_21 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 10
      specTight_b0_p50.rootBoxShift t_b0_p50_21 = true := by
  prawitz_kernel_rfl

private def roots_b0_p50 : List SlimCountTree1011 :=
  [t_b0_p50_1, t_b0_p50_2, t_b0_p50_3, t_b0_p50_4, t_b0_p50_5, t_b0_p50_16, t_b0_p50_17, t_b0_p50_18, t_b0_p50_19, t_b0_p50_20, t_b0_p50_21]

private theorem roots_b0_p50_ok :
    checkSlimCountForest1011Fast specTight_b0_p50 roots_b0_p50 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p50_eq rc0_b0_p50_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p50_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p50_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p50_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p50_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p50_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p50_16
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p50_17
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p50_18
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p50_19
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p50_20
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p50_21
    (by decide))))))))))))

theorem b0_p50_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p50 P H) :
    Real.sqrt (spec_b0_p50.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p50.n H - gaussianCDF (H / Real.sqrt (spec_b0_p50.n : ℝ))) ≤
      spec_b0_p50.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p50) (checkScalarTightSpec_sound tight_b0_p50_ok hyp) roots_b0_p50_ok

theorem b0_p50_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p50 P H) :
    Real.sqrt (spec_b0_p50.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p50.n H - gaussianCDF (H / Real.sqrt (spec_b0_p50.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p50) (checkScalarTightSpec_sound tight_b0_p50_ok hyp) (by prawitz_kernel_rfl) roots_b0_p50_ok

end BerryEsseen.Data.Compact10To11.N10

end
