module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N10

@[expose] def spec_b0_p39 : FiniteCountSpec :=
  { n := 10, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨39, 100⟩, pU := ⟨40, 100⟩,
    lamMax := ⟨133749, 250000⟩, d0 := ⟨129323, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨9, 5⟩, rPos := ⟨23, 10⟩,
    outer0 := ⟨553227, 1000000⟩, outer1 := ⟨121047, 200000⟩,
    hMinus := ⟨430081, 250000⟩, hPlus := ⟨430081, 250000⟩,
    dCap := ⟨1419881, 1000000⟩,
    bCharge := ⟨457, 62500⟩, gCharge := ⟨2730697, 500000⟩, hCharge := ⟨528067, 200000⟩,
    gapA := ⟨196089, 500000⟩, gapB := ⟨324623, 500000⟩,
    quads := [
    { a := ⟨false, 165493, 200000⟩, fPlus := ⟨false, 632459, 1000000⟩, fMinus := ⟨false, 187757, 200000⟩, qBudget := ⟨283477, 1000000⟩ },
    { a := ⟨false, 914893, 1000000⟩, fPlus := ⟨false, 632459, 1000000⟩, fMinus := ⟨false, 187757, 200000⟩, qBudget := ⟨49391, 125000⟩ },
    { a := ⟨false, 413887, 500000⟩, fPlus := ⟨false, 316233, 500000⟩, fMinus := ⟨false, 939129, 1000000⟩, qBudget := ⟨283719, 1000000⟩ },
    { a := ⟨false, 457627, 500000⟩, fPlus := ⟨false, 316233, 500000⟩, fMinus := ⟨false, 939129, 1000000⟩, qBudget := ⟨6178, 15625⟩ },
    { a := ⟨false, 74827, 100000⟩, fPlus := ⟨false, 632743, 1000000⟩, fMinus := ⟨false, 952109, 1000000⟩, qBudget := ⟨146419, 500000⟩ },
    { a := ⟨false, 829219, 1000000⟩, fPlus := ⟨false, 632743, 1000000⟩, fMinus := ⟨false, 952109, 1000000⟩, qBudget := ⟨202679, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 4883, 100000⟩, ⟨false, 253257, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p39 : FiniteCountSpec :=
  { spec_b0_p39 with rhoLo := ⟨1061445555, 1000000000⟩, thetaHiOpt := (some ⟨60724789, 1000000000⟩) }

private theorem tight_b0_p39_ok :
    checkScalarTightSpec spec_b0_p39 ⟨1061445555, 1000000000⟩ ⟨1061445555, 1000000000⟩
      (some ⟨60724789, 1000000000⟩) [⟨17245442, 1000000000⟩, ⟨15474445, 1000000000⟩, ⟨15384930, 1000000000⟩, ⟨15380398, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p39 : Option DInterval := some ⟨⟨false, 3645857917945947428⟩, ⟨false, 3645857917945947429⟩⟩

private theorem sqN_b0_p39_eq :
    sqN_b0_p39 = sqrtCheckedF (DInterval.ofNat specTight_b0_p39.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p39 : ProbSlabCache :=
  { n := 10, pL := ⟨39, 100⟩, pU := ⟨40, 100⟩,
    massTbl := [(⟨false, 6971275461174241⟩, ⟨false, 8224283830149998⟩), (⟨false, 46475169741161600⟩, ⟨false, 52581486782926220⟩), (⟨false, 139425509223484830⟩, ⟨false, 151279523449238565⟩), (⟨false, 247867571952861840⟩, ⟨false, 257919187520013360⟩), (⟨false, 288573517184276940⟩, ⟨false, 289178833945005690⟩), (⟨false, 221397386954494464⟩, ⟨false, 231343067156004720⟩), (⟨false, 117957624197066640⟩, ⟨false, 128523926197780470⟩), (⟨false, 43094588699630880⟩, ⟨false, 48961495694392560⟩), (⟨false, 10332104257903275⟩, ⟨false, 12240373923598140⟩), (⟨false, 1467949238827780⟩, ⟨false, 1813388729421950⟩), (⟨false, 93852492318498⟩, ⟨false, 120892581961464⟩)],
    cumHiTbl := [⟨false, 8224283830149998⟩, ⟨false, 60805770613076218⟩, ⟨false, 212085294062314783⟩, ⟨false, 470004481582328143⟩, ⟨false, 758577998766605293⟩, ⟨false, 979975385721100009⟩, ⟨false, 1097933009918166859⟩, ⟨false, 1141027598617797859⟩, ⟨false, 1151359702875701224⟩, ⟨false, 1152827652114529034⟩, ⟨false, 1152921504606847533⟩],
    cdfMidTbl := [⟨⟨false, 7574491566229450⟩, ⟨false, 7574491566229452⟩⟩, ⟨⟨false, 57027783610206850⟩, ⟨false, 57027783610206872⟩⟩, ⟨⟨false, 202322373045198295⟩, ⟨false, 202322373045198362⟩⟩, ⟨⟨false, 455287057681326655⟩, ⟨false, 455287057681326842⟩⟩, ⟨⟨false, 744314889507316135⟩, ⟨false, 744314889507316532⟩⟩, ⟨⟨false, 970759835433793735⟩, ⟨false, 970759835433794636⟩⟩, ⟨⟨false, 1093963352845582465⟩, ⟨false, 1093963352845583576⟩⟩, ⟨⟨false, 1139928301490358385⟩, ⟨false, 1139928301490359736⟩⟩, ⟨⟨false, 1151182116396155800⟩, ⟨false, 1151182116396157196⟩⟩, ⟨⟨false, 1152814901295252210⟩, ⟨false, 1152814901295253616⟩⟩, ⟨⟨false, 1152921504606846108⟩, ⟨false, 1152921504606847515⟩⟩] }

private theorem rc0_b0_p39_eq :
    rc0_b0_p39 = buildProbSlabCache specTight_b0_p39.n
      specTight_b0_p39.rootBoxShift.pL specTight_b0_p39.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p39_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p39_1 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 0
      specTight_b0_p39.rootBoxShift t_b0_p39_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p39_2 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 1
      specTight_b0_p39.rootBoxShift t_b0_p39_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p39_3 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 2
      specTight_b0_p39.rootBoxShift t_b0_p39_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p39_4 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 3
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨133749, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_5 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 158650623670043603⟩), (true, ⟨false, 158650624979767693⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 158712389110626307⟩), (true, ⟨false, 158712391913304927⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 160680756395058493⟩), (true, ⟨false, 160680758432615253⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139161392842767192⟩), (true, ⟨false, 114997563795031845⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 135200017084613566⟩), (true, ⟨false, 105980772519458548⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 161622742543107052⟩), (true, ⟨false, 161622744021738565⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 162221629117850063⟩), (true, ⟨false, 162221630663822039⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 135200017084613566⟩), (true, ⟨false, 105980772519458548⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 135637185421136737⟩), (true, ⟨false, 106322803242177723⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 163708128506165940⟩), (true, ⟨false, 163708127869995304⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136028468214716407⟩), (true, ⟨false, 106620724462689067⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136373758032839067⟩), (true, ⟨false, 106874406939344506⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))))) (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132279867126576496⟩), (true, ⟨false, 98336087325529869⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1596282], [0, 0, 0, 1847912], [0, 0, 0, 2099542], [0, 0, 0, 2351172], [0, 0, 0, 2602802]⟩) (.active ⟨[0, 0, 0, 1668286], [0, 0, 0, 1416656], [0, 0, 0, 1165026], [0, 0, 0, 913396], [0, 0, 0, 661766]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 128061586146812099⟩), (true, ⟨false, 89811158031425844⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1623092], [0, 0, 0, 1874722], [0, 0, 0, 2126352], [0, 0, 0, 2377982], [0, 0, 0, 2629612]⟩) (.active ⟨[0, 0, 0, 1609087], [0, 0, 0, 1357457], [0, 0, 0, 1105827], [0, 0, 0, 854197], [0, 0, 0, 602567]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132279867126576496⟩), (true, ⟨false, 98336087325529869⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 128061586146812099⟩), (true, ⟨false, 89811158031425844⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) .leafJointInward) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 134926362008923324⟩), (true, ⟨false, 100889945436553042⟩)], [], (.normalized 20 (.active ⟨[0, 0, 0, 1049287], [0, 0, 0, 1151116], [0, 0, 0, 1252945], [0, 0, 0, 1354774], [0, 0, 0, 1456603]⟩) (.active ⟨[0, 0, 0, 2163300], [0, 0, 0, 2061471], [0, 0, 0, 1959642], [0, 0, 0, 1857813], [0, 0, 0, 1755984]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 166609928641435341⟩), (true, ⟨false, 166609931786752937⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134270829536376534⟩), (true, ⟨false, 100428358641669734⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134926362008923324⟩), (true, ⟨false, 100889945436553042⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [(false, ⟨false, 170689247895876430⟩), (true, ⟨false, 170689224945324312⟩), (false, ⟨false, 170689207200388479⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))

private theorem ok_b0_p39_5 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 3
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨133749, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_6 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 123678781248116432⟩), (true, ⟨false, 81504443927754806⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1650436], [0, 0, 0, 1902066], [0, 0, 0, 2153696], [0, 0, 0, 2405327], [0, 0, 0, 2656957]⟩) (.active ⟨[0, 0, 0, 1549886], [0, 0, 0, 1298256], [0, 0, 0, 1046626], [0, 0, 0, 794996], [0, 0, 0, 543366]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 123678781248116432⟩), (true, ⟨false, 81504443927754806⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2656957], [0, 0, 0, 2908587], [0, 0, 0, 3160217], [0, 0, 0, 3411847], [0, 0, 0, 3663477]⟩) (.active ⟨[0, 0, 0, 543366], [0, 0, 0, 291736], [0, 0, 0, 40106], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 124209506393793642⟩), (true, ⟨false, 81805682957551168⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 123678781248116432⟩), (true, ⟨false, 81504443927754806⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.leaf ⟨⟨[(false, ⟨false, 124164797941343788⟩), (true, ⟨false, 82018353420248122⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 124209506393793642⟩), (true, ⟨false, 81805682957551168⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.leaf ⟨⟨[(false, ⟨false, 124774570183487877⟩), (true, ⟨false, 82405281486772528⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 173337528044372813⟩), (true, ⟨false, 173337528044372813⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 124164797941343788⟩), (true, ⟨false, 82018353420248122⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 124774570183487877⟩), (true, ⟨false, 82405281486772528⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward)) .leafJointInward))

private theorem ok_b0_p39_6 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 3
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 1000000⟩, lamU := ⟨267498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_7 : SlimCountTree1011 := .split 1 t_b0_p39_5 t_b0_p39_6

private theorem ok_b0_p39_7 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 3
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨133749, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_7 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨133749, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 1000000⟩, lamU := ⟨267498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_5 ok_b0_p39_6

private def t_b0_p39_8 : SlimCountTree1011 := .split 3 t_b0_p39_4 t_b0_p39_7

private theorem ok_b0_p39_8 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 3
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨133749, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_8 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨133749, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨133749, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_4 ok_b0_p39_7

private def t_b0_p39_9 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p39_9 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 3
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 500000⟩, lamU := ⟨267498, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_10 : SlimCountTree1011 := .split 1 t_b0_p39_8 t_b0_p39_9

private theorem ok_b0_p39_10 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 3
      specTight_b0_p39.rootBoxShift t_b0_p39_10 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨133749, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 500000⟩, lamU := ⟨267498, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_8 ok_b0_p39_9

private def t_b0_p39_11 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134270829536376534⟩), (true, ⟨false, 100428358641669734⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134926362008923324⟩), (true, ⟨false, 100889945436553042⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 134270829536376534⟩), (true, ⟨false, 100428358641669734⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132279867126576496⟩), (true, ⟨false, 98336087325529869⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 103347451434018446⟩), (true, ⟨false, 52852705048379684⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 103618908452500752⟩), (true, ⟨false, 52971129612741992⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)))) .leafJointInward) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 134926362008923324⟩), (true, ⟨false, 100889945436553042⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132937792246190306⟩), (true, ⟨false, 98794380575081200⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 103841776992635301⟩), (true, ⟨false, 53046226555997394⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 104016020283582667⟩), (true, ⟨false, 53077884816372178⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)))) .leafJointInward)))))

private theorem ok_b0_p39_11 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨133749, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_12 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 142994637431696654⟩), (true, ⟨false, 124272082550404988⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 120929182719809222⟩), (true, ⟨false, 141402355188592386⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 143495344790857181⟩), (true, ⟨false, 124707615046854952⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 121791106332859197⟩), (true, ⟨false, 142115757291154846⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 143950728245327645⟩), (true, ⟨false, 125098803338010488⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 122605535268021245⟩), (true, ⟨false, 142783707426043350⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 144360664231050494⟩), (true, ⟨false, 125445501726829029⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 123372448637387277⟩), (true, ⟨false, 143406058915843526⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))))))

private theorem ok_b0_p39_12 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨133749, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_13 : SlimCountTree1011 :=
  (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 155738419640337296⟩), (true, ⟨false, 155738420485418564⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 156335917270140760⟩), (true, ⟨false, 156335918115784444⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 153808488351170901⟩), (true, ⟨false, 153808489307540588⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 153808488351170901⟩), (true, ⟨false, 153808489307540588⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2082877], [0, 0, 0, 1955531], [0, 0, 0, 1828186], [0, 0, 0, 1700841], [0, 0, 0, 1573495]⟩) (.active ⟨[0, 0, 0, 1399450], [0, 0, 0, 1526796], [0, 0, 0, 1654141], [0, 0, 0, 1781486], [0, 0, 0, 1908832]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 154405531016413697⟩), (true, ⟨false, 154405531895279401⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 153446138761778482⟩), (true, ⟨false, 153446139294071481⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 154405529763667522⟩), (true, ⟨false, 154405531964709156⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 155738419640337296⟩), (true, ⟨false, 155738420485418564⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1365956], [0, 0, 0, 2141979], [0, 0, 0, 2918002], [0, 0, 0, 3694025], [0, 0, 0, 4470048]⟩) (.active ⟨[0, 0, 0, 2080315], [0, 0, 0, 1304292], [0, 0, 0, 528269], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 155368781570587393⟩), (true, ⟨false, 155368780625188465⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 156335914350137194⟩), (true, ⟨false, 156335916518900034⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 156335917270140760⟩), (true, ⟨false, 156335918115784444⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 156888591362295701⟩), (true, ⟨false, 156888591478483201⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 157396292197164850⟩), (true, ⟨false, 157396289910942245⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 154957895997353044⟩), (true, ⟨false, 154957899489328538⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 153998349829865343⟩), (true, ⟨false, 153998351365465046⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 154957895709453388⟩), (true, ⟨false, 154957898864460725⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 155465434291469747⟩), (true, ⟨false, 155465435872734855⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 154505806263204130⟩), (true, ⟨false, 154505808460088923⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 155465434291469747⟩), (true, ⟨false, 155465435872734855⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 155921302804200423⟩), (true, ⟨false, 155921303325314634⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 156888592388870697⟩), (true, ⟨false, 156888590923045145⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 156888591362295701⟩), (true, ⟨false, 156888591478483201⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 156428920203245202⟩), (true, ⟨false, 156428919969519989⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 157396289940171441⟩), (true, ⟨false, 157396291577256411⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 157396292197164850⟩), (true, ⟨false, 157396289910942245⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))))

private theorem ok_b0_p39_13 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨133749, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_14 : SlimCountTree1011 :=
  (.split 0 (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 157683973632606114⟩), (true, ⟨false, 157683976135801148⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 156709230895692055⟩), (true, ⟨false, 156709232337611987⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 157683973816019604⟩), (true, ⟨false, 157683975996941633⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 158281929579477635⟩), (true, ⟨false, 158281928808794095⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 157306958442859299⟩), (true, ⟨false, 157306955892406991⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 158281930005874398⟩), (true, ⟨false, 158281929225372636⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 142994637431696654⟩), (true, ⟨false, 124272082550404988⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 120929182719809222⟩), (true, ⟨false, 141402355188592386⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11702012], [0, 0, 0, 10897064], [0, 0, 0, 10092116], [0, 0, 0, 9287167], [0, 0, 0, 8482219]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 143495344790857181⟩), (true, ⟨false, 124707615046854952⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 121791106332859197⟩), (true, ⟨false, 142115757291154846⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11678293], [0, 0, 0, 10877720], [0, 0, 0, 10077148], [0, 0, 0, 9276575], [0, 0, 0, 8476003]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 158712389110626307⟩), (true, ⟨false, 158712391913304927⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 159645349674170956⟩), (true, ⟨false, 159645347190519959⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 160243766520657186⟩), (true, ⟨false, 160243768514372337⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1381041], [0, 0, 0, 2160980], [0, 0, 0, 2940919], [0, 0, 0, 3720858], [0, 0, 0, 4500798]⟩) (.active ⟨[0, 0, 0, 1984012], [0, 0, 0, 1204073], [0, 0, 0, 424134], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 158834914650860589⟩), (true, ⟨false, 158834915993994277⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 157859789003050441⟩), (true, ⟨false, 157859788943546738⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 158834916916750007⟩), (true, ⟨false, 158834916757721604⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 159342775929223543⟩), (true, ⟨false, 159342779391555841⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 158367569172134148⟩), (true, ⟨false, 158367569025399960⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 159342776206081614⟩), (true, ⟨false, 159342778836117786⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 143950728245327645⟩), (true, ⟨false, 125098803338010488⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 122605535268021245⟩), (true, ⟨false, 142783707426043350⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11651996], [0, 0, 0, 10855954], [0, 0, 0, 10059911], [0, 0, 0, 9263869], [0, 0, 0, 8467826]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 144360664231050494⟩), (true, ⟨false, 125445501726829029⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 123372448637387277⟩), (true, ⟨false, 143406058915843526⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11623151], [0, 0, 0, 10831789], [0, 0, 0, 10040427], [0, 0, 0, 9249066], [0, 0, 0, 8457704]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 157859789003050441⟩), (true, ⟨false, 157859788943546738⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 158834916916750007⟩), (true, ⟨false, 158834916757721604⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 158834914650860589⟩), (true, ⟨false, 158834915993994277⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 158367569172134148⟩), (true, ⟨false, 158367569025399960⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 159342776206081614⟩), (true, ⟨false, 159342778836117786⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 159342775929223543⟩), (true, ⟨false, 159342779391555841⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 143950728245327645⟩), (true, ⟨false, 125098803338010488⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 122605535268021245⟩), (true, ⟨false, 142783707426043350⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 144360664231050494⟩), (true, ⟨false, 125445501726829029⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 123372448637387277⟩), (true, ⟨false, 143406058915843526⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))))

private theorem ok_b0_p39_14 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 4000000⟩, lamU := ⟨267498, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_15 : SlimCountTree1011 := .split 1 t_b0_p39_13 t_b0_p39_14

private theorem ok_b0_p39_15 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨133749, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_15 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨133749, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 4000000⟩, lamU := ⟨267498, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_13 ok_b0_p39_14

private def t_b0_p39_16 : SlimCountTree1011 := .split 3 t_b0_p39_12 t_b0_p39_15

private theorem ok_b0_p39_16 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨133749, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_16 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨133749, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨133749, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_12 ok_b0_p39_15

private def t_b0_p39_17 : SlimCountTree1011 :=
  (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 162665244996041769⟩), (true, ⟨false, 162665243486580662⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 135200017084613566⟩), (true, ⟨false, 105980772519458548⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 135637185421136737⟩), (true, ⟨false, 106322803242177723⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139161392842767192⟩), (true, ⟨false, 114997563795031845⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139630266008164778⟩), (true, ⟨false, 115385096432367658⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 135200017084613566⟩), (true, ⟨false, 105980772519458548⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 135637185421136737⟩), (true, ⟨false, 106322803242177723⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 163708128506165940⟩), (true, ⟨false, 163708127869995304⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 136028468214716407⟩), (true, ⟨false, 106620724462689067⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 136373758032839067⟩), (true, ⟨false, 106874406939344506⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 140053548385540867⟩), (true, ⟨false, 115728398923166964⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 140431130060256548⟩), (true, ⟨false, 116027338119433450⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 113385333292484929⟩), (true, ⟨false, 139225805293228662⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 113385333292484929⟩), (true, ⟨false, 139225805293228662⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136028468214716407⟩), (true, ⟨false, 106620724462689067⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136373758032839067⟩), (true, ⟨false, 106874406939344506⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)))))

private theorem ok_b0_p39_17 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨267498, 4000000⟩, lamU := ⟨401247, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_18 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 131099875211002490⟩), (true, ⟨false, 97207392890429585⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 111802281711519075⟩), (true, ⟨false, 65824942383883385⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 131505464754215116⟩), (true, ⟨false, 97506212468615097⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 112118430705575841⟩), (true, ⟨false, 65998465946359573⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 103347451434018446⟩), (true, ⟨false, 52852705048379684⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 103618908452500752⟩), (true, ⟨false, 52971129612741992⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 111802281711519075⟩), (true, ⟨false, 65824942383883385⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.leaf ⟨⟨[(false, ⟨false, 131099875211002490⟩), (true, ⟨false, 97207392890429585⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 112118430705575841⟩), (true, ⟨false, 65998465946359573⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.leaf ⟨⟨[(false, ⟨false, 131505464754215116⟩), (true, ⟨false, 97506212468615097⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 103347451434018446⟩), (true, ⟨false, 52852705048379684⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 103618908452500752⟩), (true, ⟨false, 52971129612741992⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)))) .leafJointInward) (.split 2 (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 131864827683799944⟩), (true, ⟨false, 97761048280107090⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 112387190833864604⟩), (true, ⟨false, 66128492371411722⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 132177869781543331⟩), (true, ⟨false, 97971771529312649⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 112608499179985934⟩), (true, ⟨false, 66214903520089192⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 103841776992635301⟩), (true, ⟨false, 53046226555997394⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 104016020283582667⟩), (true, ⟨false, 53077884816372178⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 112387190833864604⟩), (true, ⟨false, 66128492371411722⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.leaf ⟨⟨[(false, ⟨false, 131864827683799944⟩), (true, ⟨false, 97761048280107090⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 112608499179985934⟩), (true, ⟨false, 66214903520089192⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.leaf ⟨⟨[(false, ⟨false, 132177869781543331⟩), (true, ⟨false, 97971771529312649⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 103841776992635301⟩), (true, ⟨false, 53046226555997394⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 104016020283582667⟩), (true, ⟨false, 53077884816372178⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)))) .leafJointInward))

private theorem ok_b0_p39_18 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨401247, 4000000⟩, lamU := ⟨534996, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_19 : SlimCountTree1011 := .split 1 t_b0_p39_17 t_b0_p39_18

private theorem ok_b0_p39_19 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 2000000⟩, lamU := ⟨267498, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_19 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨267498, 4000000⟩, lamU := ⟨401247, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨401247, 4000000⟩, lamU := ⟨534996, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_17 ok_b0_p39_18

private def t_b0_p39_20 : SlimCountTree1011 :=
  (.split 1 (.split 0 (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139161392842767192⟩), (true, ⟨false, 114997563795031845⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139630266008164778⟩), (true, ⟨false, 115385096432367658⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 135200017084613566⟩), (true, ⟨false, 105980772519458548⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 135637185421136737⟩), (true, ⟨false, 106322803242177723⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139161392842767192⟩), (true, ⟨false, 114997563795031845⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139630266008164778⟩), (true, ⟨false, 115385096432367658⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 135200017084613566⟩), (true, ⟨false, 105980772519458548⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 135637185421136737⟩), (true, ⟨false, 106322803242177723⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)))) (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 140053548385540867⟩), (true, ⟨false, 115728398923166964⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 140431130060256548⟩), (true, ⟨false, 116027338119433450⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 113385333292484929⟩), (true, ⟨false, 139225805293228662⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11717991], [0, 0, 0, 10926629], [0, 0, 0, 10135268], [0, 0, 0, 9343906], [0, 0, 0, 8552544]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136028468214716407⟩), (true, ⟨false, 106620724462689067⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136373758032839067⟩), (true, ⟨false, 106874406939344506⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 140053548385540867⟩), (true, ⟨false, 115728398923166964⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 140431130060256548⟩), (true, ⟨false, 116027338119433450⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 113385333292484929⟩), (true, ⟨false, 139225805293228662⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136028468214716407⟩), (true, ⟨false, 106620724462689067⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136373758032839067⟩), (true, ⟨false, 106874406939344506⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))))) (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132279867126576496⟩), (true, ⟨false, 98336087325529869⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 128061586146812099⟩), (true, ⟨false, 89811158031425844⟩)], [], (.coupled 12 ⟨[0, 0, 0], [0, 0, 0], [110733, 0, 0], [356638, 0, 0], [602543, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 134270829536376534⟩), (true, ⟨false, 100428358641669734⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1838400], [0, 0, 0, 2616020], [0, 0, 0, 3393639], [0, 0, 0, 4171259], [0, 0, 0, 4948879]⟩) (.active ⟨[0, 0, 0, 1393779], [0, 0, 0, 616159], [161461, 0, 0, 0], [939080, 0, 0, 0], [1716700, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132937792246190306⟩), (true, ⟨false, 98794380575081200⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 128655925439051668⟩), (true, ⟨false, 90189006086280217⟩)], [], (.coupled 12 ⟨[0, 0, 0], [0, 0, 0], [97202, 0, 0], [345538, 0, 0], [593874, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132937792246190306⟩), (true, ⟨false, 98794380575081200⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 128655925439051668⟩), (true, ⟨false, 90189006086280217⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 594209], [0, 0, 0, 842685], [0, 0, 0, 1091162], [0, 0, 0, 1339638], [0, 0, 0, 1588114]⟩) (.active ⟨[0, 0, 0, 2618376], [0, 0, 0, 2369900], [0, 0, 0, 2121424], [0, 0, 0, 1872948], [0, 0, 0, 1624471]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) .leafJointInward)))

private theorem ok_b0_p39_20 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 2000000⟩, lamU := ⟨267498, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_21 : SlimCountTree1011 := .split 3 t_b0_p39_19 t_b0_p39_20

private theorem ok_b0_p39_21 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 2000000⟩, lamU := ⟨267498, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_21 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 2000000⟩, lamU := ⟨267498, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 2000000⟩, lamU := ⟨267498, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_19 ok_b0_p39_20

private def t_b0_p39_22 : SlimCountTree1011 := .split 1 t_b0_p39_16 t_b0_p39_21

private theorem ok_b0_p39_22 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨133749, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_22 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨133749, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 2000000⟩, lamU := ⟨267498, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_16 ok_b0_p39_21

private def t_b0_p39_23 : SlimCountTree1011 := .split 3 t_b0_p39_11 t_b0_p39_22

private theorem ok_b0_p39_23 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨133749, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_23 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨133749, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨133749, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_11 ok_b0_p39_22

private def t_b0_p39_24 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 123678781248116432⟩), (true, ⟨false, 81504443927754806⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 124209506393793642⟩), (true, ⟨false, 81805682957551168⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 123678781248116432⟩), (true, ⟨false, 81504443927754806⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 94397574123477021⟩), (true, ⟨false, 40339460977056793⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward)) .leafJointInward) (.split 2 (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 123067552803723476⟩), (true, ⟨false, 80733231391884813⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 123316040086785485⟩), (true, ⟨false, 80864231439901638⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 94574305288323673⟩), (true, ⟨false, 40362849392505873⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 94700567943986493⟩), (true, ⟨false, 40342971247714131⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward)) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p39_24 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 1000000⟩, lamU := ⟨267498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_25 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 94397574123477021⟩), (true, ⟨false, 40339460977056793⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 94397574123477021⟩), (true, ⟨false, 40339460977056793⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward)) .leafJointInward) (.split 2 (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 94574305288323673⟩), (true, ⟨false, 40362849392505873⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 94700567943986493⟩), (true, ⟨false, 40342971247714131⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 94574305288323673⟩), (true, ⟨false, 40362849392505873⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 94700567943986493⟩), (true, ⟨false, 40342971247714131⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.split 3 (.split 1 (.split 0 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 122771898103897748⟩), (true, ⟨false, 80558380623786531⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 6805790], [0, 0, 0, 6373661], [0, 0, 0, 5941532], [0, 0, 0, 5509402], [0, 0, 0, 5077273]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 123678781248116432⟩), (true, ⟨false, 81504443927754806⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 9417034], [0, 0, 0, 8614650], [0, 0, 0, 7812265], [0, 0, 0, 7009880], [0, 0, 0, 6207496]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [344829, 0, 0, 0], [1122449, 0, 0, 0], [1900068, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward) (.split 2 (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 94574305288323673⟩), (true, ⟨false, 40362849392505873⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 94700567943986493⟩), (true, ⟨false, 40342971247714131⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 124209506393793642⟩), (true, ⟨false, 81805682957551168⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1963950], [0, 0, 0, 2749258], [0, 0, 0, 3534565], [0, 0, 0, 4319872], [0, 0, 0, 5105180]⟩) (.active ⟨[0, 0, 0, 1217099], [0, 0, 0, 431791], [353516, 0, 0, 0], [1138824, 0, 0, 0], [1924131, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p39_25 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 1000000⟩, lamU := ⟨267498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_26 : SlimCountTree1011 := .split 3 t_b0_p39_24 t_b0_p39_25

private theorem ok_b0_p39_26 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 1000000⟩, lamU := ⟨267498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_26 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 1000000⟩, lamU := ⟨267498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 1000000⟩, lamU := ⟨267498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_24 ok_b0_p39_25

private def t_b0_p39_27 : SlimCountTree1011 := .split 1 t_b0_p39_23 t_b0_p39_26

private theorem ok_b0_p39_27 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨133749, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_27 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨133749, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 1000000⟩, lamU := ⟨267498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_23 ok_b0_p39_26

private def t_b0_p39_28 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 154823205266492989⟩), (true, ⟨false, 154823207982592764⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 156759939233707430⟩), (true, ⟨false, 156759938555428619⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 155865409934775850⟩), (true, ⟨false, 155865409732637047⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 157802314299362080⟩), (true, ⟨false, 157802316934774590⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 160680758039696689⟩), (true, ⟨false, 160680758849193794⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 159754936324010307⟩), (true, ⟨false, 159754938034943697⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 161723471435831609⟩), (true, ⟨false, 161723474518299041⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 161723474989139149⟩), (true, ⟨false, 161723471602249250⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 162665244996041769⟩), (true, ⟨false, 162665243486580662⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 164666064593514685⟩), (true, ⟨false, 164666062029728674⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 164666062858413963⟩), (true, ⟨false, 164666061890869161⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 163708128506165940⟩), (true, ⟨false, 163708127869995304⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 165709108468583435⟩), (true, ⟨false, 165709110128510211⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 163708128506165940⟩), (true, ⟨false, 163708127869995304⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 165709108468583435⟩), (true, ⟨false, 165709110128510211⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 134270829536376534⟩), (true, ⟨false, 100428358641669734⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1565857], [0, 0, 0, 1811900], [0, 0, 0, 2057944], [0, 0, 0, 2303988], [0, 0, 0, 2550032]⟩) (.active ⟨[0, 0, 0, 1666322], [0, 0, 0, 1420279], [0, 0, 0, 1174235], [0, 0, 0, 928192], [0, 0, 0, 682148]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134270829536376534⟩), (true, ⟨false, 100428358641669734⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 134926362008923324⟩), (true, ⟨false, 100889945436553042⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1566492], [0, 0, 0, 1814968], [0, 0, 0, 2063444], [0, 0, 0, 2311920], [0, 0, 0, 2560396]⟩) (.active ⟨[0, 0, 0, 1646094], [0, 0, 0, 1397618], [0, 0, 0, 1149142], [0, 0, 0, 900666], [0, 0, 0, 652190]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134926362008923324⟩), (true, ⟨false, 100889945436553042⟩)], [], (.normalized 20 (.active ⟨[0, 0, 0, 1048739], [0, 0, 0, 1150514], [0, 0, 0, 1252290], [0, 0, 0, 1354066], [0, 0, 0, 1455842]⟩) (.active ⟨[0, 0, 0, 2163848], [0, 0, 0, 2062072], [0, 0, 0, 1960296], [0, 0, 0, 1858520], [0, 0, 0, 1756744]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134926362008923324⟩), (true, ⟨false, 100889945436553042⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 123678781248116432⟩), (true, ⟨false, 81504443927754806⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1964090], [0, 0, 0, 1859839], [0, 0, 0, 2105883], [0, 0, 0, 2351927], [0, 0, 0, 2597971]⟩) (.active ⟨[0, 0, 0, 1236232], [0, 0, 0, 1340483], [0, 0, 0, 1094439], [0, 0, 0, 848396], [0, 0, 0, 602352]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 123678781248116432⟩), (true, ⟨false, 81504443927754806⟩)], [], (.normalized 20 (.active ⟨[0, 0, 0, 1064129], [0, 0, 0, 1164909], [0, 0, 0, 1265688], [0, 0, 0, 1366468], [0, 0, 0, 1467247]⟩) (.active ⟨[0, 0, 0, 2136193], [0, 0, 0, 2035414], [0, 0, 0, 1934634], [0, 0, 0, 1833855], [0, 0, 0, 1733075]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 124209506393793642⟩), (true, ⟨false, 81805682957551168⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1615311], [0, 0, 0, 1863787], [0, 0, 0, 2112264], [0, 0, 0, 2360740], [0, 0, 0, 2609216]⟩) (.active ⟨[0, 0, 0, 1565738], [0, 0, 0, 1317262], [0, 0, 0, 1068786], [0, 0, 0, 820310], [0, 0, 0, 571834]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 124209506393793642⟩), (true, ⟨false, 81805682957551168⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2609216], [0, 0, 0, 2857692], [0, 0, 0, 3106168], [0, 0, 0, 3354644], [0, 0, 0, 3603121]⟩) (.active ⟨[0, 0, 0, 571834], [0, 0, 0, 323357], [0, 0, 0, 74881], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 124164797941343788⟩), (true, ⟨false, 82018353420248122⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 124774570183487877⟩), (true, ⟨false, 82405281486772528⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward)) .leafJointInward) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p39_28 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨133749, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_29 : SlimCountTree1011 := .split 3 t_b0_p39_27 t_b0_p39_28

private theorem ok_b0_p39_29 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨133749, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_29 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨133749, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨133749, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_27 ok_b0_p39_28

private def t_b0_p39_30 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p39_30 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 500000⟩, lamU := ⟨267498, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ } t_b0_p39_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_31 : SlimCountTree1011 := .split 1 t_b0_p39_29 t_b0_p39_30

private theorem ok_b0_p39_31 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 4
      specTight_b0_p39.rootBoxShift t_b0_p39_31 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨133749, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨133749, 500000⟩, lamU := ⟨267498, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨129323, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_29 ok_b0_p39_30

private def t_b0_p39_32 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 168717564786857500⟩), (true, ⟨false, 168717565094922697⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) .leafJointInward))))) (.split 1 (.leaf ⟨⟨[], [(false, ⟨false, 162597665338405813⟩), (true, ⟨false, 162597709995149973⟩), (true, ⟨false, 162597671228834991⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [(false, ⟨false, 170689247895876430⟩), (true, ⟨false, 170689224945324312⟩), (false, ⟨false, 170689207200388479⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 124774570183487877⟩), (true, ⟨false, 82405281486772528⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward)) .leafJointInward) (.leaf ⟨⟨[(false, ⟨false, 173337528044372813⟩), (true, ⟨false, 173337528044372813⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_b0_p39_32 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 5
      specTight_b0_p39.rootBoxShift t_b0_p39_32 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_33 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p39_33 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 6
      specTight_b0_p39.rootBoxShift t_b0_p39_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_34 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p39_34 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 7
      specTight_b0_p39.rootBoxShift t_b0_p39_34 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_35 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p39_35 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 8
      specTight_b0_p39.rootBoxShift t_b0_p39_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_36 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p39_36 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 9
      specTight_b0_p39.rootBoxShift t_b0_p39_36 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_37 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p39_37 :
    checkSlimSubtree1011Fast sqN_b0_p39 rc0_b0_p39 specTight_b0_p39 10
      specTight_b0_p39.rootBoxShift t_b0_p39_37 = true := by
  prawitz_kernel_rfl

private def roots_b0_p39 : List SlimCountTree1011 :=
  [t_b0_p39_1, t_b0_p39_2, t_b0_p39_3, t_b0_p39_10, t_b0_p39_31, t_b0_p39_32, t_b0_p39_33, t_b0_p39_34, t_b0_p39_35, t_b0_p39_36, t_b0_p39_37]

private theorem roots_b0_p39_ok :
    checkSlimCountForest1011Fast specTight_b0_p39 roots_b0_p39 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p39_eq rc0_b0_p39_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p39_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p39_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p39_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p39_10
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p39_31
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p39_32
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p39_33
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p39_34
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p39_35
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p39_36
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p39_37
    (by decide))))))))))))

theorem b0_p39_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p39 P H) :
    Real.sqrt (spec_b0_p39.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p39.n H - gaussianCDF (H / Real.sqrt (spec_b0_p39.n : ℝ))) ≤
      spec_b0_p39.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p39) (checkScalarTightSpec_sound tight_b0_p39_ok hyp) roots_b0_p39_ok

theorem b0_p39_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p39 P H) :
    Real.sqrt (spec_b0_p39.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p39.n H - gaussianCDF (H / Real.sqrt (spec_b0_p39.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p39) (checkScalarTightSpec_sound tight_b0_p39_ok hyp) (by prawitz_kernel_rfl) roots_b0_p39_ok

end BerryEsseen.Data.Compact10To11.N10

end
