module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p38 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨38, 100⟩, pU := ⟨39, 100⟩,
    lamMax := ⟨473063, 1000000⟩, d0 := ⟨67229, 500000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨12, 5⟩,
    outer0 := ⟨17393, 40000⟩, outer1 := ⟨612237, 1000000⟩,
    hMinus := ⟨2009839, 1000000⟩, hPlus := ⟨711863, 500000⟩,
    dCap := ⟨638309, 500000⟩,
    bCharge := ⟨18491, 1000000⟩, gCharge := ⟨4678521, 500000⟩, hCharge := ⟨2659533, 1000000⟩,
    gapA := ⟨121259, 250000⟩, gapB := ⟨934317, 1000000⟩,
    quads := [
    { a := ⟨false, 960713, 1000000⟩, fPlus := ⟨false, 48859, 250000⟩, fMinus := ⟨false, 188433, 250000⟩, qBudget := ⟨301129, 500000⟩ },
    { a := ⟨false, 1010829, 1000000⟩, fPlus := ⟨false, 48859, 250000⟩, fMinus := ⟨false, 188433, 250000⟩, qBudget := ⟨630681, 1000000⟩ },
    { a := ⟨false, 120097, 125000⟩, fPlus := ⟨false, 6107, 31250⟩, fMinus := ⟨false, 753779, 1000000⟩, qBudget := ⟨301151, 500000⟩ },
    { a := ⟨false, 1010897, 1000000⟩, fPlus := ⟨false, 6107, 31250⟩, fMinus := ⟨false, 753779, 1000000⟩, qBudget := ⟨630727, 1000000⟩ },
    { a := ⟨false, 445641, 500000⟩, fPlus := ⟨false, 96881, 500000⟩, fMinus := ⟨false, 380099, 500000⟩, qBudget := ⟨152077, 250000⟩ },
    { a := ⟨false, 469261, 500000⟩, fPlus := ⟨false, 96881, 500000⟩, fMinus := ⟨false, 380099, 500000⟩, qBudget := ⟨318503, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 58719, 500000⟩, ⟨false, 60903, 200000⟩)),
    useAlloc := false }

private def sqN_bn_p38 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_bn_p38_eq :
    sqN_bn_p38 = sqrtCheckedF (DInterval.ofNat spec_bn_p38.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p38 : ProbSlabCache :=
  { n := 13, pL := ⟨38, 100⟩, pU := ⟨39, 100⟩,
    massTbl := [(⟨false, 1866756168051275⟩, ⟨false, 2306172044579446⟩), (⟨false, 15515497986917981⟩, ⟨false, 18374983710036239⟩), (⟨false, 59518467687521388⟩, ⟨false, 67572520740133266⟩), (⟨false, 139526899660910762⟩, ⟨false, 151856525104170458⟩), (⟨false, 223014306835061885⟩, ⟨false, 232683385240261670⟩), (⟨false, 256649251472481582⟩, ⟨false, 256852989232069230⟩), (⟨false, 209778236183311224⟩, ⟨false, 218782968468345996⟩), (⟨false, 128573757660737532⟩, ⟨false, 139877635578123300⟩), (⟨false, 59102453118241962⟩, ⟨false, 67072472797707234⟩), (⟨false, 20124491205136175⟩, ⟨false, 23823555911754170⟩), (⟨false, 4933746230936666⟩, ⟨false, 6092581511858556⟩), (⟨false, 824702449159446⟩, ⟨false, 1062342826955982⟩), (⟨false, 84243798570048⟩, ⟨false, 113200465167439⟩), (⟨false, 3971791992136⟩, ⟨false, 5567235991842⟩)],
    cumHiTbl := [⟨false, 2306172044579446⟩, ⟨false, 20681155754615685⟩, ⟨false, 88253676494748951⟩, ⟨false, 240110201598919409⟩, ⟨false, 472793586839181079⟩, ⟨false, 729495902168759626⟩, ⟨false, 939274138352072566⟩, ⟨false, 1067847896012813530⟩, ⟨false, 1126950349131056779⟩, ⟨false, 1147074840336193669⟩, ⟨false, 1152008586567130621⟩, ⟨false, 1152833289016290223⟩, ⟨false, 1152917532814860297⟩, ⟨false, 1152921504606852434⟩],
    cdfMidTbl := [⟨⟨false, 2075755727506519⟩, ⟨false, 2075755727506520⟩⟩, ⟨⟨false, 18968694615588022⟩, ⟨false, 18968694615588049⟩⟩, ⟨⟨false, 82420221170820994⟩, ⟨false, 82420221170821099⟩⟩, ⟨⟨false, 228066408141775664⟩, ⟨false, 228066408141776055⟩⟩, ⟨⟨false, 456008611328026074⟩, ⟨false, 456008611328027180⟩⟩, ⟨⟨false, 712860557357410065⟩, ⟨false, 712860557357412458⟩⟩, ⟨⟨false, 927251883582478629⟩, ⟨false, 927251883582482738⟩⟩, ⟨⟨false, 1061464339837194897⟩, ⟨false, 1061464339837202438⟩⟩, ⟨⟨false, 1124478724786055814⟩, ⟨false, 1124478724786064642⟩⟩, ⟨⟨false, 1146394296787240104⟩, ⟨false, 1146394296787250362⟩⟩, ⟨⟨false, 1151882098556642342⟩, ⟨false, 1151882098556652886⟩⟩, ⟨⟨false, 1152819040322150012⟩, ⟨false, 1152819040322160634⟩⟩, ⟨⟨false, 1152916797118822222⟩, ⟨false, 1152916797118832857⟩⟩, ⟨⟨false, 1152921504606842084⟩, ⟨false, 1152921504606852721⟩⟩] }

private theorem rc0_bn_p38_eq :
    rc0_bn_p38 = buildProbSlabCache spec_bn_p38.n
      spec_bn_p38.rootBoxShift.pL spec_bn_p38.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p38_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_1 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 0
      spec_bn_p38.rootBoxShift t_bn_p38_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_2 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 1
      spec_bn_p38.rootBoxShift t_bn_p38_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_3 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 2
      spec_bn_p38.rootBoxShift t_bn_p38_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_4 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 3
      spec_bn_p38.rootBoxShift t_bn_p38_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_5 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 3 (.slim (.leaf ⟨⟨[], [], (.ownSingle 4)⟩, [], [], 0, true⟩)) (.split 1 (.split 3 (.split 1 (.leafRhoFloor ⟨9391883, 1000000000⟩ ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.split 1 (.leafRhoFloor ⟨9391883, 1000000000⟩ ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩) (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)))) (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p38_5 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_6 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p38_6 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨473063, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_7 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 24013424494679976⟩), (false, ⟨false, 23291205658728133⟩), (false, ⟨false, 22930096240752211⟩), (false, ⟨false, 22839818886258230⟩), (false, ⟨false, 22817249547634735⟩), (false, ⟨false, 22805964878322987⟩), (false, ⟨false, 22800322543667113⟩), (false, ⟨false, 22797501376339176⟩), (true, ⟨false, 5777750687614744⟩), (true, ⟨false, 5766466018302996⟩), (true, ⟨false, 5760823683647122⟩), (true, ⟨false, 5758002516319185⟩)], [(false, ⟨false, 22739292759830728⟩), (false, ⟨false, 22710188451576504⟩), (false, ⟨false, 22695636297449392⟩), (false, ⟨false, 22688360220385836⟩), (false, ⟨false, 22684722181854058⟩), (false, ⟨false, 22682903162588169⟩), (false, ⟨false, 22675738997842729⟩), (false, ⟨false, 22672156915470009⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 6, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 4568378936931468⟩), (false, ⟨false, 3426284202698601⟩), (false, ⟨false, 2855236835582167⟩), (true, ⟨false, 22333920901555880⟩), (true, ⟨false, 21762873534439446⟩), (true, ⟨false, 21477349850881229⟩), (true, ⟨false, 21334588009102121⟩), (true, ⟨false, 21263207088212567⟩), (true, ⟨false, 21254284473101372⟩), (true, ⟨false, 21249823165545775⟩), (true, ⟨false, 21247592511767976⟩)], [(true, ⟨false, 21138778432169739⟩), (true, ⟨false, 21125176672219959⟩), (true, ⟨false, 21118375792245069⟩), (true, ⟨false, 21114975352257624⟩), (true, ⟨false, 21113275132263902⟩), (true, ⟨false, 21112425022267041⟩), (true, ⟨false, 21110790802024051⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p38_7 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_8 : SlimCountTreeJ := .split 1 t_bn_p38_6 t_bn_p38_7

private theorem ok_bn_p38_8 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_8 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨473063, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_6 ok_bn_p38_7

private def t_bn_p38_9 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_bn_p38_9 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_10 : SlimCountTreeJ := .split 3 t_bn_p38_8 t_bn_p38_9

private theorem ok_bn_p38_10 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_8 ok_bn_p38_9

private def pc_bn_p38_11 : ProbSlabCache :=
  { n := 13, pL := ⟨76, 200⟩, pU := ⟨77, 200⟩,
    massTbl := [(⟨false, 2075755727506519⟩, ⟨false, 2306172044579446⟩), (⟨false, 16892938888081503⟩, ⟨false, 18374983710036239⟩), (⟨false, 63451526555232972⟩, ⟨false, 67572520740133266⟩), (⟨false, 145646186970954670⟩, ⟨false, 151856525104170458⟩), (⟨false, 227942203186250410⟩, ⟨false, 232683385240261670⟩), (⟨false, 256702315329577260⟩, ⟨false, 256852989232069230⟩), (⟨false, 209778236183311224⟩, ⟨false, 214391326225070280⟩), (⟨false, 128573757660737532⟩, ⟨false, 134212456254719700⟩), (⟨false, 59102453118241962⟩, ⟨false, 63014384948862204⟩), (⟨false, 20124491205136175⟩, ⟨false, 21915572001185720⟩), (⟨false, 4933746230936666⟩, ⟨false, 5487801769402524⟩), (⟨false, 824702449159446⟩, ⟨false, 936941765507748⟩), (⟨false, 84243798570048⟩, ⟨false, 97756796672223⟩), (⟨false, 3971791992136⟩, ⟨false, 4707488019864⟩)],
    cumHiTbl := [⟨false, 2306172044579446⟩, ⟨false, 20681155754615685⟩, ⟨false, 88253676494748951⟩, ⟨false, 240110201598919409⟩, ⟨false, 472793586839181079⟩, ⟨false, 729495902168759626⟩, ⟨false, 939274138352072566⟩, ⟨false, 1067847896012813530⟩, ⟨false, 1126950349131056779⟩, ⟨false, 1147074840336193669⟩, ⟨false, 1152008586567130621⟩, ⟨false, 1152833289016290223⟩, ⟨false, 1152917532814860297⟩, ⟨false, 1152921504606852434⟩],
    cdfMidTbl := [⟨⟨false, 2188165895823940⟩, ⟨false, 2188165895823942⟩⟩, ⟨⟨false, 19808659688511453⟩, ⟨false, 19808659688511468⟩⟩, ⟨⟨false, 85296972650807547⟩, ⟨false, 85296972650807640⟩⟩, ⟨⟨false, 234037634885010443⟩, ⟨false, 234037634885010822⟩⟩, ⟨⟨false, 464374895227449693⟩, ⟨false, 464374895227450787⟩⟩, ⟨⟨false, 721196277811691883⟩, ⟨false, 721196277811694264⟩⟩, ⟨⟨false, 933307865047259331⟩, ⟨false, 933307865047263428⟩⟩, ⟨⟨false, 1064696823942165615⟩, ⟨false, 1064696823942171428⟩⟩, ⟨⟨false, 1125736836222289206⟩, ⟨false, 1125736836222296306⟩⟩, ⟨⟨false, 1146742508464436656⟩, ⟨false, 1146742508464444471⟩⟩, ⟨⟨false, 1151947152760871382⟩, ⟨false, 1151947152760879769⟩⟩, ⟨⟨false, 1152826406250773286⟩, ⟨false, 1152826406250781829⟩⟩, ⟨⟨false, 1152917179384346161⟩, ⟨false, 1152917179384354717⟩⟩, ⟨⟨false, 1152921504606842781⟩, ⟨false, 1152921504606851339⟩⟩] }

private theorem pc_bn_p38_11_eq :
    pc_bn_p38_11 = buildProbSlabCache spec_bn_p38.n ⟨76, 200⟩ ⟨77, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p38_12 : ProbSlabCache :=
  { n := 13, pL := ⟨77, 200⟩, pU := ⟨78, 200⟩,
    massTbl := [(⟨false, 1866756168051275⟩, ⟨false, 2075755727506520⟩), (⟨false, 15515497986917981⟩, ⟨false, 16892938888081529⟩), (⟨false, 59518467687521388⟩, ⟨false, 63451526555233050⟩), (⟨false, 139526899660910762⟩, ⟨false, 145646186970954956⟩), (⟨false, 223014306835061885⟩, ⟨false, 227942203186251125⟩), (⟨false, 256649251472481582⟩, ⟨false, 256851946029385278⟩), (⟨false, 214391326225068564⟩, ⟨false, 218782968468345996⟩), (⟨false, 134212456254716268⟩, ⟨false, 139877635578123300⟩), (⟨false, 63014384948860917⟩, ⟨false, 67072472797707234⟩), (⟨false, 21915572001184290⟩, ⟨false, 23823555911754170⟩), (⟨false, 5487801769402238⟩, ⟨false, 6092581511858556⟩), (⟨false, 936941765507670⟩, ⟨false, 1062342826955982⟩), (⟨false, 97756796672210⟩, ⟨false, 113200465167439⟩), (⟨false, 4707488019862⟩, ⟨false, 5567235991842⟩)],
    cumHiTbl := [⟨false, 2075755727506520⟩, ⟨false, 18968694615588049⟩, ⟨false, 82420221170821099⟩, ⟨false, 228066408141776055⟩, ⟨false, 456008611328027180⟩, ⟨false, 712860557357412458⟩, ⟨false, 927251883582482738⟩, ⟨false, 1061464339837202438⟩, ⟨false, 1124478724786064642⟩, ⟨false, 1146394296787250362⟩, ⟨false, 1151882098556652886⟩, ⟨false, 1152819040322160634⟩, ⟨false, 1152916797118832857⟩, ⟨false, 1152921504606852721⟩],
    cdfMidTbl := [⟨⟨false, 1968697316505865⟩, ⟨false, 1968697316505867⟩⟩, ⟨⟨false, 18160228307360227⟩, ⟨false, 18160228307360255⟩⟩, ⟨⟨false, 79621958191011493⟩, ⟨false, 79621958191011599⟩⟩, ⟨⟨false, 222196447240841759⟩, ⟨false, 222196447240842151⟩⟩, ⟨⟨false, 447696914615573594⟩, ⟨false, 447696914615574701⟩⟩, ⟨⟨false, 704491324401492599⟩, ⟨false, 704491324401494993⟩⟩, ⟨⟨false, 921107017010022671⟩, ⟨false, 921107017010026781⟩⟩, ⟨⟨false, 1058149598048071643⟩, ⟨false, 1058149598048077469⟩⟩, ⟨⟨false, 1123174904356940978⟩, ⟨false, 1123174904356949378⟩⟩, ⟨⟨false, 1146029603853255378⟩, ⟨false, 1146029603853264493⟩⟩, ⟨⟨false, 1151813242093139168⟩, ⟨false, 1151813242093148569⟩⟩, ⟨⟨false, 1152811161121542062⟩, ⟨false, 1152811161121551619⟩⟩, ⟨⟨false, 1152916383876237601⟩, ⟨false, 1152916383876247171⟩⟩, ⟨⟨false, 1152921504606842878⟩, ⟨false, 1152921504606852450⟩⟩] }

private theorem pc_bn_p38_12_eq :
    pc_bn_p38_12 = buildProbSlabCache spec_bn_p38.n ⟨77, 200⟩ ⟨78, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p38_13 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p38_13 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_14 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p38_14 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 4
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_14 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_15 : SlimCountTreeJ := .split 0 t_bn_p38_13 t_bn_p38_14

private theorem ok_bn_p38_15 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_15 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_13 ok_bn_p38_14

private def t_bn_p38_16 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))))

private theorem ok_bn_p38_16 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_17 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p38_17 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_17 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_18 : SlimCountTreeJ := .split 3 t_bn_p38_16 t_bn_p38_17

private theorem ok_bn_p38_18 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_16 ok_bn_p38_17

private def t_bn_p38_19 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_19 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_19 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_20 : SlimCountTreeJ := .split 2 t_bn_p38_18 t_bn_p38_19

private theorem ok_bn_p38_20 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_18 ok_bn_p38_19

private def t_bn_p38_21 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_bn_p38_21 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 4
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_22 : SlimCountTreeJ := .split 0 t_bn_p38_20 t_bn_p38_21

private theorem ok_bn_p38_22 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_22 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_20 ok_bn_p38_21

private def t_bn_p38_23 : SlimCountTreeJ := .split 1 t_bn_p38_15 t_bn_p38_22

private theorem ok_bn_p38_23 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_15 ok_bn_p38_22

private def t_bn_p38_24 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_24 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_24 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_25 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p38_25 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_25 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_26 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p38_26 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_26 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_27 : SlimCountTreeJ := .split 3 t_bn_p38_25 t_bn_p38_26

private theorem ok_bn_p38_27 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_25 ok_bn_p38_26

private def t_bn_p38_28 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_28 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_29 : SlimCountTreeJ := .split 2 t_bn_p38_27 t_bn_p38_28

private theorem ok_bn_p38_29 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_27 ok_bn_p38_28

private def t_bn_p38_30 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_bn_p38_30 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 4
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_30 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_31 : SlimCountTreeJ := .split 0 t_bn_p38_29 t_bn_p38_30

private theorem ok_bn_p38_31 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_31 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_29 ok_bn_p38_30

private def t_bn_p38_32 : SlimCountTreeJ := .split 1 t_bn_p38_24 t_bn_p38_31

private theorem ok_bn_p38_32 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_24 ok_bn_p38_31

private def t_bn_p38_33 : SlimCountTreeJ := .split 3 t_bn_p38_23 t_bn_p38_32

private theorem ok_bn_p38_33 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_33 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_23 ok_bn_p38_32

private def t_bn_p38_34 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p38_34 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_35 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p38_35 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_35 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_36 : SlimCountTreeJ := .split 3 t_bn_p38_34 t_bn_p38_35

private theorem ok_bn_p38_36 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_34 ok_bn_p38_35

private def t_bn_p38_37 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_37 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_38 : SlimCountTreeJ := .split 2 t_bn_p38_36 t_bn_p38_37

private theorem ok_bn_p38_38 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_36 ok_bn_p38_37

private def t_bn_p38_39 : SlimCountTreeJ := .split 1 t_bn_p38_33 t_bn_p38_38

private theorem ok_bn_p38_39 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_33 ok_bn_p38_38

private def t_bn_p38_40 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p38_40 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_41 : SlimCountTreeJ :=
  (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p38_41 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_41 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_42 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p38_42 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_43 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))) .leafJointInward)

private theorem ok_bn_p38_43 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 4
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_43 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_44 : SlimCountTreeJ := .split 0 t_bn_p38_42 t_bn_p38_43

private theorem ok_bn_p38_44 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_44 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_42 ok_bn_p38_43

private def t_bn_p38_45 : SlimCountTreeJ := .split 1 t_bn_p38_41 t_bn_p38_44

private theorem ok_bn_p38_45 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_41 ok_bn_p38_44

private def t_bn_p38_46 : SlimCountTreeJ := .split 3 t_bn_p38_40 t_bn_p38_45

private theorem ok_bn_p38_46 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_40 ok_bn_p38_45

private def t_bn_p38_47 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 61311739658479518⟩), (false, ⟨false, 53082917036509881⟩), (false, ⟨false, 51025711381017471⟩), (false, ⟨false, 49997108553271266⟩), (false, ⟨false, 49482807139398164⟩), (false, ⟨false, 49225656432461613⟩), (false, ⟨false, 49193512594094544⟩), (true, ⟨false, 16457645243939274⟩), (true, ⟨false, 8228822621969637⟩), (true, ⟨false, 4114411310984818⟩), (true, ⟨false, 3085808483238613⟩), (true, ⟨false, 2828657776302062⟩), (true, ⟨false, 2812585857118527⟩)], [(false, ⟨false, 48108658049205969⟩), (false, ⟨false, 47566230776761681⟩), (false, ⟨false, 47295017140539537⟩), (false, ⟨false, 47159410322428465⟩), (false, ⟨false, 47091606913372929⟩), (false, ⟨false, 47057705208845161⟩), (false, ⟨false, 47040754356581277⟩), (false, ⟨false, 47032278930449335⟩), (false, ⟨false, 47028041217383364⟩), (false, ⟨false, 47025922360850379⟩), (false, ⟨false, 47024862932583886⟩), (true, ⟨false, 2109439392838895⟩), (true, ⟨false, 1757866160699079⟩), (true, ⟨false, 1746879497194709⟩), (true, ⟨false, 1741386165442524⟩), (true, ⟨false, 1738639499566432⟩), (true, ⟨false, 1737266166628386⟩), (true, ⟨false, 1736579500159363⟩), (false, ⟨false, 46753516867828430⟩), (false, ⟨false, 46617843835450702⟩), (false, ⟨false, 46550007319261838⟩), (false, ⟨false, 46516089061167406⟩), (false, ⟨false, 46499129932120190⟩), (false, ⟨false, 46490650367596582⟩), (false, ⟨false, 46486410585334778⟩), (false, ⟨false, 46484290694203876⟩), (false, ⟨false, 46483230748638425⟩), (false, ⟨false, 46482700775855700⟩), (true, ⟨false, 1628043281399402⟩), (true, ⟨false, 1573775172019422⟩), (true, ⟨false, 1546641117329432⟩), (true, ⟨false, 1533074089984437⟩), (true, ⟨false, 1526290576311939⟩), (true, ⟨false, 1525442637102876⟩), (true, ⟨false, 1525018667498345⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p38_47 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_47 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_48 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4], 4, true⟩)) .leafJointInward)) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 24)⟩, [], [4], 4, true⟩)) .leafJointInward))) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p38_48 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_48 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_49 : SlimCountTreeJ := .split 3 t_bn_p38_47 t_bn_p38_48

private theorem ok_bn_p38_49 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_49 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_47 ok_bn_p38_48

private def t_bn_p38_50 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_50 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_50 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_51 : SlimCountTreeJ := .split 2 t_bn_p38_49 t_bn_p38_50

private theorem ok_bn_p38_51 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_49 ok_bn_p38_50

private def t_bn_p38_52 : SlimCountTreeJ := .split 1 t_bn_p38_46 t_bn_p38_51

private theorem ok_bn_p38_52 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_46 ok_bn_p38_51

private def t_bn_p38_53 : SlimCountTreeJ := .split 3 t_bn_p38_39 t_bn_p38_52

private theorem ok_bn_p38_53 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_53 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_39 ok_bn_p38_52

private def t_bn_p38_54 : SlimCountTreeJ := .split 1 t_bn_p38_10 t_bn_p38_53

private theorem ok_bn_p38_54 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_54 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_10 ok_bn_p38_53

private def t_bn_p38_55 : SlimCountTreeJ := .split 3 t_bn_p38_5 t_bn_p38_54

private theorem ok_bn_p38_55 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_55 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_5 ok_bn_p38_54

private def t_bn_p38_56 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_56 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 2000000⟩, lamU := ⟨946126, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_57 : SlimCountTreeJ := .split 1 t_bn_p38_55 t_bn_p38_56

private theorem ok_bn_p38_57 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 4
      spec_bn_p38.rootBoxShift t_bn_p38_57 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 2000000⟩, lamU := ⟨946126, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_55 ok_bn_p38_56

private def t_bn_p38_58 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p38_58 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨473063, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_58 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_59 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p38_59 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_59 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_60 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p38_60 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_60 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_61 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))))

private theorem ok_bn_p38_61 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_61 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_62 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_bn_p38_62 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_62 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_63 : SlimCountTreeJ := .split 2 t_bn_p38_61 t_bn_p38_62

private theorem ok_bn_p38_63 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_63 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_61 ok_bn_p38_62

private def t_bn_p38_64 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_bn_p38_64 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_64 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_65 : SlimCountTreeJ := .split 0 t_bn_p38_63 t_bn_p38_64

private theorem ok_bn_p38_65 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_65 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_63 ok_bn_p38_64

private def t_bn_p38_66 : SlimCountTreeJ := .split 1 t_bn_p38_60 t_bn_p38_65

private theorem ok_bn_p38_66 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_66 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_60 ok_bn_p38_65

private def t_bn_p38_67 : SlimCountTreeJ := .split 3 t_bn_p38_59 t_bn_p38_66

private theorem ok_bn_p38_67 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_67 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_59 ok_bn_p38_66

private def t_bn_p38_68 : SlimCountTreeJ := .split 1 t_bn_p38_58 t_bn_p38_67

private theorem ok_bn_p38_68 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_68 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨473063, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_58 ok_bn_p38_67

private def t_bn_p38_69 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_69 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨473063, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_69 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_70 : SlimCountTreeJ :=
  (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))) (.split 1 (.leafRhoFloor ⟨9391883, 1000000000⟩ ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩) (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩))))

private theorem ok_bn_p38_70 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨473063, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_70 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_71 : SlimCountTreeJ :=
  (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))) (.leafRhoFloor ⟨16382202, 1000000000⟩ ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))

private theorem ok_bn_p38_71 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨473063, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_71 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_72 : SlimCountTreeJ := .split 0 t_bn_p38_70 t_bn_p38_71

private theorem ok_bn_p38_72 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨473063, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_72 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨473063, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨473063, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_70 ok_bn_p38_71

private def t_bn_p38_73 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))))

private theorem ok_bn_p38_73 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨473063, 16000000⟩, lamU := ⟨946126, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_73 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_74 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))))

private theorem ok_bn_p38_74 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨473063, 16000000⟩, lamU := ⟨946126, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_74 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_75 : SlimCountTreeJ := .split 0 t_bn_p38_73 t_bn_p38_74

private theorem ok_bn_p38_75 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 16000000⟩, lamU := ⟨946126, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_75 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨473063, 16000000⟩, lamU := ⟨946126, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨473063, 16000000⟩, lamU := ⟨946126, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_73 ok_bn_p38_74

private def t_bn_p38_76 : SlimCountTreeJ := .split 1 t_bn_p38_72 t_bn_p38_75

private theorem ok_bn_p38_76 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨473063, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_76 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨473063, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 16000000⟩, lamU := ⟨946126, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_72 ok_bn_p38_75

private def t_bn_p38_77 : SlimCountTreeJ := .split 3 t_bn_p38_69 t_bn_p38_76

private theorem ok_bn_p38_77 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨473063, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_77 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨473063, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨473063, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_69 ok_bn_p38_76

private def t_bn_p38_78 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p38_78 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_78 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_79 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_79 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 32000000⟩, lamU := ⟨2365315, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_79 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_80 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))))))

private theorem ok_bn_p38_80 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 32000000⟩, lamU := ⟨2838378, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_80 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_81 : SlimCountTreeJ := .split 1 t_bn_p38_79 t_bn_p38_80

private theorem ok_bn_p38_81 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_81 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 32000000⟩, lamU := ⟨2365315, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 32000000⟩, lamU := ⟨2838378, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_79 ok_bn_p38_80

private def t_bn_p38_82 : SlimCountTreeJ := .split 3 t_bn_p38_78 t_bn_p38_81

private theorem ok_bn_p38_82 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_82 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_78 ok_bn_p38_81

private def t_bn_p38_83 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p38_83 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_83 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_84 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_84 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 32000000⟩, lamU := ⟨2365315, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_84 = true := by
  prawitz_kernel_rfl

private def pc_bn_p38_85 : ProbSlabCache :=
  { n := 13, pL := ⟨154, 400⟩, pU := ⟨155, 400⟩,
    massTbl := [(⟨false, 1968697316505865⟩, ⟨false, 2075755727506520⟩), (⟨false, 16191530990854362⟩, ⟨false, 16892938888081529⟩), (⟨false, 61461729883651266⟩, ⟨false, 63451526555233050⟩), (⟨false, 142574489049830266⟩, ⟨false, 145646186970954956⟩), (⟨false, 225500467374731835⟩, ⟨false, 227942203186251125⟩), (⟨false, 256794409785919005⟩, ⟨false, 256851946029385278⟩), (⟨false, 214391326225068564⟩, ⟨false, 216615692608531788⟩), (⟨false, 134212456254716268⟩, ⟨false, 137042581038050688⟩), (⟨false, 63014384948860917⟩, ⟨false, 65025306308871909⟩), (⟨false, 21915572001184290⟩, ⟨false, 22854699496315115⟩), (⟨false, 5487801769402238⟩, ⟨false, 5783638239884076⟩), (⟨false, 936941765507670⟩, ⟨false, 997919028403050⟩), (⟨false, 97756796672210⟩, ⟨false, 105222754695552⟩), (⟨false, 4707488019862⟩, ⟨false, 5120730605279⟩)],
    cumHiTbl := [⟨false, 2075755727506520⟩, ⟨false, 18968694615588049⟩, ⟨false, 82420221170821099⟩, ⟨false, 228066408141776055⟩, ⟨false, 456008611328027180⟩, ⟨false, 712860557357412458⟩, ⟨false, 927251883582482738⟩, ⟨false, 1061464339837202438⟩, ⟨false, 1124478724786064642⟩, ⟨false, 1146394296787250362⟩, ⟨false, 1151882098556652886⟩, ⟨false, 1152819040322160634⟩, ⟨false, 1152916797118832857⟩, ⟨false, 1152921504606852721⟩],
    cdfMidTbl := [⟨⟨false, 2021572432113747⟩, ⟨false, 2021572432113749⟩⟩, ⟨⟨false, 18560587625190968⟩, ⟨false, 18560587625190996⟩⟩, ⟨⟨false, 81011370044671982⟩, ⟨false, 81011370044672088⟩⟩, ⟨⟨false, 225118776320174938⟩, ⟨false, 225118776320175330⟩⟩, ⟨⟨false, 451845805541816458⟩, ⟨false, 451845805541817565⟩⟩, ⟨⟨false, 708679967768042185⟩, ⟨false, 708679967768044579⟩⟩, ⟨⟨false, 924190507151351641⟩, ⟨false, 924190507151355751⟩⟩, ⟨⟨false, 1059817302812130349⟩, ⟨false, 1059817302812136175⟩⟩, ⟨⟨false, 1123832597912712031⟩, ⟨false, 1123832597912719144⟩⟩, ⟨⟨false, 1146214048677681041⟩, ⟨false, 1146214048677688869⟩⟩, ⟨⟨false, 1151848157261286257⟩, ⟨false, 1151848157261294371⟩⟩, ⟨⟨false, 1152815166825626531⟩, ⟨false, 1152815166825634723⟩⟩, ⟨⟨false, 1152916594509055291⟩, ⟨false, 1152916594509063509⟩⟩, ⟨⟨false, 1152921504606843085⟩, ⟨false, 1152921504606851304⟩⟩] }

private theorem pc_bn_p38_85_eq :
    pc_bn_p38_85 = buildProbSlabCache spec_bn_p38.n ⟨154, 400⟩ ⟨155, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p38_86 : ProbSlabCache :=
  { n := 13, pL := ⟨155, 400⟩, pU := ⟨156, 400⟩,
    massTbl := [(⟨false, 1866756168051275⟩, ⟨false, 1968697316505867⟩), (⟨false, 15515497986917981⟩, ⟨false, 16191530990854388⟩), (⟨false, 59518467687521388⟩, ⟨false, 61461729883651344⟩), (⟨false, 139526899660910762⟩, ⟨false, 142574489049830552⟩), (⟨false, 223014306835061885⟩, ⟨false, 225500467374732550⟩), (⟨false, 256649251472481582⟩, ⟨false, 256794409785920292⟩), (⟨false, 216615692608530072⟩, ⟨false, 218782968468345996⟩), (⟨false, 137042581038048972⟩, ⟨false, 139877635578123300⟩), (⟨false, 65025306308869335⟩, ⟨false, 67072472797707234⟩), (⟨false, 22854699496314400⟩, ⟨false, 23823555911754170⟩), (⟨false, 5783638239883790⟩, ⟨false, 6092581511858556⟩), (⟨false, 997919028402894⟩, ⟨false, 1062342826955982⟩), (⟨false, 105222754695539⟩, ⟨false, 113200465167439⟩), (⟨false, 5120730605277⟩, ⟨false, 5567235991842⟩)],
    cumHiTbl := [⟨false, 1968697316505867⟩, ⟨false, 18160228307360255⟩, ⟨false, 79621958191011599⟩, ⟨false, 222196447240842151⟩, ⟨false, 447696914615574701⟩, ⟨false, 704491324401494993⟩, ⟨false, 921107017010026781⟩, ⟨false, 1058149598048077469⟩, ⟨false, 1123174904356949378⟩, ⟨false, 1146029603853264493⟩, ⟨false, 1151813242093148569⟩, ⟨false, 1152811161121551619⟩, ⟨false, 1152916383876247171⟩, ⟨false, 1152921504606852450⟩],
    cdfMidTbl := [⟨⟨false, 1917101370022355⟩, ⟨false, 1917101370022357⟩⟩, ⟨⟨false, 17767491633826815⟩, ⟨false, 17767491633826830⟩⟩, ⟨⟨false, 78251802947240127⟩, ⟨false, 78251802947240220⟩⟩, ⟨⟨false, 219299402813079937⟩, ⟨false, 219299402813080316⟩⟩, ⟨⟨false, 443562202190769867⟩, ⟨false, 443562202190770961⟩⟩, ⟨⟨false, 700294952889400788⟩, ⟨false, 700294952889403169⟩⟩, ⟨⟨false, 918001525397306412⟩, ⟨false, 918001525397310509⟩⟩, ⟨⟨false, 1056461124681474288⟩, ⟨false, 1056461124681480101⟩⟩, ⟨⟨false, 1122505504094628573⟩, ⟨false, 1122505504094635673⟩⟩, ⟨⟨false, 1145840884687096803⟩, ⟨false, 1145840884687104618⟩⟩, ⟨⟨false, 1151777329156837159⟩, ⟨false, 1151777329156845260⟩⟩, ⟨⟨false, 1152807019190350417⟩, ⟨false, 1152807019190358596⟩⟩, ⟨⟨false, 1152916164930099086⟩, ⟨false, 1152916164930107291⟩⟩, ⟨⟨false, 1152921504606843122⟩, ⟨false, 1152921504606851328⟩⟩] }

private theorem pc_bn_p38_86_eq :
    pc_bn_p38_86 = buildProbSlabCache spec_bn_p38.n ⟨155, 400⟩ ⟨156, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p38_87 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))))))

private theorem ok_bn_p38_87 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_85 spec_bn_p38 5
      { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨2365315, 32000000⟩, lamU := ⟨2838378, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_87 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_88 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))))))

private theorem ok_bn_p38_88 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨2365315, 32000000⟩, lamU := ⟨2838378, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_88 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_89 : SlimCountTreeJ := .split 0 t_bn_p38_87 t_bn_p38_88

private theorem ok_bn_p38_89 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 32000000⟩, lamU := ⟨2838378, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_89 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨2365315, 32000000⟩, lamU := ⟨2838378, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨2365315, 32000000⟩, lamU := ⟨2838378, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_85_eq pc_bn_p38_86_eq ok_bn_p38_87 ok_bn_p38_88

private def t_bn_p38_90 : SlimCountTreeJ := .split 1 t_bn_p38_84 t_bn_p38_89

private theorem ok_bn_p38_90 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_90 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 32000000⟩, lamU := ⟨2365315, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 32000000⟩, lamU := ⟨2838378, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_84 ok_bn_p38_89

private def t_bn_p38_91 : SlimCountTreeJ := .split 3 t_bn_p38_83 t_bn_p38_90

private theorem ok_bn_p38_91 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_91 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_83 ok_bn_p38_90

private def t_bn_p38_92 : SlimCountTreeJ := .split 0 t_bn_p38_82 t_bn_p38_91

private theorem ok_bn_p38_92 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_92 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_82 ok_bn_p38_91

private def t_bn_p38_93 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_93 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 32000000⟩, lamU := ⟨3311441, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_93 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_94 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_94 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨3311441, 32000000⟩, lamU := ⟨3784504, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_94 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_95 : SlimCountTreeJ := .split 1 t_bn_p38_93 t_bn_p38_94

private theorem ok_bn_p38_95 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_95 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 32000000⟩, lamU := ⟨3311441, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨3311441, 32000000⟩, lamU := ⟨3784504, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_93 ok_bn_p38_94

private def t_bn_p38_96 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_96 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_96 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_97 : SlimCountTreeJ := .split 3 t_bn_p38_95 t_bn_p38_96

private theorem ok_bn_p38_97 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_97 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_95 ok_bn_p38_96

private def t_bn_p38_98 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13260620], [0, 0, 0, 12695318], [0, 0, 0, 12130017], [0, 0, 0, 11564715], [0, 0, 0, 10999413]⟩) (.active ⟨[9887922, 0, 0, 0], [9322620, 0, 0, 0], [8757319, 0, 0, 0], [8192017, 0, 0, 0], [7626715, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 67514327402754349⟩), (false, ⟨false, 61888133452524820⟩), (false, ⟨false, 59075036477410055⟩), (false, ⟨false, 57668487989852673⟩), (false, ⟨false, 56965213746073982⟩), (false, ⟨false, 56613576624184636⟩), (false, ⟨false, 56525667343712299⟩), (true, ⟨false, 98604025840847068⟩), (true, ⟨false, 97197477353289685⟩), (true, ⟨false, 96494203109510994⟩), (true, ⟨false, 96318384548566321⟩), (true, ⟨false, 96230475268093984⟩)], [], .fast⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p38_98 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_98 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_99 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20508180], [0, 0, 0, 19460889], [0, 0, 0, 18413598], [0, 0, 0, 17366306], [0, 0, 0, 16319015]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[4103331, 0, 0], [3892445, 0, 0], [3681559, 0, 0], [3470673, 0, 0], [3259787, 0, 0]⟩)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14847303], [0, 0, 0, 14091547], [0, 0, 0, 13335790], [0, 0, 0, 12580034], [0, 0, 0, 11824277]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14752455], [0, 0, 0, 13996699], [0, 0, 0, 13240943], [0, 0, 0, 12485186], [0, 0, 0, 11729430]⟩) (.active ⟨[11391710, 0, 0, 0], [10635954, 0, 0, 0], [9880197, 0, 0, 0], [9124441, 0, 0, 0], [8368684, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p38_99 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_99 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_100 : SlimCountTreeJ := .split 3 t_bn_p38_98 t_bn_p38_99

private theorem ok_bn_p38_100 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_100 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_98 ok_bn_p38_99

private def t_bn_p38_101 : SlimCountTreeJ := .split 2 t_bn_p38_97 t_bn_p38_100

private theorem ok_bn_p38_101 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_101 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_97 ok_bn_p38_100

private def t_bn_p38_102 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_102 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 32000000⟩, lamU := ⟨3311441, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_102 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_103 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p38_103 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3311441, 32000000⟩, lamU := ⟨3784504, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_103 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_104 : SlimCountTreeJ := .split 1 t_bn_p38_102 t_bn_p38_103

private theorem ok_bn_p38_104 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_104 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 32000000⟩, lamU := ⟨3311441, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3311441, 32000000⟩, lamU := ⟨3784504, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_102 ok_bn_p38_103

private def t_bn_p38_105 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_105 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_105 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_106 : SlimCountTreeJ := .split 3 t_bn_p38_104 t_bn_p38_105

private theorem ok_bn_p38_106 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_106 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_104 ok_bn_p38_105

private def t_bn_p38_107 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_bn_p38_107 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 32000000⟩, lamU := ⟨3311441, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_107 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_108 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_108 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_85 spec_bn_p38 5
      { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨3311441, 32000000⟩, lamU := ⟨3784504, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_108 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_109 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_109 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨3311441, 32000000⟩, lamU := ⟨3784504, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_109 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_110 : SlimCountTreeJ := .split 0 t_bn_p38_108 t_bn_p38_109

private theorem ok_bn_p38_110 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3311441, 32000000⟩, lamU := ⟨3784504, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_110 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨3311441, 32000000⟩, lamU := ⟨3784504, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨3311441, 32000000⟩, lamU := ⟨3784504, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_85_eq pc_bn_p38_86_eq ok_bn_p38_108 ok_bn_p38_109

private def t_bn_p38_111 : SlimCountTreeJ := .split 1 t_bn_p38_107 t_bn_p38_110

private theorem ok_bn_p38_111 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_111 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 32000000⟩, lamU := ⟨3311441, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3311441, 32000000⟩, lamU := ⟨3784504, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_107 ok_bn_p38_110

private def t_bn_p38_112 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18066708], [0, 0, 0, 17549655], [0, 0, 0, 17032603], [0, 0, 0, 16515551], [0, 0, 0, 15998498]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 3 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18003582], [0, 0, 0, 17490145], [0, 0, 0, 16976708], [0, 0, 0, 16463271], [0, 0, 0, 15949834]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p38_112 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 32000000⟩, lamU := ⟨3311441, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_112 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_113 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20424890], [0, 0, 0, 19907837], [0, 0, 0, 19390785], [0, 0, 0, 18873732], [0, 0, 0, 18356680]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18312575], [0, 0, 0, 17795523], [0, 0, 0, 17278470], [0, 0, 0, 16761418], [0, 0, 0, 16244366]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14701987], [0, 0, 0, 13951201], [0, 0, 0, 13200415], [0, 0, 0, 12449629], [0, 0, 0, 11698843]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20346341], [0, 0, 0, 19832904], [0, 0, 0, 19319467], [0, 0, 0, 18806030], [0, 0, 0, 18292593]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18248722], [0, 0, 0, 17735285], [0, 0, 0, 17221848], [0, 0, 0, 16708411], [0, 0, 0, 16194974]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14645035], [0, 0, 0, 13899499], [0, 0, 0, 13153963], [0, 0, 0, 12408427], [0, 0, 0, 11662891]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p38_113 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3311441, 32000000⟩, lamU := ⟨3784504, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_113 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_114 : SlimCountTreeJ := .split 1 t_bn_p38_112 t_bn_p38_113

private theorem ok_bn_p38_114 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_114 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 32000000⟩, lamU := ⟨3311441, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3311441, 32000000⟩, lamU := ⟨3784504, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_112 ok_bn_p38_113

private def t_bn_p38_115 : SlimCountTreeJ := .split 3 t_bn_p38_111 t_bn_p38_114

private theorem ok_bn_p38_115 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_115 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_111 ok_bn_p38_114

private def t_bn_p38_116 : SlimCountTreeJ := .split 2 t_bn_p38_106 t_bn_p38_115

private theorem ok_bn_p38_116 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_116 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_106 ok_bn_p38_115

private def t_bn_p38_117 : SlimCountTreeJ := .split 0 t_bn_p38_101 t_bn_p38_116

private theorem ok_bn_p38_117 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_117 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_101 ok_bn_p38_116

private def t_bn_p38_118 : SlimCountTreeJ := .split 1 t_bn_p38_92 t_bn_p38_117

private theorem ok_bn_p38_118 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_118 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_92 ok_bn_p38_117

private def t_bn_p38_119 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩))))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p38_119 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_119 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_120 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p38_120 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 32000000⟩, lamU := ⟨2365315, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_120 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_121 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p38_121 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 32000000⟩, lamU := ⟨2838378, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_121 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_122 : SlimCountTreeJ := .split 1 t_bn_p38_120 t_bn_p38_121

private theorem ok_bn_p38_122 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_122 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 32000000⟩, lamU := ⟨2365315, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 32000000⟩, lamU := ⟨2838378, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_120 ok_bn_p38_121

private def t_bn_p38_123 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p38_123 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_123 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_124 : SlimCountTreeJ := .split 3 t_bn_p38_122 t_bn_p38_123

private theorem ok_bn_p38_124 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_124 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_122 ok_bn_p38_123

private def t_bn_p38_125 : SlimCountTreeJ := .split 0 t_bn_p38_119 t_bn_p38_124

private theorem ok_bn_p38_125 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_125 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_119 ok_bn_p38_124

private def t_bn_p38_126 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_126 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_126 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_127 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_127 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_127 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_128 : SlimCountTreeJ := .split 2 t_bn_p38_126 t_bn_p38_127

private theorem ok_bn_p38_128 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_128 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_126 ok_bn_p38_127

private def t_bn_p38_129 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_129 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_129 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_130 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p38_130 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_130 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_131 : SlimCountTreeJ := .split 2 t_bn_p38_129 t_bn_p38_130

private theorem ok_bn_p38_131 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_131 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_129 ok_bn_p38_130

private def t_bn_p38_132 : SlimCountTreeJ := .split 0 t_bn_p38_128 t_bn_p38_131

private theorem ok_bn_p38_132 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_132 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_128 ok_bn_p38_131

private def t_bn_p38_133 : SlimCountTreeJ := .split 1 t_bn_p38_125 t_bn_p38_132

private theorem ok_bn_p38_133 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_133 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 16000000⟩, lamU := ⟨1419189, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 16000000⟩, lamU := ⟨1892252, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_125 ok_bn_p38_132

private def t_bn_p38_134 : SlimCountTreeJ := .split 3 t_bn_p38_118 t_bn_p38_133

private theorem ok_bn_p38_134 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_134 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_118 ok_bn_p38_133

private def t_bn_p38_135 : SlimCountTreeJ := .split 1 t_bn_p38_77 t_bn_p38_134

private theorem ok_bn_p38_135 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_135 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨473063, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_77 ok_bn_p38_134

private def t_bn_p38_136 : SlimCountTreeJ := .split 3 t_bn_p38_68 t_bn_p38_135

private theorem ok_bn_p38_136 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_136 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_68 ok_bn_p38_135

private def t_bn_p38_137 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_137 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_137 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_138 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward)))

private theorem ok_bn_p38_138 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 16⟩, uShiftU := ⟨1, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_138 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_139 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))

private theorem ok_bn_p38_139 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_139 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_140 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward))

private theorem ok_bn_p38_140 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_140 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_141 : SlimCountTreeJ := .split 1 t_bn_p38_139 t_bn_p38_140

private theorem ok_bn_p38_141 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_141 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_139 ok_bn_p38_140

private def t_bn_p38_142 : SlimCountTreeJ := .split 3 t_bn_p38_138 t_bn_p38_141

private theorem ok_bn_p38_142 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_142 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 16⟩, uShiftU := ⟨1, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_138 ok_bn_p38_141

private def t_bn_p38_143 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_143 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_143 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_144 : SlimCountTreeJ := .split 2 t_bn_p38_142 t_bn_p38_143

private theorem ok_bn_p38_144 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_144 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_142 ok_bn_p38_143

private def t_bn_p38_145 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward) (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_145 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 16⟩, uShiftU := ⟨1, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_145 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_146 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))

private theorem ok_bn_p38_146 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_146 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_147 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_147 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_147 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_148 : SlimCountTreeJ := .split 1 t_bn_p38_146 t_bn_p38_147

private theorem ok_bn_p38_148 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_148 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_146 ok_bn_p38_147

private def t_bn_p38_149 : SlimCountTreeJ := .split 3 t_bn_p38_145 t_bn_p38_148

private theorem ok_bn_p38_149 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_149 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 16⟩, uShiftU := ⟨1, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 16⟩, uShiftU := ⟨2, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_145 ok_bn_p38_148

private def t_bn_p38_150 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_150 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_150 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_151 : SlimCountTreeJ := .split 2 t_bn_p38_149 t_bn_p38_150

private theorem ok_bn_p38_151 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_151 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_149 ok_bn_p38_150

private def t_bn_p38_152 : SlimCountTreeJ := .split 0 t_bn_p38_144 t_bn_p38_151

private theorem ok_bn_p38_152 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_152 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_144 ok_bn_p38_151

private def t_bn_p38_153 : SlimCountTreeJ := .split 1 t_bn_p38_137 t_bn_p38_152

private theorem ok_bn_p38_153 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_153 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_137 ok_bn_p38_152

private def t_bn_p38_154 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))))))

private theorem ok_bn_p38_154 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_154 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_155 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_bn_p38_155 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_155 = true := by
  prawitz_kernel_rfl

private def pc_bn_p38_156 : ProbSlabCache :=
  { n := 13, pL := ⟨152, 400⟩, pU := ⟨153, 400⟩,
    massTbl := [(⟨false, 2188165895823940⟩, ⟨false, 2306172044579446⟩), (⟨false, 17620493792687513⟩, ⟨false, 18374983710036239⟩), (⟨false, 65488312962296094⟩, ⟨false, 67572520740133266⟩), (⟨false, 148740662234202896⟩, ⟨false, 151856525104170458⟩), (⟨false, 230337260342439250⟩, ⟨false, 232683385240261670⟩), (⟨false, 256702315329577260⟩, ⟨false, 256821382584243477⟩), (⟨false, 209778236183311224⟩, ⟨false, 212111587235569164⟩), (⟨false, 128573757660737532⟩, ⟨false, 131388958894908000⟩), (⟨false, 59102453118241962⟩, ⟨false, 61040012280124878⟩), (⟨false, 20124491205136175⟩, ⟨false, 21005672242148165⟩), (⟨false, 4933746230936666⟩, ⟨false, 5204644296435298⟩), (⟨false, 824702449159446⟩, ⟨false, 879253489902060⟩), (⟨false, 84243798570048⟩, ⟨false, 90773133572888⟩), (⟨false, 3971791992136⟩, ⟨false, 4325222496622⟩)],
    cumHiTbl := [⟨false, 2306172044579446⟩, ⟨false, 20681155754615685⟩, ⟨false, 88253676494748951⟩, ⟨false, 240110201598919409⟩, ⟨false, 472793586839181079⟩, ⟨false, 729495902168759626⟩, ⟨false, 939274138352072566⟩, ⟨false, 1067847896012813530⟩, ⟨false, 1126950349131056779⟩, ⟨false, 1147074840336193669⟩, ⟨false, 1152008586567130621⟩, ⟨false, 1152833289016290223⟩, ⟨false, 1152917532814860297⟩, ⟨false, 1152921504606852434⟩],
    cdfMidTbl := [⟨⟨false, 2246453818877357⟩, ⟨false, 2246453818877359⟩⟩, ⟨⟨false, 20240775822612148⟩, ⟨false, 20240775822612163⟩⟩, ⟨⟨false, 86765238987934648⟩, ⟨false, 86765238987934819⟩⟩, ⟨⟨false, 237061248361440930⟩, ⟨false, 237061248361441673⟩⟩, ⟨⟨false, 468577828456993825⟩, ⟨false, 468577828456995283⟩⟩, ⟨⟨false, 725350762744788607⟩, ⟨false, 725350762744791352⟩⟩, ⟨⟨false, 936302264314558711⟩, ⟨false, 936302264314563172⟩⟩, ⟨⟨false, 1066282482453507031⟩, ⟨false, 1066282482453513208⟩⟩, ⟨⟨false, 1126349098411657261⟩, ⟨false, 1126349098411664725⟩⟩, ⟨⟨false, 1146910622392841876⟩, ⟨false, 1146910622392850770⟩⟩, ⟨⟨false, 1151978311131638846⟩, ⟨false, 1151978311131648026⟩⟩, ⟨⟨false, 1152829906208957312⟩, ⟨false, 1152829906208966648⟩⟩, ⟨⟨false, 1152917359575483279⟩, ⟨false, 1152917359575492628⟩⟩, ⟨⟨false, 1152921504606841541⟩, ⟨false, 1152921504606850892⟩⟩] }

private theorem pc_bn_p38_156_eq :
    pc_bn_p38_156 = buildProbSlabCache spec_bn_p38.n ⟨152, 400⟩ ⟨153, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p38_157 : ProbSlabCache :=
  { n := 13, pL := ⟨153, 400⟩, pU := ⟨154, 400⟩,
    massTbl := [(⟨false, 2075755727506519⟩, ⟨false, 2188165895823942⟩), (⟨false, 16892938888081503⟩, ⟨false, 17620493792687526⟩), (⟨false, 63451526555232972⟩, ⟨false, 65488312962296172⟩), (⟨false, 145646186970954670⟩, ⟨false, 148740662234203182⟩), (⟨false, 227942203186250410⟩, ⟨false, 230337260342439965⟩), (⟨false, 256821382584242190⟩, ⟨false, 256852989232069230⟩), (⟨false, 212111587235567448⟩, ⟨false, 214391326225070280⟩), (⟨false, 131388958894906284⟩, ⟨false, 134212456254719700⟩), (⟨false, 61040012280123591⟩, ⟨false, 63014384948862204⟩), (⟨false, 21005672242147450⟩, ⟨false, 21915572001185720⟩), (⟨false, 5204644296434726⟩, ⟨false, 5487801769402524⟩), (⟨false, 879253489901904⟩, ⟨false, 936941765507748⟩), (⟨false, 90773133572875⟩, ⟨false, 97756796672223⟩), (⟨false, 4325222496620⟩, ⟨false, 4707488019864⟩)],
    cumHiTbl := [⟨false, 2188165895823942⟩, ⟨false, 19808659688511468⟩, ⟨false, 85296972650807640⟩, ⟨false, 234037634885010822⟩, ⟨false, 464374895227450787⟩, ⟨false, 721196277811694264⟩, ⟨false, 933307865047263428⟩, ⟨false, 1064696823942171428⟩, ⟨false, 1125736836222296306⟩, ⟨false, 1146742508464444471⟩, ⟨false, 1151947152760879769⟩, ⟨false, 1152826406250781829⟩, ⟨false, 1152917179384354717⟩, ⟨false, 1152921504606851339⟩],
    cdfMidTbl := [⟨⟨false, 2131276810245608⟩, ⟨false, 2131276810245609⟩⟩, ⟨⟨false, 19384675896838342⟩, ⟨false, 19384675896838369⟩⟩, ⟨⟨false, 83848694390760844⟩, ⟨false, 83848694390761027⟩⟩, ⟨⟨false, 231039357307580652⟩, ⟨false, 231039357307581121⟩⟩, ⟨⟨false, 460185064789647742⟩, ⟨false, 460185064789648926⟩⟩, ⟨⟨false, 717032768551494082⟩, ⟨false, 717032768551496553⟩⟩, ⟨⟨false, 930291037800680386⟩, ⟨false, 930291037800684573⟩⟩, ⟨⟨false, 1063090811957881966⟩, ⟨false, 1063090811957887869⟩⟩, ⟨⟨false, 1125113424533328346⟩, ⟨false, 1125113424533336823⟩⟩, ⟨⟨false, 1146570424827065211⟩, ⟨false, 1146570424827074403⟩⟩, ⟨⟨false, 1151915089403273883⟩, ⟨false, 1151915089403283361⟩⟩, ⟨⟨false, 1152822785526210993⟩, ⟨false, 1152822785526220549⟩⟩, ⟨⟨false, 1152916991986569913⟩, ⟨false, 1152916991986579495⟩⟩, ⟨⟨false, 1152921504606842996⟩, ⟨false, 1152921504606852579⟩⟩] }

private theorem pc_bn_p38_157_eq :
    pc_bn_p38_157 = buildProbSlabCache spec_bn_p38.n ⟨153, 400⟩ ⟨154, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p38_158 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)))))

private theorem ok_bn_p38_158 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_156 spec_bn_p38 5
      { pL := ⟨152, 400⟩, pU := ⟨153, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_158 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_159 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p38_159 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_157 spec_bn_p38 5
      { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_159 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_160 : SlimCountTreeJ :=
  (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))) (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward))))

private theorem ok_bn_p38_160 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_157 spec_bn_p38 5
      { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_160 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_161 : SlimCountTreeJ := .split 2 t_bn_p38_159 t_bn_p38_160

private theorem ok_bn_p38_161 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_157 spec_bn_p38 5
      { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_161 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_159 ok_bn_p38_160

private def t_bn_p38_162 : SlimCountTreeJ := .split 0 t_bn_p38_158 t_bn_p38_161

private theorem ok_bn_p38_162 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_162 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨152, 400⟩, pU := ⟨153, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_156_eq pc_bn_p38_157_eq ok_bn_p38_158 ok_bn_p38_161

private def t_bn_p38_163 : SlimCountTreeJ := .split 1 t_bn_p38_155 t_bn_p38_162

private theorem ok_bn_p38_163 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_163 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_155 ok_bn_p38_162

private def t_bn_p38_164 : SlimCountTreeJ := .split 3 t_bn_p38_154 t_bn_p38_163

private theorem ok_bn_p38_164 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_164 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_154 ok_bn_p38_163

private def t_bn_p38_165 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward))

private theorem ok_bn_p38_165 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_165 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_166 : SlimCountTreeJ := .split 2 t_bn_p38_164 t_bn_p38_165

private theorem ok_bn_p38_166 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_166 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_164 ok_bn_p38_165

private def t_bn_p38_167 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))))))

private theorem ok_bn_p38_167 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_167 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_168 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))))))))

private theorem ok_bn_p38_168 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_168 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_169 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p38_169 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_85 spec_bn_p38 5
      { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_169 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_170 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_bn_p38_170 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_85 spec_bn_p38 5
      { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_170 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_171 : SlimCountTreeJ := .split 2 t_bn_p38_169 t_bn_p38_170

private theorem ok_bn_p38_171 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_85 spec_bn_p38 5
      { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_171 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_169 ok_bn_p38_170

private def t_bn_p38_172 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p38_172 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_172 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_173 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))))

private theorem ok_bn_p38_173 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_173 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_174 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_174 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_174 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_175 : SlimCountTreeJ := .split 3 t_bn_p38_173 t_bn_p38_174

private theorem ok_bn_p38_175 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_175 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_173 ok_bn_p38_174

private def t_bn_p38_176 : SlimCountTreeJ := .split 2 t_bn_p38_172 t_bn_p38_175

private theorem ok_bn_p38_176 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_176 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_172 ok_bn_p38_175

private def t_bn_p38_177 : SlimCountTreeJ := .split 0 t_bn_p38_171 t_bn_p38_176

private theorem ok_bn_p38_177 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_177 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_85_eq pc_bn_p38_86_eq ok_bn_p38_171 ok_bn_p38_176

private def t_bn_p38_178 : SlimCountTreeJ := .split 1 t_bn_p38_168 t_bn_p38_177

private theorem ok_bn_p38_178 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_178 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_168 ok_bn_p38_177

private def t_bn_p38_179 : SlimCountTreeJ := .split 3 t_bn_p38_167 t_bn_p38_178

private theorem ok_bn_p38_179 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_179 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_167 ok_bn_p38_178

private def t_bn_p38_180 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p38_180 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_180 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_181 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_181 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_181 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_182 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(true, ⟨false, 58879547717230218⟩), (true, ⟨false, 54734158568421530⟩), (true, ⟨false, 52661463994017186⟩), (true, ⟨false, 52402377172216643⟩), (true, ⟨false, 52272833761316371⟩), (true, ⟨false, 52208062055866235⟩), (true, ⟨false, 52175676203141167⟩)], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward))) .leafJointInward) (.split 2 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_182 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_182 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_183 : SlimCountTreeJ := .split 1 t_bn_p38_181 t_bn_p38_182

private theorem ok_bn_p38_183 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_183 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_181 ok_bn_p38_182

private def t_bn_p38_184 : SlimCountTreeJ := .split 3 t_bn_p38_180 t_bn_p38_183

private theorem ok_bn_p38_184 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_184 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_180 ok_bn_p38_183

private def t_bn_p38_185 : SlimCountTreeJ := .split 2 t_bn_p38_179 t_bn_p38_184

private theorem ok_bn_p38_185 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_185 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_179 ok_bn_p38_184

private def t_bn_p38_186 : SlimCountTreeJ := .split 0 t_bn_p38_166 t_bn_p38_185

private theorem ok_bn_p38_186 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_186 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_166 ok_bn_p38_185

private def t_bn_p38_187 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_bn_p38_187 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_187 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_188 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward))

private theorem ok_bn_p38_188 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_188 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_189 : SlimCountTreeJ := .split 1 t_bn_p38_187 t_bn_p38_188

private theorem ok_bn_p38_189 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_189 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_187 ok_bn_p38_188

private def t_bn_p38_190 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 4 (.split 4 (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 67821039854062001⟩), (false, ⟨false, 62976679864486143⟩), (false, ⟨false, 62371134865789160⟩), (false, ⟨false, 62295441740952037⟩), (false, ⟨false, 62276518459742756⟩), (true, ⟨false, 31616725446494852⟩), (true, ⟨false, 23203372868136354⟩), (true, ⟨false, 21100034723546729⟩), (true, ⟨false, 20048365651251917⟩), (true, ⟨false, 19522531115104511⟩), (true, ⟨false, 19259613847030808⟩), (true, ⟨false, 19128155212993956⟩), (true, ⟨false, 19062425895975530⟩), (true, ⟨false, 19029561237466317⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p38_190 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_156 spec_bn_p38 5
      { pL := ⟨152, 400⟩, pU := ⟨153, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_190 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_191 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p38_191 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_157 spec_bn_p38 5
      { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_191 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_192 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[(false, ⟨false, 73314073117408803⟩), (false, ⟨false, 65557110443259763⟩), (false, ⟨false, 61678629106185243⟩), (false, ⟨false, 59739388437647983⟩), (false, ⟨false, 58769768103379353⟩), (false, ⟨false, 58648565561595774⟩), (false, ⟨false, 58633415243872826⟩), (true, ⟨false, 46353427515070901⟩), (true, ⟨false, 44414186846533641⟩), (true, ⟨false, 43444566512265011⟩), (true, ⟨false, 43383965241373221⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 15019267], [0, 0, 0, 14738328], [0, 0, 0, 14457388], [0, 0, 0, 14176448], [0, 0, 0, 13895508]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩))))

private theorem ok_bn_p38_192 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_157 spec_bn_p38 5
      { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_192 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_193 : SlimCountTreeJ := .split 2 t_bn_p38_191 t_bn_p38_192

private theorem ok_bn_p38_193 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_157 spec_bn_p38 5
      { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_193 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_191 ok_bn_p38_192

private def t_bn_p38_194 : SlimCountTreeJ := .split 0 t_bn_p38_190 t_bn_p38_193

private theorem ok_bn_p38_194 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_194 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨152, 400⟩, pU := ⟨153, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_156_eq pc_bn_p38_157_eq ok_bn_p38_190 ok_bn_p38_193

private def t_bn_p38_195 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 86689219739552668⟩), (false, ⟨false, 79168129564208444⟩), (false, ⟨false, 77287857020372388⟩), (false, ⟨false, 76347720748454360⟩), (false, ⟨false, 76288962231459483⟩), (false, ⟨false, 76274272602210763⟩), (true, ⟨false, 30084360701376894⟩), (true, ⟨false, 26323815613704782⟩), (true, ⟨false, 25853747477745768⟩), (true, ⟨false, 25618713409766261⟩), (true, ⟨false, 25559954892771384⟩), (true, ⟨false, 25545265263522664⟩)], [(false, ⟨false, 76265798091977676⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 86770462187138872⟩), (false, ⟨false, 79289993235587750⟩), (false, ⟨false, 77419875997699969⟩), (false, ⟨false, 76952346688228024⟩), (false, ⟨false, 76718582033492051⟩), (false, ⟨false, 76703971742571052⟩), (true, ⟨false, 29921875806204485⟩), (true, ⟨false, 26181641330428924⟩), (true, ⟨false, 25714112020956978⟩), (true, ⟨false, 25699501730035979⟩)], [(false, ⟨false, 76695471663648996⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward))

private theorem ok_bn_p38_195 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_195 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_196 : SlimCountTreeJ := .split 1 t_bn_p38_194 t_bn_p38_195

private theorem ok_bn_p38_196 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_196 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_194 ok_bn_p38_195

private def t_bn_p38_197 : SlimCountTreeJ := .split 3 t_bn_p38_189 t_bn_p38_196

private theorem ok_bn_p38_197 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_197 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_189 ok_bn_p38_196

private def t_bn_p38_198 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_198 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_198 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_199 : SlimCountTreeJ := .split 2 t_bn_p38_197 t_bn_p38_198

private theorem ok_bn_p38_199 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_199 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_197 ok_bn_p38_198

private def t_bn_p38_200 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) .leafJointInward)))))

private theorem ok_bn_p38_200 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_85 spec_bn_p38 5
      { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_200 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_201 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) .leafJointInward)))))

private theorem ok_bn_p38_201 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_201 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_202 : SlimCountTreeJ := .split 0 t_bn_p38_200 t_bn_p38_201

private theorem ok_bn_p38_202 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_202 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_85_eq pc_bn_p38_86_eq ok_bn_p38_200 ok_bn_p38_201

private def t_bn_p38_203 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.split 4 (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 48443599895758572⟩), (false, ⟨false, 43599239906182714⟩), (false, ⟨false, 42388149908788749⟩), (false, ⟨false, 41782604910091767⟩), (false, ⟨false, 41479832410743276⟩), (false, ⟨false, 41328446161069030⟩), (false, ⟨false, 41252753036231907⟩), (false, ⟨false, 41233829755022626⟩), (false, ⟨false, 41224368114417986⟩), (false, ⟨false, 41219637294115666⟩), (true, ⟨false, 39273875095147780⟩), (true, ⟨false, 27422552555904541⟩), (true, ⟨false, 21496891286282921⟩), (true, ⟨false, 18534060651472111⟩), (true, ⟨false, 17793352992769408⟩), (true, ⟨false, 17781779435602178⟩)], [(false, ⟨false, 41181125460092090⟩), (false, ⟨false, 41171497501586196⟩), (false, ⟨false, 41166683522333249⟩), (false, ⟨false, 41164276532706775⟩), (false, ⟨false, 41163073037893538⟩), (false, ⟨false, 41162471290486920⟩), (false, ⟨false, 41160120127035865⟩), (false, ⟨false, 41158944545310337⟩), (false, ⟨false, 41158356754447573⟩)], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p38_203 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_203 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_204 : SlimCountTreeJ := .split 1 t_bn_p38_202 t_bn_p38_203

private theorem ok_bn_p38_204 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_204 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_202 ok_bn_p38_203

private def t_bn_p38_205 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_205 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_85 spec_bn_p38 5
      { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_205 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_206 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.slim (.leaf ⟨⟨[(false, ⟨false, 73449522330556914⟩), (false, ⟨false, 65710204248339622⟩), (false, ⟨false, 61840545207230976⟩), (false, ⟨false, 59905715686676653⟩), (false, ⟨false, 58938300926399492⟩), (false, ⟨false, 58696447236330201⟩), (false, ⟨false, 58635983813812878⟩), (false, ⟨false, 58605752102554217⟩), (true, ⟨false, 46182689118059292⟩), (true, ⟨false, 44247859597504969⟩), (true, ⟨false, 43280444837227807⟩), (true, ⟨false, 43159517992193161⟩), (true, ⟨false, 43129286280934499⟩), (true, ⟨false, 43114170425305168⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 14966408], [0, 0, 0, 14686820], [0, 0, 0, 14407233], [0, 0, 0, 14127645], [0, 0, 0, 13848057]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward))))

private theorem ok_bn_p38_206 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_85 spec_bn_p38 5
      { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_206 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_207 : SlimCountTreeJ := .split 2 t_bn_p38_205 t_bn_p38_206

private theorem ok_bn_p38_207 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_85 spec_bn_p38 5
      { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_207 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_205 ok_bn_p38_206

private def t_bn_p38_208 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_208 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_208 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_209 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_209 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_209 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_210 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p38_210 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_210 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_211 : SlimCountTreeJ := .split 3 t_bn_p38_209 t_bn_p38_210

private theorem ok_bn_p38_211 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_211 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_209 ok_bn_p38_210

private def t_bn_p38_212 : SlimCountTreeJ := .split 2 t_bn_p38_208 t_bn_p38_211

private theorem ok_bn_p38_212 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_212 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_208 ok_bn_p38_211

private def t_bn_p38_213 : SlimCountTreeJ := .split 0 t_bn_p38_207 t_bn_p38_212

private theorem ok_bn_p38_213 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_213 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_85_eq pc_bn_p38_86_eq ok_bn_p38_207 ok_bn_p38_212

private def t_bn_p38_214 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 86853194671064249⟩), (false, ⟨false, 79414091961475816⟩), (false, ⟨false, 77554316284078707⟩), (false, ⟨false, 77089372364729430⟩), (false, ⟨false, 77074842867249765⟩), (true, ⟨false, 29756410838353731⟩), (true, ⟨false, 26036859483559514⟩), (true, ⟨false, 25804387523884875⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 86937449319932646⟩), (false, ⟨false, 79540473934778412⟩), (false, ⟨false, 77691230088489853⟩), (false, ⟨false, 77460074607703783⟩), (false, ⟨false, 77402285737507265⟩), (true, ⟨false, 29587901540616937⟩), (true, ⟨false, 25889413848039819⟩), (true, ⟨false, 25860519412941560⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 4 (.split 4 (.split 4 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 21341197], [0, 0, 0, 20595661], [0, 0, 0, 19850125], [0, 0, 0, 19104589], [0, 0, 0, 18359053]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p38_214 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_214 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_215 : SlimCountTreeJ := .split 1 t_bn_p38_213 t_bn_p38_214

private theorem ok_bn_p38_215 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_215 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_213 ok_bn_p38_214

private def t_bn_p38_216 : SlimCountTreeJ := .split 3 t_bn_p38_204 t_bn_p38_215

private theorem ok_bn_p38_216 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_216 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_204 ok_bn_p38_215

private def t_bn_p38_217 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_217 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_217 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_218 : SlimCountTreeJ := .split 2 t_bn_p38_216 t_bn_p38_217

private theorem ok_bn_p38_218 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_218 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_216 ok_bn_p38_217

private def t_bn_p38_219 : SlimCountTreeJ := .split 0 t_bn_p38_199 t_bn_p38_218

private theorem ok_bn_p38_219 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_219 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_199 ok_bn_p38_218

private def t_bn_p38_220 : SlimCountTreeJ := .split 1 t_bn_p38_186 t_bn_p38_219

private theorem ok_bn_p38_220 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_220 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_186 ok_bn_p38_219

private def t_bn_p38_221 : SlimCountTreeJ := .split 3 t_bn_p38_153 t_bn_p38_220

private theorem ok_bn_p38_221 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_221 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_153 ok_bn_p38_220

private def t_bn_p38_222 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward))

private theorem ok_bn_p38_222 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_222 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_223 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward))

private theorem ok_bn_p38_223 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_223 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_224 : SlimCountTreeJ := .split 0 t_bn_p38_222 t_bn_p38_223

private theorem ok_bn_p38_224 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_224 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_222 ok_bn_p38_223

private def t_bn_p38_225 : SlimCountTreeJ :=
  (.split 0 .leafJointInward .leafJointInward)

private theorem ok_bn_p38_225 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨3311441, 16000000⟩, lamU := ⟨3784504, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_225 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_226 : SlimCountTreeJ := .split 1 t_bn_p38_224 t_bn_p38_225

private theorem ok_bn_p38_226 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_226 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨3311441, 16000000⟩, lamU := ⟨3784504, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_224 ok_bn_p38_225

private def t_bn_p38_227 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83878810880405134⟩), (false, ⟨false, 77374691469427652⟩), (false, ⟨false, 74122631763938911⟩), (false, ⟨false, 72496601911194541⟩), (false, ⟨false, 72090094448008448⟩), (false, ⟨false, 72039281015110186⟩), (false, ⟨false, 72013874298661055⟩), (true, ⟨false, 26016477643909927⟩), (true, ⟨false, 22764417938421186⟩), (true, ⟨false, 21138388085676815⟩), (true, ⟨false, 20325373159304630⟩), (true, ⟨false, 19918865696118537⟩), (true, ⟨false, 19893458979669406⟩)], [], .fast⟩, [], [4, 6], 5, true⟩))) (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70317317465115506⟩), (false, ⟨false, 64885972002774612⟩), (false, ⟨false, 63528135637189388⟩), (false, ⟨false, 63443270864340311⟩), (true, ⟨false, 21725381849363575⟩), (true, ⟨false, 10862690924681787⟩), (true, ⟨false, 10523231833285481⟩), (true, ⟨false, 10353502287587328⟩), (true, ⟨false, 10268637514738251⟩), (true, ⟨false, 10226205128313713⟩), (true, ⟨false, 10215597031707578⟩)], [(false, ⟨false, 62979166637821924⟩), (false, ⟨false, 62747114524562730⟩), (false, ⟨false, 62631088467933133⟩), (false, ⟨false, 62602081953775734⟩), (false, ⟨false, 62587578696697034⟩), (false, ⟨false, 62580327068157684⟩), (false, ⟨false, 62576701253888009⟩), (false, ⟨false, 62563044256194516⟩), (false, ⟨false, 62556215757347770⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70317317465115506⟩), (false, ⟨false, 64885972002774612⟩), (false, ⟨false, 63528135637189388⟩), (false, ⟨false, 63443270864340311⟩), (true, ⟨false, 21725381849363575⟩), (true, ⟨false, 10862690924681787⟩), (true, ⟨false, 10523231833285481⟩), (true, ⟨false, 10353502287587328⟩), (true, ⟨false, 10268637514738251⟩), (true, ⟨false, 10226205128313713⟩), (true, ⟨false, 10215597031707578⟩)], [(false, ⟨false, 62979166637821924⟩), (false, ⟨false, 62747114524562730⟩), (false, ⟨false, 62631088467933133⟩), (false, ⟨false, 62602081953775734⟩), (false, ⟨false, 62587578696697034⟩), (false, ⟨false, 62580327068157684⟩), (false, ⟨false, 62576701253888009⟩), (false, ⟨false, 62563044256194516⟩), (false, ⟨false, 62556215757347770⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70317317465115506⟩), (false, ⟨false, 64885972002774612⟩), (false, ⟨false, 63528135637189388⟩), (false, ⟨false, 63443270864340311⟩), (true, ⟨false, 21725381849363575⟩), (true, ⟨false, 10862690924681787⟩), (true, ⟨false, 10523231833285481⟩), (true, ⟨false, 10353502287587328⟩), (true, ⟨false, 10268637514738251⟩), (true, ⟨false, 10226205128313713⟩), (true, ⟨false, 10215597031707578⟩)], [(false, ⟨false, 62979166637821924⟩), (false, ⟨false, 62747114524562730⟩), (false, ⟨false, 62631088467933133⟩), (false, ⟨false, 62602081953775734⟩), (false, ⟨false, 62587578696697034⟩), (false, ⟨false, 62580327068157684⟩), (false, ⟨false, 62576701253888009⟩), (false, ⟨false, 62563044256194516⟩), (false, ⟨false, 62556215757347770⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70317317465115506⟩), (false, ⟨false, 64885972002774612⟩), (false, ⟨false, 63528135637189388⟩), (false, ⟨false, 63443270864340311⟩), (true, ⟨false, 21725381849363575⟩), (true, ⟨false, 10862690924681787⟩), (true, ⟨false, 10523231833285481⟩), (true, ⟨false, 10353502287587328⟩), (true, ⟨false, 10268637514738251⟩), (true, ⟨false, 10226205128313713⟩), (true, ⟨false, 10215597031707578⟩)], [(false, ⟨false, 62979166637821924⟩), (false, ⟨false, 62747114524562730⟩), (false, ⟨false, 62631088467933133⟩), (false, ⟨false, 62602081953775734⟩), (false, ⟨false, 62587578696697034⟩), (false, ⟨false, 62580327068157684⟩), (false, ⟨false, 62576701253888009⟩), (false, ⟨false, 62563044256194516⟩), (false, ⟨false, 62556215757347770⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))) .leafJointInward)

private theorem ok_bn_p38_227 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_227 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_228 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70317317465115506⟩), (false, ⟨false, 64885972002774612⟩), (false, ⟨false, 63528135637189388⟩), (false, ⟨false, 63443270864340311⟩), (true, ⟨false, 21725381849363575⟩), (true, ⟨false, 10862690924681787⟩), (true, ⟨false, 10523231833285481⟩), (true, ⟨false, 10353502287587328⟩), (true, ⟨false, 10268637514738251⟩), (true, ⟨false, 10226205128313713⟩), (true, ⟨false, 10215597031707578⟩)], [(false, ⟨false, 62979166637821924⟩), (false, ⟨false, 62747114524562730⟩), (false, ⟨false, 62631088467933133⟩), (false, ⟨false, 62602081953775734⟩), (false, ⟨false, 62587578696697034⟩), (false, ⟨false, 62580327068157684⟩), (false, ⟨false, 62576701253888009⟩), (false, ⟨false, 62563044256194516⟩), (false, ⟨false, 62556215757347770⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 70966747194839703⟩), (false, ⟨false, 70764244831499699⟩), (false, ⟨false, 70713619240664698⟩), (false, ⟨false, 70688306445247197⟩), (true, ⟨false, 25920302507520394⟩), (true, ⟨false, 19440226880640295⟩), (true, ⟨false, 18630217427280282⟩), (true, ⟨false, 18528966245610280⟩), (true, ⟨false, 18478340654775279⟩), (true, ⟨false, 18453027859357779⟩), (true, ⟨false, 18440371461649029⟩)], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70317317465115506⟩), (false, ⟨false, 64885972002774612⟩), (false, ⟨false, 63528135637189388⟩), (false, ⟨false, 63443270864340311⟩), (true, ⟨false, 21725381849363575⟩), (true, ⟨false, 10862690924681787⟩), (true, ⟨false, 10523231833285481⟩), (true, ⟨false, 10353502287587328⟩), (true, ⟨false, 10268637514738251⟩), (true, ⟨false, 10226205128313713⟩), (true, ⟨false, 10215597031707578⟩)], [(false, ⟨false, 62979166637821924⟩), (false, ⟨false, 62747114524562730⟩), (false, ⟨false, 62631088467933133⟩), (false, ⟨false, 62602081953775734⟩), (false, ⟨false, 62587578696697034⟩), (false, ⟨false, 62580327068157684⟩), (false, ⟨false, 62576701253888009⟩), (false, ⟨false, 62563044256194516⟩), (false, ⟨false, 62556215757347770⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 70966747194839703⟩), (false, ⟨false, 70764244831499699⟩), (false, ⟨false, 70713619240664698⟩), (false, ⟨false, 70688306445247197⟩), (true, ⟨false, 25920302507520394⟩), (true, ⟨false, 19440226880640295⟩), (true, ⟨false, 18630217427280282⟩), (true, ⟨false, 18528966245610280⟩), (true, ⟨false, 18478340654775279⟩), (true, ⟨false, 18453027859357779⟩), (true, ⟨false, 18440371461649029⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70317317465115506⟩), (false, ⟨false, 64885972002774612⟩), (false, ⟨false, 63528135637189388⟩), (false, ⟨false, 63443270864340311⟩), (true, ⟨false, 21725381849363575⟩), (true, ⟨false, 10862690924681787⟩), (true, ⟨false, 10523231833285481⟩), (true, ⟨false, 10353502287587328⟩), (true, ⟨false, 10268637514738251⟩), (true, ⟨false, 10226205128313713⟩), (true, ⟨false, 10215597031707578⟩)], [(false, ⟨false, 62979166637821924⟩), (false, ⟨false, 62747114524562730⟩), (false, ⟨false, 62631088467933133⟩), (false, ⟨false, 62602081953775734⟩), (false, ⟨false, 62587578696697034⟩), (false, ⟨false, 62580327068157684⟩), (false, ⟨false, 62576701253888009⟩), (false, ⟨false, 62563044256194516⟩), (false, ⟨false, 62556215757347770⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 70966747194839703⟩), (false, ⟨false, 70764244831499699⟩), (false, ⟨false, 70713619240664698⟩), (false, ⟨false, 70688306445247197⟩), (true, ⟨false, 25920302507520394⟩), (true, ⟨false, 19440226880640295⟩), (true, ⟨false, 18630217427280282⟩), (true, ⟨false, 18528966245610280⟩), (true, ⟨false, 18478340654775279⟩), (true, ⟨false, 18453027859357779⟩), (true, ⟨false, 18440371461649029⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70317317465115506⟩), (false, ⟨false, 64885972002774612⟩), (false, ⟨false, 63528135637189388⟩), (false, ⟨false, 63443270864340311⟩), (true, ⟨false, 21725381849363575⟩), (true, ⟨false, 10862690924681787⟩), (true, ⟨false, 10523231833285481⟩), (true, ⟨false, 10353502287587328⟩), (true, ⟨false, 10268637514738251⟩), (true, ⟨false, 10226205128313713⟩), (true, ⟨false, 10215597031707578⟩)], [(false, ⟨false, 62979166637821924⟩), (false, ⟨false, 62747114524562730⟩), (false, ⟨false, 62631088467933133⟩), (false, ⟨false, 62602081953775734⟩), (false, ⟨false, 62587578696697034⟩), (false, ⟨false, 62580327068157684⟩), (false, ⟨false, 62576701253888009⟩), (false, ⟨false, 62563044256194516⟩), (false, ⟨false, 62556215757347770⟩)], (.ownSingle 11)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_228 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_228 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_229 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 70966747194839703⟩), (false, ⟨false, 70764244831499699⟩), (false, ⟨false, 70713619240664698⟩), (false, ⟨false, 70688306445247197⟩), (true, ⟨false, 25920302507520394⟩), (true, ⟨false, 19440226880640295⟩), (true, ⟨false, 18630217427280282⟩), (true, ⟨false, 18528966245610280⟩), (true, ⟨false, 18478340654775279⟩), (true, ⟨false, 18453027859357779⟩), (true, ⟨false, 18440371461649029⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70317317465115506⟩), (false, ⟨false, 64885972002774612⟩), (false, ⟨false, 63528135637189388⟩), (false, ⟨false, 63443270864340311⟩), (true, ⟨false, 21725381849363575⟩), (true, ⟨false, 10862690924681787⟩), (true, ⟨false, 10523231833285481⟩), (true, ⟨false, 10353502287587328⟩), (true, ⟨false, 10268637514738251⟩), (true, ⟨false, 10226205128313713⟩), (true, ⟨false, 10215597031707578⟩)], [(false, ⟨false, 62979166637821924⟩), (false, ⟨false, 62747114524562730⟩), (false, ⟨false, 62631088467933133⟩), (false, ⟨false, 62602081953775734⟩), (false, ⟨false, 62587578696697034⟩), (false, ⟨false, 62580327068157684⟩), (false, ⟨false, 62576701253888009⟩), (false, ⟨false, 62563044256194516⟩), (false, ⟨false, 62556215757347770⟩)], (.ownSingle 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 70966747194839703⟩), (false, ⟨false, 70764244831499699⟩), (false, ⟨false, 70713619240664698⟩), (false, ⟨false, 70688306445247197⟩), (true, ⟨false, 25920302507520394⟩), (true, ⟨false, 19440226880640295⟩), (true, ⟨false, 18630217427280282⟩), (true, ⟨false, 18528966245610280⟩), (true, ⟨false, 18478340654775279⟩), (true, ⟨false, 18453027859357779⟩), (true, ⟨false, 18440371461649029⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70317317465115506⟩), (false, ⟨false, 64885972002774612⟩), (false, ⟨false, 63528135637189388⟩), (false, ⟨false, 63443270864340311⟩), (true, ⟨false, 21725381849363575⟩), (true, ⟨false, 10862690924681787⟩), (true, ⟨false, 10523231833285481⟩), (true, ⟨false, 10353502287587328⟩), (true, ⟨false, 10268637514738251⟩), (true, ⟨false, 10226205128313713⟩), (true, ⟨false, 10215597031707578⟩)], [(false, ⟨false, 62979166637821924⟩), (false, ⟨false, 62747114524562730⟩), (false, ⟨false, 62631088467933133⟩), (false, ⟨false, 62602081953775734⟩), (false, ⟨false, 62587578696697034⟩), (false, ⟨false, 62580327068157684⟩), (false, ⟨false, 62576701253888009⟩), (false, ⟨false, 62563044256194516⟩), (false, ⟨false, 62556215757347770⟩)], (.ownSingle 11)⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 70966747194839703⟩), (false, ⟨false, 70764244831499699⟩), (false, ⟨false, 70713619240664698⟩), (false, ⟨false, 70688306445247197⟩), (true, ⟨false, 25920302507520394⟩), (true, ⟨false, 19440226880640295⟩), (true, ⟨false, 18630217427280282⟩), (true, ⟨false, 18528966245610280⟩), (true, ⟨false, 18478340654775279⟩), (true, ⟨false, 18453027859357779⟩), (true, ⟨false, 18440371461649029⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70317317465115506⟩), (false, ⟨false, 64885972002774612⟩), (false, ⟨false, 63528135637189388⟩), (false, ⟨false, 63443270864340311⟩), (true, ⟨false, 21725381849363575⟩), (true, ⟨false, 10862690924681787⟩), (true, ⟨false, 10523231833285481⟩), (true, ⟨false, 10353502287587328⟩), (true, ⟨false, 10268637514738251⟩), (true, ⟨false, 10226205128313713⟩), (true, ⟨false, 10215597031707578⟩)], [(false, ⟨false, 62979166637821924⟩), (false, ⟨false, 62747114524562730⟩), (false, ⟨false, 62631088467933133⟩), (false, ⟨false, 62602081953775734⟩), (false, ⟨false, 62587578696697034⟩), (false, ⟨false, 62580327068157684⟩), (false, ⟨false, 62576701253888009⟩), (false, ⟨false, 62563044256194516⟩), (false, ⟨false, 62556215757347770⟩)], (.ownSingle 11)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 14199223], [0, 0, 0, 14128791], [0, 0, 0, 14058359], [0, 0, 0, 13987928], [0, 0, 0, 13917496]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70317317465115506⟩), (false, ⟨false, 64885972002774612⟩), (false, ⟨false, 63528135637189388⟩), (false, ⟨false, 63443270864340311⟩), (true, ⟨false, 21725381849363575⟩), (true, ⟨false, 10862690924681787⟩), (true, ⟨false, 10523231833285481⟩), (true, ⟨false, 10353502287587328⟩), (true, ⟨false, 10268637514738251⟩), (true, ⟨false, 10226205128313713⟩), (true, ⟨false, 10215597031707578⟩)], [(false, ⟨false, 62979166637821924⟩), (false, ⟨false, 62747114524562730⟩), (false, ⟨false, 62631088467933133⟩), (false, ⟨false, 62602081953775734⟩), (false, ⟨false, 62587578696697034⟩), (false, ⟨false, 62580327068157684⟩), (false, ⟨false, 62576701253888009⟩), (false, ⟨false, 62563044256194516⟩), (false, ⟨false, 62556215757347770⟩)], (.ownSingle 11)⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_229 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_229 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_230 : SlimCountTreeJ := .split 3 t_bn_p38_228 t_bn_p38_229

private theorem ok_bn_p38_230 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_230 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_228 ok_bn_p38_229

private def t_bn_p38_231 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_231 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_231 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_232 : SlimCountTreeJ := .split 2 t_bn_p38_230 t_bn_p38_231

private theorem ok_bn_p38_232 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_232 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_230 ok_bn_p38_231

private def t_bn_p38_233 : SlimCountTreeJ := .split 3 t_bn_p38_227 t_bn_p38_232

private theorem ok_bn_p38_233 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_233 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_227 ok_bn_p38_232

private def t_bn_p38_234 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)))) (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p38_234 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_234 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_235 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_235 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_235 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_236 : SlimCountTreeJ := .split 2 t_bn_p38_234 t_bn_p38_235

private theorem ok_bn_p38_236 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_236 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_234 ok_bn_p38_235

private def t_bn_p38_237 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84105310180011494⟩), (false, ⟨false, 77714440418837192⟩), (false, ⟨false, 74519005538250041⟩), (false, ⟨false, 72921288097956465⟩), (false, ⟨false, 72122429377809677⟩), (false, ⟨false, 71723000017736283⟩), (false, ⟨false, 71523285337699586⟩), (false, ⟨false, 71423427997681238⟩), (false, ⟨false, 71373499327672064⟩), (false, ⟨false, 71361017160169770⟩), (true, ⟨false, 25563479044697208⟩), (true, ⟨false, 19172609283522906⟩), (true, ⟨false, 18773179923449512⟩), (true, ⟨false, 18573465243412815⟩), (true, ⟨false, 18548500908408227⟩), (true, ⟨false, 18536018740905933⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 21903845], [0, 0, 0, 21810352], [0, 0, 0, 21716859], [0, 0, 0, 21623367], [0, 0, 0, 21529874]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84105310180011494⟩), (false, ⟨false, 77714440418837192⟩), (false, ⟨false, 74519005538250041⟩), (false, ⟨false, 72921288097956465⟩), (false, ⟨false, 72122429377809677⟩), (false, ⟨false, 71723000017736283⟩), (false, ⟨false, 71523285337699586⟩), (false, ⟨false, 71423427997681238⟩), (false, ⟨false, 71373499327672064⟩), (false, ⟨false, 71361017160169770⟩), (true, ⟨false, 25563479044697208⟩), (true, ⟨false, 19172609283522906⟩), (true, ⟨false, 18773179923449512⟩), (true, ⟨false, 18573465243412815⟩), (true, ⟨false, 18548500908408227⟩), (true, ⟨false, 18536018740905933⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 21529874], [0, 0, 0, 21436382], [0, 0, 0, 21342889], [0, 0, 0, 21249396], [0, 0, 0, 21155904]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84105310180011494⟩), (false, ⟨false, 77714440418837192⟩), (false, ⟨false, 74519005538250041⟩), (false, ⟨false, 72921288097956465⟩), (false, ⟨false, 72122429377809677⟩), (false, ⟨false, 71723000017736283⟩), (false, ⟨false, 71523285337699586⟩), (false, ⟨false, 71423427997681238⟩), (false, ⟨false, 71373499327672064⟩), (false, ⟨false, 71361017160169770⟩), (true, ⟨false, 25563479044697208⟩), (true, ⟨false, 19172609283522906⟩), (true, ⟨false, 18773179923449512⟩), (true, ⟨false, 18573465243412815⟩), (true, ⟨false, 18548500908408227⟩), (true, ⟨false, 18536018740905933⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84105310180011494⟩), (false, ⟨false, 77714440418837192⟩), (false, ⟨false, 74519005538250041⟩), (false, ⟨false, 72921288097956465⟩), (false, ⟨false, 72122429377809677⟩), (false, ⟨false, 71723000017736283⟩), (false, ⟨false, 71523285337699586⟩), (false, ⟨false, 71423427997681238⟩), (false, ⟨false, 71373499327672064⟩), (false, ⟨false, 71361017160169770⟩), (true, ⟨false, 25563479044697208⟩), (true, ⟨false, 19172609283522906⟩), (true, ⟨false, 18773179923449512⟩), (true, ⟨false, 18573465243412815⟩), (true, ⟨false, 18548500908408227⟩), (true, ⟨false, 18536018740905933⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.ownSingle 11)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_237 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_237 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_238 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84105310180011494⟩), (false, ⟨false, 77714440418837192⟩), (false, ⟨false, 74519005538250041⟩), (false, ⟨false, 72921288097956465⟩), (false, ⟨false, 72122429377809677⟩), (false, ⟨false, 71723000017736283⟩), (false, ⟨false, 71523285337699586⟩), (false, ⟨false, 71423427997681238⟩), (false, ⟨false, 71373499327672064⟩), (false, ⟨false, 71361017160169770⟩), (true, ⟨false, 25563479044697208⟩), (true, ⟨false, 19172609283522906⟩), (true, ⟨false, 18773179923449512⟩), (true, ⟨false, 18573465243412815⟩), (true, ⟨false, 18548500908408227⟩), (true, ⟨false, 18536018740905933⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.ownSingle 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84105310180011494⟩), (false, ⟨false, 77714440418837192⟩), (false, ⟨false, 74519005538250041⟩), (false, ⟨false, 72921288097956465⟩), (false, ⟨false, 72122429377809677⟩), (false, ⟨false, 71723000017736283⟩), (false, ⟨false, 71523285337699586⟩), (false, ⟨false, 71423427997681238⟩), (false, ⟨false, 71373499327672064⟩), (false, ⟨false, 71361017160169770⟩), (true, ⟨false, 25563479044697208⟩), (true, ⟨false, 19172609283522906⟩), (true, ⟨false, 18773179923449512⟩), (true, ⟨false, 18573465243412815⟩), (true, ⟨false, 18548500908408227⟩), (true, ⟨false, 18536018740905933⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.ownSingle 11)⟩, [], [4], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84105310180011494⟩), (false, ⟨false, 77714440418837192⟩), (false, ⟨false, 74519005538250041⟩), (false, ⟨false, 72921288097956465⟩), (false, ⟨false, 72122429377809677⟩), (false, ⟨false, 71723000017736283⟩), (false, ⟨false, 71523285337699586⟩), (false, ⟨false, 71423427997681238⟩), (false, ⟨false, 71373499327672064⟩), (false, ⟨false, 71361017160169770⟩), (true, ⟨false, 25563479044697208⟩), (true, ⟨false, 19172609283522906⟩), (true, ⟨false, 18773179923449512⟩), (true, ⟨false, 18573465243412815⟩), (true, ⟨false, 18548500908408227⟩), (true, ⟨false, 18536018740905933⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.ownSingle 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84105310180011494⟩), (false, ⟨false, 77714440418837192⟩), (false, ⟨false, 74519005538250041⟩), (false, ⟨false, 72921288097956465⟩), (false, ⟨false, 72122429377809677⟩), (false, ⟨false, 71723000017736283⟩), (false, ⟨false, 71523285337699586⟩), (false, ⟨false, 71423427997681238⟩), (false, ⟨false, 71373499327672064⟩), (false, ⟨false, 71361017160169770⟩), (true, ⟨false, 25563479044697208⟩), (true, ⟨false, 19172609283522906⟩), (true, ⟨false, 18773179923449512⟩), (true, ⟨false, 18573465243412815⟩), (true, ⟨false, 18548500908408227⟩), (true, ⟨false, 18536018740905933⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.ownSingle 11)⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_238 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_238 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_239 : SlimCountTreeJ := .split 3 t_bn_p38_237 t_bn_p38_238

private theorem ok_bn_p38_239 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_239 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_237 ok_bn_p38_238

private def t_bn_p38_240 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_240 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_240 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_241 : SlimCountTreeJ := .split 2 t_bn_p38_239 t_bn_p38_240

private theorem ok_bn_p38_241 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_241 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_239 ok_bn_p38_240

private def t_bn_p38_242 : SlimCountTreeJ := .split 3 t_bn_p38_236 t_bn_p38_241

private theorem ok_bn_p38_242 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_242 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_236 ok_bn_p38_241

private def t_bn_p38_243 : SlimCountTreeJ := .split 0 t_bn_p38_233 t_bn_p38_242

private theorem ok_bn_p38_243 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_243 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_233 ok_bn_p38_242

private def t_bn_p38_244 : SlimCountTreeJ :=
  (.split 0 .leafJointInward .leafJointInward)

private theorem ok_bn_p38_244 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨3311441, 16000000⟩, lamU := ⟨3784504, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_244 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_245 : SlimCountTreeJ := .split 1 t_bn_p38_243 t_bn_p38_244

private theorem ok_bn_p38_245 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_245 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨3311441, 16000000⟩, lamU := ⟨3784504, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_243 ok_bn_p38_244

private def t_bn_p38_246 : SlimCountTreeJ := .split 3 t_bn_p38_226 t_bn_p38_245

private theorem ok_bn_p38_246 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_246 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_226 ok_bn_p38_245

private def t_bn_p38_247 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_247 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_247 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_248 : SlimCountTreeJ := .split 2 t_bn_p38_246 t_bn_p38_247

private theorem ok_bn_p38_248 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_248 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_246 ok_bn_p38_247

private def t_bn_p38_249 : SlimCountTreeJ := .split 1 t_bn_p38_221 t_bn_p38_248

private theorem ok_bn_p38_249 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_249 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_221 ok_bn_p38_248

private def t_bn_p38_250 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p38_250 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_250 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_251 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18292020], [0, 0, 0, 17911216], [0, 0, 0, 17530412], [0, 0, 0, 17149608], [0, 0, 0, 16768804]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18261993], [0, 0, 0, 17882331], [0, 0, 0, 17502669], [0, 0, 0, 17123007], [0, 0, 0, 16743345]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16764897], [0, 0, 0, 16384717], [0, 0, 0, 16004538], [0, 0, 0, 15624358], [0, 0, 0, 15244178]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_251 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_156 spec_bn_p38 5
      { pL := ⟨152, 400⟩, pU := ⟨153, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_251 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_252 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 3 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.split 0 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18230515], [0, 0, 0, 17852020], [0, 0, 0, 17473525], [0, 0, 0, 17095031], [0, 0, 0, 16716536]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 22943686], [0, 0, 0, 22423210], [0, 0, 0, 21902735], [0, 0, 0, 21382259], [0, 0, 0, 20861784]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16712562], [0, 0, 0, 16334684], [0, 0, 0, 15956806], [0, 0, 0, 15578927], [0, 0, 0, 15201049]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_252 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_157 spec_bn_p38 5
      { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_252 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_253 : SlimCountTreeJ := .split 0 t_bn_p38_251 t_bn_p38_252

private theorem ok_bn_p38_253 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_253 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨152, 400⟩, pU := ⟨153, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_156_eq pc_bn_p38_157_eq ok_bn_p38_251 ok_bn_p38_252

private def t_bn_p38_254 : SlimCountTreeJ := .split 1 t_bn_p38_250 t_bn_p38_253

private theorem ok_bn_p38_254 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_254 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_250 ok_bn_p38_253

private def t_bn_p38_255 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20943097], [0, 0, 0, 19895806], [0, 0, 0, 18848515], [0, 0, 0, 17801224], [0, 0, 0, 16753932]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p38_255 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_255 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_256 : SlimCountTreeJ := .split 3 t_bn_p38_254 t_bn_p38_255

private theorem ok_bn_p38_256 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_256 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_254 ok_bn_p38_255

private def t_bn_p38_257 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.split 4 (.slim (.leaf ⟨⟨[(true, ⟨false, 85514095481266567⟩), (true, ⟨false, 80378771617671176⟩), (true, ⟨false, 77811109685873481⟩), (true, ⟨false, 76527278719974633⟩), (true, ⟨false, 76206320978499921⟩), (true, ⟨false, 76126081543131243⟩), (true, ⟨false, 76106021684289073⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13638565], [0, 0, 0, 13073264], [0, 0, 0, 12507962], [0, 0, 0, 11942660], [0, 0, 0, 11377358]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6, 8], 6, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[5027048, 0, 0], [4816162, 0, 0], [4605276, 0, 0], [4394391, 0, 0], [4183505, 0, 0]⟩)⟩, [], [6], 3, true⟩)) .leafJointInward)) .leafJointInward) (.split 2 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18329754], [0, 0, 0, 17569395], [0, 0, 0, 16809035], [0, 0, 0, 16048676], [0, 0, 0, 15288316]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 67821039854062001⟩), (false, ⟨false, 62976679864486143⟩), (false, ⟨false, 61765589867092178⟩), (false, ⟨false, 61160044868395196⟩), (false, ⟨false, 60857272369046705⟩), (true, ⟨false, 41011170248547882⟩), (true, ⟨false, 32450689683334883⟩), (true, ⟨false, 28170449400728383⟩), (true, ⟨false, 27100389330076758⟩), (true, ⟨false, 27066949952868894⟩), (true, ⟨false, 27050230264264962⟩), (true, ⟨false, 27041870419962996⟩)], [(true, ⟨false, 26844891588597926⟩), (true, ⟨false, 26746402172915391⟩), (true, ⟨false, 26697157465074124⟩), (true, ⟨false, 26672535111153490⟩), (true, ⟨false, 26660223934193173⟩), (true, ⟨false, 26654068345713015⟩), (true, ⟨false, 26650990551472936⟩), (true, ⟨false, 26649451654352896⟩), (true, ⟨false, 26648682205792876⟩), (true, ⟨false, 26645988384418197⟩), (true, ⟨false, 26644641473730857⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_257 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_156 spec_bn_p38 5
      { pL := ⟨152, 400⟩, pU := ⟨153, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_257 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_258 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18062764], [0, 0, 0, 17307008], [0, 0, 0, 16551251], [0, 0, 0, 15795495], [0, 0, 0, 15039739]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) .leafJointInward) (.split 2 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18265999], [0, 0, 0, 17510243], [0, 0, 0, 16754486], [0, 0, 0, 15998730], [0, 0, 0, 15242974]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 67821039854062001⟩), (false, ⟨false, 62976679864486143⟩), (false, ⟨false, 62371134865789160⟩), (false, ⟨false, 62068362366440669⟩), (false, ⟨false, 61992669241603546⟩), (false, ⟨false, 61954822679184984⟩), (false, ⟨false, 61950091858882663⟩), (true, ⟨false, 40853414806289542⟩), (true, ⟨false, 32214056519947373⟩), (true, ⟨false, 30054216948361830⟩), (true, ⟨false, 28974297162569059⟩), (true, ⟨false, 28434337269672673⟩), (true, ⟨false, 28164357323224480⟩), (true, ⟨false, 28029367350000384⟩), (true, ⟨false, 27961872363388336⟩), (true, ⟨false, 27953435490061830⟩)], [(true, ⟨false, 27816599950797560⟩), (true, ⟨false, 27748182181165425⟩), (true, ⟨false, 27713973296349357⟩), (true, ⟨false, 27696868853941323⟩), (true, ⟨false, 27688316632737306⟩), (true, ⟨false, 27684040522135298⟩), (true, ⟨false, 27681902466834294⟩), (true, ⟨false, 27680833439183792⟩), (true, ⟨false, 27664793848537000⟩), (true, ⟨false, 27660783950875302⟩), (true, ⟨false, 27658779002044453⟩), (true, ⟨false, 27657776527629028⟩)], (.coupledZero 12)⟩, [], [6], 3, true⟩))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_258 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_157 spec_bn_p38 5
      { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_258 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_259 : SlimCountTreeJ := .split 0 t_bn_p38_257 t_bn_p38_258

private theorem ok_bn_p38_259 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_259 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨152, 400⟩, pU := ⟨153, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨153, 400⟩, pU := ⟨154, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_156_eq pc_bn_p38_157_eq ok_bn_p38_257 ok_bn_p38_258

private def t_bn_p38_260 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_260 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_260 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_261 : SlimCountTreeJ := .split 1 t_bn_p38_259 t_bn_p38_260

private theorem ok_bn_p38_261 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_261 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_259 ok_bn_p38_260

private def t_bn_p38_262 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14987097], [0, 0, 0, 14226738], [0, 0, 0, 13466378], [0, 0, 0, 12706019], [0, 0, 0, 11945659]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15288316], [0, 0, 0, 14527956], [0, 0, 0, 13767597], [0, 0, 0, 13007237], [0, 0, 0, 12246878]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14944419], [0, 0, 0, 14188663], [0, 0, 0, 13432906], [0, 0, 0, 12677150], [0, 0, 0, 11921393]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15242974], [0, 0, 0, 14487217], [0, 0, 0, 13731461], [0, 0, 0, 12975704], [0, 0, 0, 12219948]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p38_262 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_262 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_263 : SlimCountTreeJ := .split 3 t_bn_p38_261 t_bn_p38_262

private theorem ok_bn_p38_263 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_263 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_261 ok_bn_p38_262

private def t_bn_p38_264 : SlimCountTreeJ := .split 2 t_bn_p38_256 t_bn_p38_263

private theorem ok_bn_p38_264 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_264 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_256 ok_bn_p38_263

private def t_bn_p38_265 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_265 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_85 spec_bn_p38 5
      { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_265 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_266 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_266 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_266 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_267 : SlimCountTreeJ := .split 0 t_bn_p38_265 t_bn_p38_266

private theorem ok_bn_p38_267 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_267 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_85_eq pc_bn_p38_86_eq ok_bn_p38_265 ok_bn_p38_266

private def t_bn_p38_268 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16596542], [0, 0, 0, 16221149], [0, 0, 0, 15845756], [0, 0, 0, 15470363], [0, 0, 0, 15094970]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16651135], [0, 0, 0, 16275742], [0, 0, 0, 15900349], [0, 0, 0, 15524956], [0, 0, 0, 15149563]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_268 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_85 spec_bn_p38 5
      { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_268 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_269 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16528218], [0, 0, 0, 16155450], [0, 0, 0, 15782682], [0, 0, 0, 15409914], [0, 0, 0, 15037146]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16592009], [0, 0, 0, 16218519], [0, 0, 0, 15845029], [0, 0, 0, 15471539], [0, 0, 0, 15098049]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16557197], [0, 0, 0, 16185027], [0, 0, 0, 15812857], [0, 0, 0, 15440687], [0, 0, 0, 15068518]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p38_269 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_269 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_270 : SlimCountTreeJ := .split 0 t_bn_p38_268 t_bn_p38_269

private theorem ok_bn_p38_270 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_270 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_85_eq pc_bn_p38_86_eq ok_bn_p38_268 ok_bn_p38_269

private def t_bn_p38_271 : SlimCountTreeJ := .split 1 t_bn_p38_267 t_bn_p38_270

private theorem ok_bn_p38_271 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_271 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_267 ok_bn_p38_270

private def t_bn_p38_272 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_272 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_272 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_273 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_273 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_273 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_274 : SlimCountTreeJ := .split 1 t_bn_p38_272 t_bn_p38_273

private theorem ok_bn_p38_274 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_274 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_272 ok_bn_p38_273

private def t_bn_p38_275 : SlimCountTreeJ := .split 3 t_bn_p38_271 t_bn_p38_274

private theorem ok_bn_p38_275 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_275 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_271 ok_bn_p38_274

private def t_bn_p38_276 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12212968], [0, 0, 0, 11933876], [0, 0, 0, 11654784], [0, 0, 0, 11375692], [0, 0, 0, 11096600]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward)

private theorem ok_bn_p38_276 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_85 spec_bn_p38 5
      { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_276 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_277 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, false⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_277 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_277 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_278 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_278 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_278 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_279 : SlimCountTreeJ := .split 3 t_bn_p38_277 t_bn_p38_278

private theorem ok_bn_p38_279 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_279 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_277 ok_bn_p38_278

private def t_bn_p38_280 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[4926874, 0, 0], [4720099, 0, 0], [4513325, 0, 0], [4306550, 0, 0], [4099776, 0, 0]⟩)⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[4967479, 0, 0], [4760705, 0, 0], [4553930, 0, 0], [4347156, 0, 0], [4140381, 0, 0]⟩)⟩, [], [6], 3, true⟩)) .leafJointInward)) (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[5023084, 0, 0], [4816310, 0, 0], [4609535, 0, 0], [4402761, 0, 0], [4195986, 0, 0]⟩)⟩, [], [6], 3, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_280 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_280 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_281 : SlimCountTreeJ := .split 2 t_bn_p38_279 t_bn_p38_280

private theorem ok_bn_p38_281 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_281 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_279 ok_bn_p38_280

private def t_bn_p38_282 : SlimCountTreeJ := .split 0 t_bn_p38_276 t_bn_p38_281

private theorem ok_bn_p38_282 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_282 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_85_eq pc_bn_p38_86_eq ok_bn_p38_276 ok_bn_p38_281

private def t_bn_p38_283 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupled 12 ⟨[6866467, 0, 0], [6581663, 0, 0], [6296860, 0, 0], [6012056, 0, 0], [5727253, 0, 0]⟩)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17993265], [0, 0, 0, 17247729], [0, 0, 0, 16502193], [0, 0, 0, 15756657], [0, 0, 0, 15011120]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward))) .leafJointInward) (.split 2 (.split 0 .leafJointInward (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13526441], [0, 0, 0, 12972160], [0, 0, 0, 12417879], [0, 0, 0, 11863598], [0, 0, 0, 11309317]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_283 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_283 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_284 : SlimCountTreeJ := .split 1 t_bn_p38_282 t_bn_p38_283

private theorem ok_bn_p38_284 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_284 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_282 ok_bn_p38_283

private def t_bn_p38_285 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14877260], [0, 0, 0, 14501867], [0, 0, 0, 14126474], [0, 0, 0, 13751081], [0, 0, 0, 13375688]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14925492], [0, 0, 0, 14550099], [0, 0, 0, 14174706], [0, 0, 0, 13799313], [0, 0, 0, 13423920]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13391929], [0, 0, 0, 13016536], [0, 0, 0, 12641143], [0, 0, 0, 12265750], [0, 0, 0, 11890357]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) .leafJointInward) (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14819927], [0, 0, 0, 14447159], [0, 0, 0, 14074391], [0, 0, 0, 13701623], [0, 0, 0, 13328855]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14867855], [0, 0, 0, 14495087], [0, 0, 0, 14122318], [0, 0, 0, 13749550], [0, 0, 0, 13376782]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13344961], [0, 0, 0, 12972193], [0, 0, 0, 12599425], [0, 0, 0, 12226657], [0, 0, 0, 11853889]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14727872], [0, 0, 0, 13982336], [0, 0, 0, 13236800], [0, 0, 0, 12491263], [0, 0, 0, 11745727]⟩) (.active ⟨[11412980, 0, 0, 0], [10667444, 0, 0, 0], [9921908, 0, 0, 0], [9176372, 0, 0, 0], [8430835, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p38_285 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_285 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_286 : SlimCountTreeJ :=
  (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[(true, ⟨false, 81301217645662805⟩), (true, ⟨false, 72037087125845790⟩), (true, ⟨false, 71964711106159719⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11351204], [0, 0, 0, 10795135], [0, 0, 0, 10239066], [0, 0, 0, 9682997], [0, 0, 0, 9126928]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 58132319874910286⟩), (false, ⟨false, 56921229877516321⟩), (false, ⟨false, 56315684878819339⟩), (false, ⟨false, 56277838316400777⟩), (false, ⟨false, 56268376675796136⟩), (true, ⟨false, 49190827738078504⟩), (true, ⟨false, 46256528586663780⟩), (true, ⟨false, 45522953798810099⟩), (true, ⟨false, 45156166404883258⟩), (true, ⟨false, 44972772707919838⟩), (true, ⟨false, 44881075859438128⟩), (true, ⟨false, 44835227435197273⟩), (true, ⟨false, 44823765329137059⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11560651], [0, 0, 0, 11004582], [0, 0, 0, 10448513], [0, 0, 0, 9892444], [0, 0, 0, 9336375]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p38_286 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_286 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_287 : SlimCountTreeJ := .split 1 t_bn_p38_285 t_bn_p38_286

private theorem ok_bn_p38_287 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_287 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨3784504, 32000000⟩, lamU := ⟨4257567, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4257567, 32000000⟩, lamU := ⟨4730630, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_285 ok_bn_p38_286

private def t_bn_p38_288 : SlimCountTreeJ := .split 3 t_bn_p38_284 t_bn_p38_287

private theorem ok_bn_p38_288 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_288 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_284 ok_bn_p38_287

private def t_bn_p38_289 : SlimCountTreeJ := .split 2 t_bn_p38_275 t_bn_p38_288

private theorem ok_bn_p38_289 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_289 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_275 ok_bn_p38_288

private def t_bn_p38_290 : SlimCountTreeJ := .split 0 t_bn_p38_264 t_bn_p38_289

private theorem ok_bn_p38_290 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_290 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_264 ok_bn_p38_289

private def t_bn_p38_291 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 4 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18356738], [0, 0, 0, 17596378], [0, 0, 0, 16836019], [0, 0, 0, 16075659], [0, 0, 0, 15315300]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67821039854062001⟩), (false, ⟨false, 62976679864486143⟩), (false, ⟨false, 62371134865789160⟩), (false, ⟨false, 62295441740952037⟩), (false, ⟨false, 62276518459742756⟩), (true, ⟨false, 41305445425646566⟩), (true, ⟨false, 37991017283662977⟩), (true, ⟨false, 37162410248167079⟩), (true, ⟨false, 36748106730419130⟩), (true, ⟨false, 36644530850982143⟩), (true, ⟨false, 36631583866052519⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13997860], [0, 0, 0, 13432559], [0, 0, 0, 12867257], [0, 0, 0, 12301955], [0, 0, 0, 11736654]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13594596], [0, 0, 0, 13313198], [0, 0, 0, 13031800], [0, 0, 0, 12750402], [0, 0, 0, 12469004]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13570024], [0, 0, 0, 13289512], [0, 0, 0, 13009000], [0, 0, 0, 12728489], [0, 0, 0, 12447977]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 73314073117408803⟩), (false, ⟨false, 65557110443259763⟩), (false, ⟨false, 61678629106185243⟩), (false, ⟨false, 59739388437647983⟩), (false, ⟨false, 58769768103379353⟩), (false, ⟨false, 58648565561595774⟩), (false, ⟨false, 58633415243872826⟩), (true, ⟨false, 46353427515070901⟩), (true, ⟨false, 44414186846533641⟩), (true, ⟨false, 43444566512265011⟩), (true, ⟨false, 43383965241373221⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18690167], [0, 0, 0, 18312288], [0, 0, 0, 17934410], [0, 0, 0, 17556532], [0, 0, 0, 17178654]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16767359], [0, 0, 0, 16389481], [0, 0, 0, 16011603], [0, 0, 0, 15633725], [0, 0, 0, 15255846]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16822082], [0, 0, 0, 16444204], [0, 0, 0, 16066326], [0, 0, 0, 15688447], [0, 0, 0, 15310569]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p38_291 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_291 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_292 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward))

private theorem ok_bn_p38_292 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_292 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_293 : SlimCountTreeJ := .split 1 t_bn_p38_291 t_bn_p38_292

private theorem ok_bn_p38_293 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_293 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_291 ok_bn_p38_292

private def t_bn_p38_294 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15315300], [0, 0, 0, 14554940], [0, 0, 0, 13794580], [0, 0, 0, 13034221], [0, 0, 0, 12273861]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15310569], [0, 0, 0, 14932691], [0, 0, 0, 14554813], [0, 0, 0, 14176934], [0, 0, 0, 13799056]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p38_294 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_294 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_295 : SlimCountTreeJ := .split 3 t_bn_p38_293 t_bn_p38_294

private theorem ok_bn_p38_295 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_295 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_293 ok_bn_p38_294

private def t_bn_p38_296 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_296 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_296 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_297 : SlimCountTreeJ := .split 2 t_bn_p38_295 t_bn_p38_296

private theorem ok_bn_p38_297 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_297 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_295 ok_bn_p38_296

private def t_bn_p38_298 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[(false, ⟨false, 73516383648130767⟩), (false, ⟨false, 65761007281652679⟩), (false, ⟨false, 61883319098413635⟩), (false, ⟨false, 59944475006794113⟩), (false, ⟨false, 59459763983889232⟩), (true, ⟨false, 46147944369007032⟩), (true, ⟨false, 44209100277387510⟩), (true, ⟨false, 43966744765935069⟩), (true, ⟨false, 43845567010208849⟩), (true, ⟨false, 43815272571277294⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18609193], [0, 0, 0, 18233800], [0, 0, 0, 17858407], [0, 0, 0, 17483014], [0, 0, 0, 17107621]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16705653], [0, 0, 0, 16330260], [0, 0, 0, 15954867], [0, 0, 0, 15579474], [0, 0, 0, 15204081]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16760096], [0, 0, 0, 16384703], [0, 0, 0, 16009310], [0, 0, 0, 15633917], [0, 0, 0, 15258524]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)))))

private theorem ok_bn_p38_298 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_85 spec_bn_p38 5
      { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_298 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_299 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 73650965747665262⟩), (false, ⟨false, 65913973063263391⟩), (false, ⟨false, 62045476721062455⟩), (false, ⟨false, 60111228549961987⟩), (false, ⟨false, 59627666507186870⟩), (false, ⟨false, 59506775996493090⟩), (false, ⟨false, 59446330741146200⟩), (false, ⟨false, 59416108113472755⟩), (true, ⟨false, 45976594905320103⟩), (true, ⟨false, 44042346734219635⟩), (true, ⟨false, 43558784691444518⟩), (true, ⟨false, 43528562063771073⟩), (true, ⟨false, 43513450749934350⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18540938], [0, 0, 0, 18167448], [0, 0, 0, 17793959], [0, 0, 0, 17420469], [0, 0, 0, 17046979]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73750765395678004⟩), (false, ⟨false, 66015337443325323⟩), (false, ⟨false, 62147623467148983⟩), (false, ⟨false, 60213766479060813⟩), (false, ⟨false, 59972034355549791⟩), (false, ⟨false, 59851168293794280⟩), (false, ⟨false, 59790735262916525⟩), (true, ⟨false, 45873665793208981⟩), (true, ⟨false, 43939808805120810⟩), (true, ⟨false, 43698076681609788⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18496286], [0, 0, 0, 18124116], [0, 0, 0, 17751947], [0, 0, 0, 17379777], [0, 0, 0, 17007607]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩))) (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16646354], [0, 0, 0, 16272864], [0, 0, 0, 15899375], [0, 0, 0, 15525885], [0, 0, 0, 15152395]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12409102], [0, 0, 0, 12131962], [0, 0, 0, 11854821], [0, 0, 0, 11577681], [0, 0, 0, 11300540]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_299 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_86 spec_bn_p38 5
      { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_299 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_300 : SlimCountTreeJ := .split 0 t_bn_p38_298 t_bn_p38_299

private theorem ok_bn_p38_300 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_300 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨154, 400⟩, pU := ⟨155, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨155, 400⟩, pU := ⟨156, 400⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_85_eq pc_bn_p38_86_eq ok_bn_p38_298 ok_bn_p38_299

private def t_bn_p38_301 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 4 (.split 4 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13569457], [0, 0, 0, 13015176], [0, 0, 0, 12460895], [0, 0, 0, 11906614], [0, 0, 0, 11352333]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p38_301 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_301 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_302 : SlimCountTreeJ := .split 1 t_bn_p38_300 t_bn_p38_301

private theorem ok_bn_p38_302 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_302 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_300 ok_bn_p38_301

private def t_bn_p38_303 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15258524], [0, 0, 0, 14883131], [0, 0, 0, 14507738], [0, 0, 0, 14132345], [0, 0, 0, 13756952]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15199802], [0, 0, 0, 14827034], [0, 0, 0, 14454266], [0, 0, 0, 14081498], [0, 0, 0, 13708730]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p38_303 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_303 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_304 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 57265284039792320⟩), (false, ⟨false, 57039542742653355⟩), (false, ⟨false, 56926672094083872⟩), (true, ⟨false, 44466116050448794⟩), (true, ⟨false, 40854255296225357⟩), (true, ⟨false, 40797819971940615⟩), (true, ⟨false, 40769602309798244⟩), (true, ⟨false, 40755493478727059⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15606816], [0, 0, 0, 14861280], [0, 0, 0, 14115743], [0, 0, 0, 13370207], [0, 0, 0, 12624671]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p38_304 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_304 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_305 : SlimCountTreeJ := .split 1 t_bn_p38_303 t_bn_p38_304

private theorem ok_bn_p38_305 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_305 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨4730630, 32000000⟩, lamU := ⟨5203693, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨5203693, 32000000⟩, lamU := ⟨5676756, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_303 ok_bn_p38_304

private def t_bn_p38_306 : SlimCountTreeJ := .split 3 t_bn_p38_302 t_bn_p38_305

private theorem ok_bn_p38_306 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_306 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_302 ok_bn_p38_305

private def t_bn_p38_307 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_307 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_307 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_308 : SlimCountTreeJ := .split 2 t_bn_p38_306 t_bn_p38_307

private theorem ok_bn_p38_308 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_308 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_306 ok_bn_p38_307

private def t_bn_p38_309 : SlimCountTreeJ := .split 0 t_bn_p38_297 t_bn_p38_308

private theorem ok_bn_p38_309 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_309 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_297 ok_bn_p38_308

private def t_bn_p38_310 : SlimCountTreeJ := .split 1 t_bn_p38_290 t_bn_p38_309

private theorem ok_bn_p38_310 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_310 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_290 ok_bn_p38_309

private def t_bn_p38_311 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_311 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_311 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_312 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_312 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_312 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_313 : SlimCountTreeJ := .split 3 t_bn_p38_311 t_bn_p38_312

private theorem ok_bn_p38_313 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_313 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_311 ok_bn_p38_312

private def t_bn_p38_314 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 8801103], [0, 0, 0, 8235801], [0, 0, 0, 7670500], [0, 0, 0, 7105198], [0, 0, 0, 6539896]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 8782922], [0, 0, 0, 8221042], [0, 0, 0, 7659163], [0, 0, 0, 7097283], [0, 0, 0, 6535404]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) .leafJointInward))

private theorem ok_bn_p38_314 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_314 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_315 : SlimCountTreeJ := .split 2 t_bn_p38_313 t_bn_p38_314

private theorem ok_bn_p38_315 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_315 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_313 ok_bn_p38_314

private def t_bn_p38_316 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_316 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_316 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_317 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_317 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_317 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_318 : SlimCountTreeJ := .split 3 t_bn_p38_316 t_bn_p38_317

private theorem ok_bn_p38_318 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_318 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_316 ok_bn_p38_317

private def t_bn_p38_319 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)))) (.split 4 (.split 4 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16510387], [0, 0, 0, 15480200], [0, 0, 0, 14450014], [0, 0, 0, 13419828], [0, 0, 0, 12389641]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8874881], [0, 0, 0, 8126940], [0, 0, 0, 7378999], [0, 0, 0, 6631058], [0, 0, 0, 5883117]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p38_319 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_319 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_320 : SlimCountTreeJ := .split 2 t_bn_p38_318 t_bn_p38_319

private theorem ok_bn_p38_320 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_320 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_318 ok_bn_p38_319

private def t_bn_p38_321 : SlimCountTreeJ := .split 0 t_bn_p38_315 t_bn_p38_320

private theorem ok_bn_p38_321 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_321 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_315 ok_bn_p38_320

private def t_bn_p38_322 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p38_322 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_322 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_323 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p38_323 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_323 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_324 : SlimCountTreeJ := .split 3 t_bn_p38_322 t_bn_p38_323

private theorem ok_bn_p38_324 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_324 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_322 ok_bn_p38_323

private def t_bn_p38_325 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_325 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_325 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_326 : SlimCountTreeJ := .split 2 t_bn_p38_324 t_bn_p38_325

private theorem ok_bn_p38_326 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_326 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_324 ok_bn_p38_325

private def t_bn_p38_327 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12287322], [0, 0, 0, 11541786], [0, 0, 0, 10796249], [0, 0, 0, 10050713], [0, 0, 0, 9305177]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_327 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_327 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_328 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) .leafJointInward) (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12816607], [0, 0, 0, 11789733], [0, 0, 0, 10762859], [0, 0, 0, 9735985], [0, 0, 0, 8709111]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [350862, 0, 0, 0], [1395796, 0, 0, 0], [2440729, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_328 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_328 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_329 : SlimCountTreeJ := .split 3 t_bn_p38_327 t_bn_p38_328

private theorem ok_bn_p38_329 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_329 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_327 ok_bn_p38_328

private def t_bn_p38_330 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_330 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_330 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_331 : SlimCountTreeJ := .split 2 t_bn_p38_329 t_bn_p38_330

private theorem ok_bn_p38_331 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_331 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_329 ok_bn_p38_330

private def t_bn_p38_332 : SlimCountTreeJ := .split 0 t_bn_p38_326 t_bn_p38_331

private theorem ok_bn_p38_332 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_332 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_326 ok_bn_p38_331

private def t_bn_p38_333 : SlimCountTreeJ := .split 1 t_bn_p38_321 t_bn_p38_332

private theorem ok_bn_p38_333 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_333 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_321 ok_bn_p38_332

private def t_bn_p38_334 : SlimCountTreeJ := .split 3 t_bn_p38_310 t_bn_p38_333

private theorem ok_bn_p38_334 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_334 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_310 ok_bn_p38_333

private def t_bn_p38_335 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18719741], [0, 0, 0, 18625007], [0, 0, 0, 18530272], [0, 0, 0, 18435538], [0, 0, 0, 18340804]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70317317465115506⟩), (false, ⟨false, 64885972002774612⟩), (false, ⟨false, 63528135637189388⟩), (false, ⟨false, 63443270864340311⟩), (true, ⟨false, 21725381849363575⟩), (true, ⟨false, 10862690924681787⟩), (true, ⟨false, 10523231833285481⟩), (true, ⟨false, 10353502287587328⟩), (true, ⟨false, 10268637514738251⟩), (true, ⟨false, 10226205128313713⟩), (true, ⟨false, 10215597031707578⟩)], [(false, ⟨false, 62979166637821924⟩), (false, ⟨false, 62747114524562730⟩), (false, ⟨false, 62631088467933133⟩), (false, ⟨false, 62602081953775734⟩), (false, ⟨false, 62587578696697034⟩), (false, ⟨false, 62580327068157684⟩), (false, ⟨false, 62576701253888009⟩), (false, ⟨false, 62563044256194516⟩), (false, ⟨false, 62556215757347770⟩)], (.coupledZero 12)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70317317465115506⟩), (false, ⟨false, 64885972002774612⟩), (false, ⟨false, 63528135637189388⟩), (false, ⟨false, 63443270864340311⟩), (true, ⟨false, 21725381849363575⟩), (true, ⟨false, 10862690924681787⟩), (true, ⟨false, 10523231833285481⟩), (true, ⟨false, 10353502287587328⟩), (true, ⟨false, 10268637514738251⟩), (true, ⟨false, 10226205128313713⟩), (true, ⟨false, 10215597031707578⟩)], [(false, ⟨false, 62979166637821924⟩), (false, ⟨false, 62747114524562730⟩), (false, ⟨false, 62631088467933133⟩), (false, ⟨false, 62602081953775734⟩), (false, ⟨false, 62587578696697034⟩), (false, ⟨false, 62580327068157684⟩), (false, ⟨false, 62576701253888009⟩), (false, ⟨false, 62563044256194516⟩), (false, ⟨false, 62556215757347770⟩)], (.coupledZero 12)⟩, [], [4], 1, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70317317465115506⟩), (false, ⟨false, 64885972002774612⟩), (false, ⟨false, 63528135637189388⟩), (false, ⟨false, 63443270864340311⟩), (true, ⟨false, 21725381849363575⟩), (true, ⟨false, 10862690924681787⟩), (true, ⟨false, 10523231833285481⟩), (true, ⟨false, 10353502287587328⟩), (true, ⟨false, 10268637514738251⟩), (true, ⟨false, 10226205128313713⟩), (true, ⟨false, 10215597031707578⟩)], [(false, ⟨false, 62979166637821924⟩), (false, ⟨false, 62747114524562730⟩), (false, ⟨false, 62631088467933133⟩), (false, ⟨false, 62602081953775734⟩), (false, ⟨false, 62587578696697034⟩), (false, ⟨false, 62580327068157684⟩), (false, ⟨false, 62576701253888009⟩), (false, ⟨false, 62563044256194516⟩), (false, ⟨false, 62556215757347770⟩)], (.coupledZero 12)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13162420], [0, 0, 0, 13091988], [0, 0, 0, 13021556], [0, 0, 0, 12951124], [0, 0, 0, 12880692]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12880692], [0, 0, 0, 12810261], [0, 0, 0, 12739829], [0, 0, 0, 12669397], [0, 0, 0, 12598965]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 83878810880405134⟩), (false, ⟨false, 77374691469427652⟩), (false, ⟨false, 74122631763938911⟩), (false, ⟨false, 72496601911194541⟩), (false, ⟨false, 72090094448008448⟩), (false, ⟨false, 72039281015110186⟩), (false, ⟨false, 72013874298661055⟩), (true, ⟨false, 26016477643909927⟩), (true, ⟨false, 22764417938421186⟩), (true, ⟨false, 21138388085676815⟩), (true, ⟨false, 20325373159304630⟩), (true, ⟨false, 19918865696118537⟩), (true, ⟨false, 19893458979669406⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17194017], [0, 0, 0, 17099282], [0, 0, 0, 17004548], [0, 0, 0, 16909814], [0, 0, 0, 16815079]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 83878810880405134⟩), (false, ⟨false, 77374691469427652⟩), (false, ⟨false, 74122631763938911⟩), (false, ⟨false, 72496601911194541⟩), (false, ⟨false, 72090094448008448⟩), (false, ⟨false, 72039281015110186⟩), (false, ⟨false, 72013874298661055⟩), (true, ⟨false, 26016477643909927⟩), (true, ⟨false, 22764417938421186⟩), (true, ⟨false, 21138388085676815⟩), (true, ⟨false, 20325373159304630⟩), (true, ⟨false, 19918865696118537⟩), (true, ⟨false, 19893458979669406⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16815079], [0, 0, 0, 16625611], [0, 0, 0, 16436142], [0, 0, 0, 16246673], [0, 0, 0, 16057205]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p38_335 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_335 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_336 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_336 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_336 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_337 : SlimCountTreeJ := .split 2 t_bn_p38_335 t_bn_p38_336

private theorem ok_bn_p38_337 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_337 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_335 ok_bn_p38_336

private def t_bn_p38_338 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 83878810880405134⟩), (false, ⟨false, 77374691469427652⟩), (false, ⟨false, 74122631763938911⟩), (false, ⟨false, 72496601911194541⟩), (false, ⟨false, 72090094448008448⟩), (false, ⟨false, 72039281015110186⟩), (false, ⟨false, 72013874298661055⟩), (true, ⟨false, 26016477643909927⟩), (true, ⟨false, 22764417938421186⟩), (true, ⟨false, 21138388085676815⟩), (true, ⟨false, 20325373159304630⟩), (true, ⟨false, 19918865696118537⟩), (true, ⟨false, 19893458979669406⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16057205], [0, 0, 0, 15678267], [0, 0, 0, 15299330], [0, 0, 0, 14920392], [0, 0, 0, 14541455]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83878810880405134⟩), (false, ⟨false, 77374691469427652⟩), (false, ⟨false, 74122631763938911⟩), (false, ⟨false, 72496601911194541⟩), (false, ⟨false, 72090094448008448⟩), (false, ⟨false, 72039281015110186⟩), (false, ⟨false, 72013874298661055⟩), (true, ⟨false, 26016477643909927⟩), (true, ⟨false, 22764417938421186⟩), (true, ⟨false, 21138388085676815⟩), (true, ⟨false, 20325373159304630⟩), (true, ⟨false, 19918865696118537⟩), (true, ⟨false, 19893458979669406⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14541455], [0, 0, 0, 14162518], [0, 0, 0, 13783580], [0, 0, 0, 13404643], [0, 0, 0, 13025706]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward)

private theorem ok_bn_p38_338 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_338 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_339 : SlimCountTreeJ := .split 3 t_bn_p38_337 t_bn_p38_338

private theorem ok_bn_p38_339 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_339 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_337 ok_bn_p38_338

private def t_bn_p38_340 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84105310180011494⟩), (false, ⟨false, 77714440418837192⟩), (false, ⟨false, 74519005538250041⟩), (false, ⟨false, 72921288097956465⟩), (false, ⟨false, 72122429377809677⟩), (false, ⟨false, 71723000017736283⟩), (false, ⟨false, 71523285337699586⟩), (false, ⟨false, 71423427997681238⟩), (false, ⟨false, 71373499327672064⟩), (false, ⟨false, 71361017160169770⟩), (true, ⟨false, 25563479044697208⟩), (true, ⟨false, 19172609283522906⟩), (true, ⟨false, 18773179923449512⟩), (true, ⟨false, 18573465243412815⟩), (true, ⟨false, 18548500908408227⟩), (true, ⟨false, 18536018740905933⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.coupledZero 12)⟩, [], [4], 1, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.coupledZero 12)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.coupledZero 12)⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p38_340 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_340 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_341 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.coupledZero 12)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70701655498597377⟩), (false, ⟨false, 65366394544626951⟩), (false, ⟨false, 64699486925380647⟩), (false, ⟨false, 64366033115757495⟩), (false, ⟨false, 64199306210945919⟩), (false, ⟨false, 64157624484743025⟩), (false, ⟨false, 64136783621641578⟩), (true, ⟨false, 21341043815881704⟩), (true, ⟨false, 10670521907940852⟩), (true, ⟨false, 10337068098317700⟩), (true, ⟨false, 10253704645911912⟩), (true, ⟨false, 10243284214361188⟩)], [(false, ⟨false, 63675028248550143⟩), (false, ⟨false, 63444150562004425⟩), (false, ⟨false, 63328711718731566⟩), (false, ⟨false, 63270992297095137⟩), (false, ⟨false, 63242132586276922⟩), (false, ⟨false, 63227702730867815⟩), (false, ⟨false, 63220487803163261⟩), (false, ⟨false, 63216880339310984⟩), (false, ⟨false, 63210114583131005⟩), (false, ⟨false, 63206731705041016⟩)], (.ownSingle 10)⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12230077], [0, 0, 0, 12160568], [0, 0, 0, 12091060], [0, 0, 0, 12021551], [0, 0, 0, 11952043]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11952043], [0, 0, 0, 11882534], [0, 0, 0, 11813025], [0, 0, 0, 11743517], [0, 0, 0, 11674008]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p38_341 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_341 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_342 : SlimCountTreeJ := .split 3 t_bn_p38_340 t_bn_p38_341

private theorem ok_bn_p38_342 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_342 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_340 ok_bn_p38_341

private def t_bn_p38_343 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_343 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_343 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_344 : SlimCountTreeJ := .split 2 t_bn_p38_342 t_bn_p38_343

private theorem ok_bn_p38_344 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_344 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_342 ok_bn_p38_343

private def t_bn_p38_345 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15702136], [0, 0, 0, 15608643], [0, 0, 0, 15515150], [0, 0, 0, 15421658], [0, 0, 0, 15328165]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15328165], [0, 0, 0, 15234672], [0, 0, 0, 15141180], [0, 0, 0, 15047687], [0, 0, 0, 14954195]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14954195], [0, 0, 0, 14860702], [0, 0, 0, 14767209], [0, 0, 0, 14673717], [0, 0, 0, 14580224]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14580224], [0, 0, 0, 14486731], [0, 0, 0, 14393239], [0, 0, 0, 14299746], [0, 0, 0, 14206253]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_345 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_345 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_346 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14206253], [0, 0, 0, 14112761], [0, 0, 0, 14019268], [0, 0, 0, 13925776], [0, 0, 0, 13832283]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 84056197665089075⟩), (false, ⟨false, 77640771646453564⟩), (false, ⟨false, 74433058637135808⟩), (false, ⟨false, 72829202132476930⟩), (false, ⟨false, 72728961100935750⟩), (false, ⟨false, 72678840585165160⟩), (true, ⟨false, 25661704074542045⟩), (true, ⟨false, 22453991065224289⟩), (true, ⟨false, 20850134560565411⟩), (true, ⟨false, 20048206308235972⟩), (true, ⟨false, 19998085792465382⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13319796], [0, 0, 0, 13226304], [0, 0, 0, 13132811], [0, 0, 0, 13039318], [0, 0, 0, 12945826]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩))))

private theorem ok_bn_p38_346 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_346 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_347 : SlimCountTreeJ := .split 3 t_bn_p38_345 t_bn_p38_346

private theorem ok_bn_p38_347 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_347 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_345 ok_bn_p38_346

private def t_bn_p38_348 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_348 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_348 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_349 : SlimCountTreeJ := .split 2 t_bn_p38_347 t_bn_p38_348

private theorem ok_bn_p38_349 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_349 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_347 ok_bn_p38_348

private def t_bn_p38_350 : SlimCountTreeJ := .split 3 t_bn_p38_344 t_bn_p38_349

private theorem ok_bn_p38_350 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_350 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_344 ok_bn_p38_349

private def t_bn_p38_351 : SlimCountTreeJ := .split 0 t_bn_p38_339 t_bn_p38_350

private theorem ok_bn_p38_351 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_351 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_339 ok_bn_p38_350

private def t_bn_p38_352 : SlimCountTreeJ :=
  (.split 0 .leafJointInward .leafJointInward)

private theorem ok_bn_p38_352 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨3311441, 16000000⟩, lamU := ⟨3784504, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_352 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_353 : SlimCountTreeJ := .split 1 t_bn_p38_351 t_bn_p38_352

private theorem ok_bn_p38_353 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_353 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2838378, 16000000⟩, lamU := ⟨3311441, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨3311441, 16000000⟩, lamU := ⟨3784504, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_351 ok_bn_p38_352

private def t_bn_p38_354 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 83878810880405134⟩), (false, ⟨false, 77374691469427652⟩), (false, ⟨false, 74122631763938911⟩), (false, ⟨false, 72496601911194541⟩), (false, ⟨false, 72090094448008448⟩), (false, ⟨false, 72039281015110186⟩), (false, ⟨false, 72013874298661055⟩), (true, ⟨false, 26016477643909927⟩), (true, ⟨false, 22764417938421186⟩), (true, ⟨false, 21138388085676815⟩), (true, ⟨false, 20325373159304630⟩), (true, ⟨false, 19918865696118537⟩), (true, ⟨false, 19893458979669406⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13025706], [0, 0, 0, 12267831], [0, 0, 0, 11509956], [0, 0, 0, 10752081], [0, 0, 0, 9994207]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [3], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 808506], [0, 0, 0, 1366942], [0, 0, 0, 1925378], [0, 0, 0, 2483813], [0, 0, 0, 3042249]⟩) (.active ⟨[0, 0, 0, 2417046], [0, 0, 0, 1858610], [0, 0, 0, 1300175], [0, 0, 0, 741739], [0, 0, 0, 183303]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) .leafJointInward)) (.split 3 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 84056197665089075⟩), (false, ⟨false, 77640771646453564⟩), (false, ⟨false, 74433058637135808⟩), (false, ⟨false, 72829202132476930⟩), (false, ⟨false, 72728961100935750⟩), (false, ⟨false, 72678840585165160⟩), (true, ⟨false, 25661704074542045⟩), (true, ⟨false, 22453991065224289⟩), (true, ⟨false, 20850134560565411⟩), (true, ⟨false, 20048206308235972⟩), (true, ⟨false, 19998085792465382⟩)], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84056197665089075⟩), (false, ⟨false, 77640771646453564⟩), (false, ⟨false, 74433058637135808⟩), (false, ⟨false, 72829202132476930⟩), (false, ⟨false, 72728961100935750⟩), (false, ⟨false, 72678840585165160⟩), (true, ⟨false, 25661704074542045⟩), (true, ⟨false, 22453991065224289⟩), (true, ⟨false, 20850134560565411⟩), (true, ⟨false, 20048206308235972⟩), (true, ⟨false, 19998085792465382⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 11449944], [0, 0, 0, 11075973], [0, 0, 0, 10702002], [0, 0, 0, 10328032], [0, 0, 0, 9954061]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 1054529], [0, 0, 0, 1433079], [0, 0, 0, 1811628], [0, 0, 0, 2190178], [0, 0, 0, 2568728]⟩) (.active ⟨[0, 0, 0, 2149603], [0, 0, 0, 1771053], [0, 0, 0, 1392503], [0, 0, 0, 1013953], [0, 0, 0, 635403]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 1909763], [0, 0, 0, 2191202], [0, 0, 0, 2472641], [0, 0, 0, 2754080], [0, 0, 0, 3035519]⟩) (.active ⟨[0, 0, 0, 1294369], [0, 0, 0, 1012930], [0, 0, 0, 731491], [0, 0, 0, 450052], [0, 0, 0, 168613]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩))) .leafJointInward))) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p38_354 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_354 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_355 : SlimCountTreeJ := .split 3 t_bn_p38_353 t_bn_p38_354

private theorem ok_bn_p38_355 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_355 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_353 ok_bn_p38_354

private def t_bn_p38_356 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_356 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_356 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_357 : SlimCountTreeJ := .split 2 t_bn_p38_355 t_bn_p38_356

private theorem ok_bn_p38_357 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_357 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_355 ok_bn_p38_356

private def t_bn_p38_358 : SlimCountTreeJ := .split 1 t_bn_p38_334 t_bn_p38_357

private theorem ok_bn_p38_358 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_358 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_334 ok_bn_p38_357

private def t_bn_p38_359 : SlimCountTreeJ := .split 3 t_bn_p38_249 t_bn_p38_358

private theorem ok_bn_p38_359 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_359 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_249 ok_bn_p38_358

private def t_bn_p38_360 : SlimCountTreeJ := .split 1 t_bn_p38_136 t_bn_p38_359

private theorem ok_bn_p38_360 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_360 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_136 ok_bn_p38_359

private def t_bn_p38_361 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p38_361 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨473063, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_361 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_362 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_362 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_362 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_363 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_bn_p38_363 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_363 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_364 : SlimCountTreeJ := .split 3 t_bn_p38_362 t_bn_p38_363

private theorem ok_bn_p38_364 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_364 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_362 ok_bn_p38_363

private def t_bn_p38_365 : SlimCountTreeJ := .split 1 t_bn_p38_361 t_bn_p38_364

private theorem ok_bn_p38_365 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_365 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨473063, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 8000000⟩, lamU := ⟨946126, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_361 ok_bn_p38_364

private def t_bn_p38_366 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p38_366 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_366 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_367 : SlimCountTreeJ := .split 3 t_bn_p38_365 t_bn_p38_366

private theorem ok_bn_p38_367 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_367 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_365 ok_bn_p38_366

private def t_bn_p38_368 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p38_368 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_368 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_369 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward))

private theorem ok_bn_p38_369 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_369 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_370 : SlimCountTreeJ := .split 2 t_bn_p38_368 t_bn_p38_369

private theorem ok_bn_p38_370 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_370 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_368 ok_bn_p38_369

private def t_bn_p38_371 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_371 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_371 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_372 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p38_372 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_372 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_373 : SlimCountTreeJ := .split 3 t_bn_p38_371 t_bn_p38_372

private theorem ok_bn_p38_373 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_373 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_371 ok_bn_p38_372

private def t_bn_p38_374 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p38_374 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_374 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_375 : SlimCountTreeJ := .split 2 t_bn_p38_373 t_bn_p38_374

private theorem ok_bn_p38_375 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_375 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_373 ok_bn_p38_374

private def t_bn_p38_376 : SlimCountTreeJ := .split 0 t_bn_p38_370 t_bn_p38_375

private theorem ok_bn_p38_376 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_376 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_370 ok_bn_p38_375

private def t_bn_p38_377 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6562902], [0, 0, 0, 5802542], [0, 0, 0, 5589495], [0, 0, 0, 6339102], [0, 0, 0, 7088709]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6573674], [0, 0, 0, 5817917], [0, 0, 0, 5595855], [0, 0, 0, 6348852], [0, 0, 0, 7101849]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p38_377 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_377 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_378 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p38_378 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_378 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_379 : SlimCountTreeJ := .split 3 t_bn_p38_377 t_bn_p38_378

private theorem ok_bn_p38_379 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_379 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_377 ok_bn_p38_378

private def t_bn_p38_380 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_380 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_380 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_381 : SlimCountTreeJ := .split 2 t_bn_p38_379 t_bn_p38_380

private theorem ok_bn_p38_381 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_381 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_379 ok_bn_p38_380

private def t_bn_p38_382 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6523954], [0, 0, 0, 5773168], [0, 0, 0, 5542082], [0, 0, 0, 6298067], [0, 0, 0, 7054052]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2948581], [0, 0, 0, 3512610], [0, 0, 0, 4076639], [0, 0, 0, 4640668], [0, 0, 0, 5204697]⟩) (.active ⟨[0, 0, 0, 299103], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6323033], [0, 0, 0, 5577497], [0, 0, 0, 5647227], [0, 0, 0, 6405875], [0, 0, 0, 7164522]⟩) (.active ⟨[882246, 0, 0, 0], [1640894, 0, 0, 0], [1584275, 0, 0, 0], [838739, 0, 0, 0], [93203, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_382 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_382 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_383 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p38_383 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_383 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_384 : SlimCountTreeJ := .split 3 t_bn_p38_382 t_bn_p38_383

private theorem ok_bn_p38_384 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_384 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_382 ok_bn_p38_383

private def t_bn_p38_385 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_385 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_385 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_386 : SlimCountTreeJ := .split 2 t_bn_p38_384 t_bn_p38_385

private theorem ok_bn_p38_386 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_386 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_384 ok_bn_p38_385

private def t_bn_p38_387 : SlimCountTreeJ := .split 0 t_bn_p38_381 t_bn_p38_386

private theorem ok_bn_p38_387 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_387 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_381 ok_bn_p38_386

private def t_bn_p38_388 : SlimCountTreeJ := .split 1 t_bn_p38_376 t_bn_p38_387

private theorem ok_bn_p38_388 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_388 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_376 ok_bn_p38_387

private def t_bn_p38_389 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p38_389 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_389 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_390 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)

private theorem ok_bn_p38_390 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_11 spec_bn_p38 5
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_390 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_391 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩))))) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward)

private theorem ok_bn_p38_391 :
    checkJointSubtreeFast sqN_bn_p38 pc_bn_p38_12 spec_bn_p38 5
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_391 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_392 : SlimCountTreeJ := .split 0 t_bn_p38_390 t_bn_p38_391

private theorem ok_bn_p38_392 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_392 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p38_11_eq pc_bn_p38_12_eq ok_bn_p38_390 ok_bn_p38_391

private def t_bn_p38_393 : SlimCountTreeJ := .split 1 t_bn_p38_389 t_bn_p38_392

private theorem ok_bn_p38_393 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_393 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_389 ok_bn_p38_392

private def t_bn_p38_394 : SlimCountTreeJ := .split 3 t_bn_p38_388 t_bn_p38_393

private theorem ok_bn_p38_394 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_394 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_388 ok_bn_p38_393

private def t_bn_p38_395 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5011136], [0, 0, 0, 4447682], [0, 0, 0, 4242276], [0, 0, 0, 4800712], [0, 0, 0, 5359148]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 110105, 0], [0, 0, 244271, 0], [0, 0, 44037, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4066707], [0, 0, 0, 4490467], [0, 0, 0, 4914227], [0, 0, 0, 5337987], [0, 0, 0, 5761748]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3035519], [0, 0, 0, 3598397], [0, 0, 0, 4161274], [0, 0, 0, 4724152], [0, 0, 0, 5287030]⟩) (.active ⟨[0, 0, 0, 168613], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4077108], [0, 0, 0, 4504239], [0, 0, 0, 4931370], [0, 0, 0, 5358502], [0, 0, 0, 5785633]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p38_395 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_395 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_396 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 63429083725555654⟩), (false, ⟨false, 58785336397801801⟩), (false, ⟨false, 56463462733924875⟩), (false, ⟨false, 55302525901986412⟩), (false, ⟨false, 54722057486017180⟩), (false, ⟨false, 54576940382024872⟩), (false, ⟨false, 54540661106026795⟩), (true, ⟨false, 18574989311015410⟩), (true, ⟨false, 9287494655507705⟩), (true, ⟨false, 6965620991630778⟩), (true, ⟨false, 6675386783646162⟩), (true, ⟨false, 6602828231650008⟩), (true, ⟨false, 6566548955651931⟩), (true, ⟨false, 6548409317652892⟩)], [(false, ⟨false, 53329840269590976⟩), (false, ⟨false, 53027135060482021⟩), (false, ⟨false, 52875782455927543⟩), (false, ⟨false, 52800106153650304⟩), (false, ⟨false, 52762268002511685⟩), (false, ⟨false, 52743348926942375⟩), (false, ⟨false, 52733889389157720⟩), (false, ⟨false, 52729159620265393⟩), (false, ⟨false, 52726794735819229⟩), (false, ⟨false, 52696042000189232⟩), (false, ⟨false, 52680665632374234⟩), (false, ⟨false, 52672977448466735⟩), (false, ⟨false, 52669133356512985⟩), (false, ⟨false, 52667211310536110⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward))) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p38_396 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_396 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_397 : SlimCountTreeJ := .split 3 t_bn_p38_395 t_bn_p38_396

private theorem ok_bn_p38_397 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_397 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_395 ok_bn_p38_396

private def t_bn_p38_398 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_398 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_398 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_399 : SlimCountTreeJ := .split 2 t_bn_p38_397 t_bn_p38_398

private theorem ok_bn_p38_399 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_399 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_397 ok_bn_p38_398

private def t_bn_p38_400 : SlimCountTreeJ := .split 1 t_bn_p38_394 t_bn_p38_399

private theorem ok_bn_p38_400 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_400 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_394 ok_bn_p38_399

private def t_bn_p38_401 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p38_401 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_401 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_402 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 0 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 63890327658118256⟩), (false, ⟨false, 59308656131907694⟩), (false, ⟨false, 57017820368802413⟩), (false, ⟨false, 55872402487249772⟩), (false, ⟨false, 55586048016861612⟩), (false, ⟨false, 55550253708063092⟩), (false, ⟨false, 55532356553663832⟩), (true, ⟨false, 18326686104842248⟩), (true, ⟨false, 9163343052421124⟩), (true, ⟨false, 6872507289315843⟩), (true, ⟨false, 6836712980517322⟩), (true, ⟨false, 6818815826118062⟩), (true, ⟨false, 6809867248918432⟩)], [(false, ⟨false, 54286267178615354⟩), (false, ⟨false, 53974744834853234⟩), (false, ⟨false, 53818983662972174⟩), (false, ⟨false, 53741103077031644⟩), (false, ⟨false, 53702162784061379⟩), (false, ⟨false, 53682692637576247⟩), (false, ⟨false, 53672957564333681⟩), (false, ⟨false, 53668090027712398⟩), (false, ⟨false, 53665656259401756⟩), (false, ⟨false, 53649832011928854⟩), (false, ⟨false, 53641919888192403⟩), (false, ⟨false, 53637963826324177⟩), (false, ⟨false, 53635985795390064⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 .leafJointInward .leafJointInward))) .leafJointInward)

private theorem ok_bn_p38_402 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_402 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_403 : SlimCountTreeJ := .split 1 t_bn_p38_401 t_bn_p38_402

private theorem ok_bn_p38_403 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_403 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_401 ok_bn_p38_402

private def t_bn_p38_404 : SlimCountTreeJ := .split 3 t_bn_p38_400 t_bn_p38_403

private theorem ok_bn_p38_404 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_404 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_400 ok_bn_p38_403

private def t_bn_p38_405 : SlimCountTreeJ := .split 1 t_bn_p38_367 t_bn_p38_404

private theorem ok_bn_p38_405 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_405 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_367 ok_bn_p38_404

private def t_bn_p38_406 : SlimCountTreeJ := .split 3 t_bn_p38_360 t_bn_p38_405

private theorem ok_bn_p38_406 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_406 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_360 ok_bn_p38_405

private def t_bn_p38_407 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_407 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 2000000⟩, lamU := ⟨946126, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_407 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_408 : SlimCountTreeJ := .split 1 t_bn_p38_406 t_bn_p38_407

private theorem ok_bn_p38_408 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 5
      spec_bn_p38.rootBoxShift t_bn_p38_408 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 2000000⟩, lamU := ⟨946126, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_406 ok_bn_p38_407

private def t_bn_p38_409 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 1, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p38_409 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_409 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_410 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) .leafJointInward)))

private theorem ok_bn_p38_410 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_410 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_411 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p38_411 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_411 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_412 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) .leafJointInward))

private theorem ok_bn_p38_412 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_412 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_413 : SlimCountTreeJ := .split 1 t_bn_p38_411 t_bn_p38_412

private theorem ok_bn_p38_413 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_413 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1892252, 16000000⟩, lamU := ⟨2365315, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨2365315, 16000000⟩, lamU := ⟨2838378, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_411 ok_bn_p38_412

private def t_bn_p38_414 : SlimCountTreeJ := .split 3 t_bn_p38_410 t_bn_p38_413

private theorem ok_bn_p38_414 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_414 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_410 ok_bn_p38_413

private def t_bn_p38_415 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p38_415 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_415 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_416 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p38_416 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_416 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_417 : SlimCountTreeJ := .split 3 t_bn_p38_415 t_bn_p38_416

private theorem ok_bn_p38_417 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_417 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_415 ok_bn_p38_416

private def t_bn_p38_418 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_418 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_418 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_419 : SlimCountTreeJ := .split 2 t_bn_p38_417 t_bn_p38_418

private theorem ok_bn_p38_419 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_419 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_417 ok_bn_p38_418

private def t_bn_p38_420 : SlimCountTreeJ := .split 1 t_bn_p38_414 t_bn_p38_419

private theorem ok_bn_p38_420 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_420 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨946126, 8000000⟩, lamU := ⟨1419189, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨1419189, 8000000⟩, lamU := ⟨1892252, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_414 ok_bn_p38_419

private def t_bn_p38_421 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward))

private theorem ok_bn_p38_421 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_421 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_422 : SlimCountTreeJ := .split 3 t_bn_p38_420 t_bn_p38_421

private theorem ok_bn_p38_422 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_422 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_420 ok_bn_p38_421

private def t_bn_p38_423 : SlimCountTreeJ := .split 1 t_bn_p38_409 t_bn_p38_422

private theorem ok_bn_p38_423 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_423 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨473063, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 4000000⟩, lamU := ⟨946126, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_409 ok_bn_p38_422

private def t_bn_p38_424 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_424 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_424 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_425 : SlimCountTreeJ := .split 3 t_bn_p38_423 t_bn_p38_424

private theorem ok_bn_p38_425 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_425 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_423 ok_bn_p38_424

private def t_bn_p38_426 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p38_426 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 2000000⟩, lamU := ⟨946126, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ } t_bn_p38_426 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_427 : SlimCountTreeJ := .split 1 t_bn_p38_425 t_bn_p38_426

private theorem ok_bn_p38_427 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 6
      spec_bn_p38.rootBoxShift t_bn_p38_427 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨473063, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨473063, 2000000⟩, lamU := ⟨946126, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨67229, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p38_425 ok_bn_p38_426

private def t_bn_p38_428 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_428 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 7
      spec_bn_p38.rootBoxShift t_bn_p38_428 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_429 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_429 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 8
      spec_bn_p38.rootBoxShift t_bn_p38_429 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_430 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_430 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 9
      spec_bn_p38.rootBoxShift t_bn_p38_430 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_431 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_431 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 10
      spec_bn_p38.rootBoxShift t_bn_p38_431 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_432 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_432 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 11
      spec_bn_p38.rootBoxShift t_bn_p38_432 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_433 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_433 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 12
      spec_bn_p38.rootBoxShift t_bn_p38_433 = true := by
  prawitz_kernel_rfl

private def t_bn_p38_434 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p38_434 :
    checkJointSubtreeFast sqN_bn_p38 rc0_bn_p38 spec_bn_p38 13
      spec_bn_p38.rootBoxShift t_bn_p38_434 = true := by
  prawitz_kernel_rfl

private def roots_bn_p38 : List SlimCountTreeJ :=
  [t_bn_p38_1, t_bn_p38_2, t_bn_p38_3, t_bn_p38_4, t_bn_p38_57, t_bn_p38_408, t_bn_p38_427, t_bn_p38_428, t_bn_p38_429, t_bn_p38_430, t_bn_p38_431, t_bn_p38_432, t_bn_p38_433, t_bn_p38_434]

private theorem roots_bn_p38_ok :
    checkJointCountForestFast spec_bn_p38 roots_bn_p38 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p38_eq rc0_bn_p38_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p38_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p38_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p38_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p38_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p38_57
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p38_408
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p38_427
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p38_428
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p38_429
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p38_430
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p38_431
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p38_432
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p38_433
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p38_434
    (by decide)))))))))))))))

theorem bn_p38_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p38 P H) :
    Real.sqrt (spec_bn_p38.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p38.n H - gaussianCDF (H / Real.sqrt (spec_bn_p38.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p38_ok

end BerryEsseen.Data.Finite12To14.N13

end
