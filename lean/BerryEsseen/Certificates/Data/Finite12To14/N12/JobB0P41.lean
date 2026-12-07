module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p41 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨41, 100⟩, pU := ⟨42, 100⟩,
    lamMax := ⟨182013, 500000⟩, d0 := ⟨145599, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨20461, 50000⟩, outer1 := ⟨546427, 1000000⟩,
    hMinus := ⟨339393, 200000⟩, hPlus := ⟨1583527, 1000000⟩,
    dCap := ⟨1108557, 1000000⟩,
    bCharge := ⟨0, 1⟩, gCharge := ⟨761381, 100000⟩, hCharge := ⟨304527, 100000⟩,
    gapA := ⟨518209, 1000000⟩, gapB := ⟨847423, 1000000⟩,
    quads := [
    { a := ⟨false, 197617, 250000⟩, fPlus := ⟨false, 6224, 15625⟩, fMinus := ⟨false, 125437, 200000⟩, qBudget := ⟨25021, 62500⟩ },
    { a := ⟨false, 105671, 125000⟩, fPlus := ⟨false, 6224, 15625⟩, fMinus := ⟨false, 125437, 200000⟩, qBudget := ⟨47563, 100000⟩ },
    { a := ⟨false, 790761, 1000000⟩, fPlus := ⟨false, 398289, 1000000⟩, fMinus := ⟨false, 627391, 1000000⟩, qBudget := ⟨80117, 200000⟩ },
    { a := ⟨false, 845693, 1000000⟩, fPlus := ⟨false, 398289, 1000000⟩, fMinus := ⟨false, 627391, 1000000⟩, qBudget := ⟨237947, 500000⟩ },
    { a := ⟨false, 689017, 1000000⟩, fPlus := ⟨false, 396517, 1000000⟩, fMinus := ⟨false, 31759, 50000⟩, qBudget := ⟨204993, 500000⟩ },
    { a := ⟨false, 738379, 1000000⟩, fPlus := ⟨false, 396517, 1000000⟩, fMinus := ⟨false, 31759, 50000⟩, qBudget := ⟨24293, 50000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 77891, 1000000⟩, ⟨false, 238043, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p41 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_b0_p41_eq :
    sqN_b0_p41 = sqrtCheckedF (DInterval.ofNat spec_b0_p41.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p41 : ProbSlabCache :=
  { n := 12, pL := ⟨41, 100⟩, pU := ⟨42, 100⟩,
    massTbl := [(⟨false, 1670843073353296⟩, ⟨false, 2051274964429340⟩), (⟨false, 14519050154656224⟩, ⟨false, 17105547161003988⟩), (⟨false, 57825872167682520⟩, ⟨false, 65377981098413610⟩), (⟨false, 139579691439233760⟩, ⟨false, 151440521188415580⟩), (⟨false, 227418635189786040⟩, ⟨false, 236786238637819695⟩), (⟨false, 263274190756625664⟩, ⟨false, 263564109606239640⟩), (⟨false, 213445459737716052⟩, ⟨false, 222605256228576144⟩), (⟨false, 127137005073796608⟩, ⟨false, 138168779728081608⟩), (⟨false, 55218402627390585⟩, ⟨false, 62533283928657795⟩), (⟨false, 17054271244617640⟩, ⟨false, 20125654597728900⟩), (⟨false, 3555381971335524⟩, ⟨false, 4372124964334248⟩), (⟨false, 449216212094784⟩, ⟨false, 575640277435860⟩), (⟨false, 26013933186280⟩, ⟨false, 34736913293543⟩)],
    cumHiTbl := [⟨false, 2051274964429340⟩, ⟨false, 19156822125433328⟩, ⟨false, 84534803223846938⟩, ⟨false, 235975324412262518⟩, ⟨false, 472761563050082213⟩, ⟨false, 736035753806708669⟩, ⟨false, 949481213544425645⟩, ⟨false, 1076618218618223045⟩, ⟨false, 1131836621245614125⟩, ⟨false, 1148890892490232205⟩, ⟨false, 1152446274461567861⟩, ⟨false, 1152895490673662669⟩, ⟨false, 1152921504606848950⟩],
    cdfMidTbl := [⟨⟨false, 1852124313113465⟩, ⟨false, 1852124313113466⟩⟩, ⟨⟨false, 17618926158079361⟩, ⟨false, 17618926158079386⟩⟩, ⟨⟨false, 79136405151471959⟩, ⟨false, 79136405151472050⟩⟩, ⟨⟨false, 224605087671460039⟩, ⟨false, 224605087671460570⟩⟩, ⟨⟨false, 456795484770671854⟩, ⟨false, 456795484770672880⟩⟩, ⟨⟨false, 720341508144819742⟩, ⟨false, 720341508144821560⟩⟩, ⟨⟨false, 938461507547070226⟩, ⟨false, 938461507547072968⟩⟩, ⟨⟨false, 1071091250773347226⟩, ⟨false, 1071091250773350760⟩⟩, ⟨⟨false, 1129896104874741121⟩, ⟨false, 1129896104874745150⟩⟩, ⟨⟨false, 1148436666661695361⟩, ⟨false, 1148436666661699610⟩⟩, ⟨⟨false, 1152382478529175327⟩, ⟨false, 1152382478529179642⟩⟩, ⟨⟨false, 1152891417744405835⟩, ⟨false, 1152891417744410174⟩⟩, ⟨⟨false, 1152921504606844676⟩, ⟨false, 1152921504606849016⟩⟩] }

private theorem rc0_b0_p41_eq :
    rc0_b0_p41 = buildProbSlabCache spec_b0_p41.n
      spec_b0_p41.rootBoxShift.pL spec_b0_p41.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p41_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_1 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 0
      spec_b0_p41.rootBoxShift t_b0_p41_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_2 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 1
      spec_b0_p41.rootBoxShift t_b0_p41_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_3 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 2
      spec_b0_p41.rootBoxShift t_b0_p41_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_4 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 3
      spec_b0_p41.rootBoxShift t_b0_p41_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_5 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_6 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 125897468322277461⟩), (false, ⟨false, 123274604398896680⟩), (false, ⟨false, 121963172437206290⟩), (false, ⟨false, 121307456456361095⟩), (false, ⟨false, 121143527461149796⟩), (false, ⟨false, 121102545212346971⟩), (true, ⟨false, 125897468322277461⟩), (true, ⟨false, 123274604398896680⟩), (true, ⟨false, 121963172437206290⟩), (true, ⟨false, 121307456456361095⟩), (true, ⟨false, 121143527461149796⟩), (true, ⟨false, 121102545212346971⟩)], [], .fast⟩, [], [6], 6, true⟩) (.split 3 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4427689], [0, 0, 0, 4553121], [0, 0, 0, 4678553], [0, 0, 0, 4803985], [0, 0, 0, 4929418]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p41_6 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_6 = true := by
  prawitz_kernel_rfl

private def pc_b0_p41_7 : ProbSlabCache :=
  { n := 12, pL := ⟨82, 200⟩, pU := ⟨83, 200⟩,
    massTbl := [(⟨false, 1852124313113465⟩, ⟨false, 2051274964429340⟩), (⟨false, 15766801844965896⟩, ⟨false, 17105547161003988⟩), (⟨false, 61517478993392598⟩, ⟨false, 65377981098413610⟩), (⟨false, 145468682519988080⟩, ⟨false, 151440521188415580⟩), (⟨false, 232190397099211815⟩, ⟨false, 236786238637819695⟩), (⟨false, 263274190756625664⟩, ⟨false, 263546023374148680⟩), (⟨false, 213445459737716052⟩, ⟨false, 218119999402251408⟩), (⟨false, 127137005073796608⟩, ⟨false, 132629743226277792⟩), (⟨false, 55218402627390585⟩, ⟨false, 58804854101394390⟩), (⟨false, 17054271244617640⟩, ⟨false, 18540561786954460⟩), (⟨false, 3555381971335524⟩, ⟨false, 3945811867480032⟩), (⟨false, 449216212094784⟩, ⟨false, 508939215230532⟩), (⟨false, 26013933186280⟩, ⟨false, 30086862438842⟩)],
    cumHiTbl := [⟨false, 2051274964429340⟩, ⟨false, 19156822125433328⟩, ⟨false, 84534803223846938⟩, ⟨false, 235975324412262518⟩, ⟨false, 472761563050082213⟩, ⟨false, 736035753806708669⟩, ⟨false, 949481213544425645⟩, ⟨false, 1076618218618223045⟩, ⟨false, 1131836621245614125⟩, ⟨false, 1148890892490232205⟩, ⟨false, 1152446274461567861⟩, ⟨false, 1152895490673662669⟩, ⟨false, 1152921504606848950⟩],
    cdfMidTbl := [⟨⟨false, 1949369609479181⟩, ⟨false, 1949369609479182⟩⟩, ⟨⟨false, 18373845468069725⟩, ⟨false, 18373845468069738⟩⟩, ⟨⟨false, 81800278836882107⟩, ⟨false, 81800278836882252⟩⟩, ⟨⟨false, 230245122891549487⟩, ⟨false, 230245122891549852⟩⟩, ⟨⟨false, 464756392488550477⟩, ⟨false, 464756392488551337⟩⟩, ⟨⟨false, 728207350674117277⟩, ⟨false, 728207350674118929⟩⟩, ⟨⟨false, 944012922804847705⟩, ⟨false, 944012922804850281⟩⟩, ⟨⟨false, 1073889832476229105⟩, ⟨false, 1073889832476232473⟩⟩, ⟨⟨false, 1130883689113936600⟩, ⟨false, 1130883689113940463⟩⟩, ⟨⟨false, 1148669006078894780⟩, ⟨false, 1148669006078898863⟩⟩, ⟨⟨false, 1152415274971513604⟩, ⟨false, 1152415274971517819⟩⟩, ⟨⟨false, 1152893522064188348⟩, ⟨false, 1152893522064192587⟩⟩, ⟨⟨false, 1152921504606844849⟩, ⟨false, 1152921504606849089⟩⟩] }

private theorem pc_b0_p41_7_eq :
    pc_b0_p41_7 = buildProbSlabCache spec_b0_p41.n ⟨82, 200⟩ ⟨83, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p41_8 : ProbSlabCache :=
  { n := 12, pL := ⟨83, 200⟩, pU := ⟨84, 200⟩,
    massTbl := [(⟨false, 1670843073353296⟩, ⟨false, 1852124313113466⟩), (⟨false, 14519050154656224⟩, ⟨false, 15766801844965920⟩), (⟨false, 57825872167682520⟩, ⟨false, 61517478993392664⟩), (⟨false, 139579691439233760⟩, ⟨false, 145468682519988520⟩), (⟨false, 227418635189786040⟩, ⟨false, 232190397099212310⟩), (⟨false, 263491935944027472⟩, ⟨false, 263564109606239640⟩), (⟨false, 218119999402250484⟩, ⟨false, 222605256228576144⟩), (⟨false, 132629743226277000⟩, ⟨false, 138168779728081608⟩), (⟨false, 58804854101393895⟩, ⟨false, 62533283928657795⟩), (⟨false, 18540561786954240⟩, ⟨false, 20125654597728900⟩), (⟨false, 3945811867479966⟩, ⟨false, 4372124964334248⟩), (⟨false, 508939215230508⟩, ⟨false, 575640277435860⟩), (⟨false, 30086862438841⟩, ⟨false, 34736913293543⟩)],
    cumHiTbl := [⟨false, 1852124313113466⟩, ⟨false, 17618926158079386⟩, ⟨false, 79136405151472050⟩, ⟨false, 224605087671460570⟩, ⟨false, 456795484770672880⟩, ⟨false, 720341508144821560⟩, ⟨false, 938461507547072968⟩, ⟨false, 1071091250773350760⟩, ⟨false, 1129896104874745150⟩, ⟨false, 1148436666661699610⟩, ⟨false, 1152382478529179642⟩, ⟨false, 1152891417744410174⟩, ⟨false, 1152921504606849016⟩],
    cdfMidTbl := [⟨⟨false, 1759344534631995⟩, ⟨false, 1759344534631997⟩⟩, ⟨⟨false, 16891217699449671⟩, ⟨false, 16891217699449685⟩⟩, ⟨⟨false, 76541970926424075⟩, ⟨false, 76541970926424155⟩⟩, ⟨⟨false, 219055215402886495⟩, ⟨false, 219055215402886795⟩⟩, ⟨⟨false, 448880758802159800⟩, ⟨false, 448880758802160595⟩⟩, ⟨⟨false, 712440351919266592⟩, ⟨false, 712440351919268179⟩⟩, ⟨⟨false, 932827450884858304⟩, ⟨false, 932827450884860815⟩⟩, ⟨⟨false, 1068221609783400760⟩, ⟨false, 1068221609783404063⟩⟩, ⟨⟨false, 1128872963152651030⟩, ⟨false, 1128872963152655323⟩⟩, ⟨⟨false, 1148193470568320710⟩, ⟨false, 1148193470568325223⟩⟩, ⟨⟨false, 1152347794265853070⟩, ⟨false, 1152347794265857715⟩⟩, ⟨⟨false, 1152889169261941954⟩, ⟨false, 1152889169261946611⟩⟩, ⟨⟨false, 1152921504606844259⟩, ⟨false, 1152921504606848917⟩⟩] }

private theorem pc_b0_p41_8_eq :
    pc_b0_p41_8 = buildProbSlabCache spec_b0_p41.n ⟨83, 200⟩ ⟨84, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p41_9 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2581629], [0, 0, 0, 3480986], [0, 0, 0, 4501140], [0, 0, 0, 5521294], [0, 0, 0, 6541448]⟩) (.active ⟨[0, 0, 0, 652377], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4594936], [0, 0, 0, 5105013], [0, 0, 0, 5615090], [0, 0, 0, 6125167], [0, 0, 0, 6635244]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)) .leafJointInward))

private theorem ok_b0_p41_9 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_7 spec_b0_p41 4
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_10 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 6, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))))))

private theorem ok_b0_p41_10 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 4
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_11 : SlimCountTreeJ := .split 0 t_b0_p41_9 t_b0_p41_10

private theorem ok_b0_p41_11 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_11 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p41_7_eq pc_b0_p41_8_eq ok_b0_p41_9 ok_b0_p41_10

private def t_b0_p41_12 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 3722170], [0, 0, 0, 4312903], [0, 0, 0, 4903637], [0, 0, 0, 5494370], [0, 0, 0, 6085104]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)))

private theorem ok_b0_p41_12 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_13 : SlimCountTreeJ := .split 3 t_b0_p41_11 t_b0_p41_12

private theorem ok_b0_p41_13 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_11 ok_b0_p41_12

private def t_b0_p41_14 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 3 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3781491], [0, 0, 0, 4036529], [0, 0, 0, 4291568], [0, 0, 0, 4546606], [0, 0, 0, 4801645]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3557972], [0, 0, 0, 3945036], [0, 0, 0, 4332100], [0, 0, 0, 4719164], [0, 0, 0, 5106228]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) .leafJointInward) (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6217794], [0, 0, 0, 6343764], [0, 0, 0, 6469735], [0, 0, 0, 6595706], [0, 0, 0, 6721676]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4787726], [0, 0, 0, 4883317], [0, 0, 0, 4978908], [0, 0, 0, 5074499], [0, 0, 0, 5170090]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))))))

private theorem ok_b0_p41_14 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_15 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 3868401], [0, 0, 0, 4466396], [0, 0, 0, 5064391], [0, 0, 0, 5662387], [0, 0, 0, 6260382]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 3820150], [0, 0, 0, 4410883], [0, 0, 0, 5001617], [0, 0, 0, 5592350], [0, 0, 0, 6183084]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))

private theorem ok_b0_p41_15 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_16 : SlimCountTreeJ := .split 3 t_b0_p41_14 t_b0_p41_15

private theorem ok_b0_p41_16 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_14 ok_b0_p41_15

private def t_b0_p41_17 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p41_17 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_18 : SlimCountTreeJ := .split 2 t_b0_p41_16 t_b0_p41_17

private theorem ok_b0_p41_18 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_16 ok_b0_p41_17

private def t_b0_p41_19 : SlimCountTreeJ := .split 1 t_b0_p41_13 t_b0_p41_18

private theorem ok_b0_p41_19 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_13 ok_b0_p41_18

private def t_b0_p41_20 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩))) (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [6], 4, true⟩)) .leafJointInward))) .leafJointInward))

private theorem ok_b0_p41_20 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_21 : SlimCountTreeJ := .split 3 t_b0_p41_19 t_b0_p41_20

private theorem ok_b0_p41_21 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_19 ok_b0_p41_20

private def t_b0_p41_22 : SlimCountTreeJ := .split 1 t_b0_p41_6 t_b0_p41_21

private theorem ok_b0_p41_22 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_6 ok_b0_p41_21

private def t_b0_p41_23 : SlimCountTreeJ := .split 3 t_b0_p41_5 t_b0_p41_22

private theorem ok_b0_p41_23 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_5 ok_b0_p41_22

private def t_b0_p41_24 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p41_24 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 1000000⟩, lamU := ⟨364026, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_25 : SlimCountTreeJ := .split 1 t_b0_p41_23 t_b0_p41_24

private theorem ok_b0_p41_25 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      spec_b0_p41.rootBoxShift t_b0_p41_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 1000000⟩, lamU := ⟨364026, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_23 ok_b0_p41_24

private def t_b0_p41_26 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_b0_p41_26 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_27 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_b0_p41_27 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨182013, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_27 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_28 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 10319843], [0, 0, 0, 9641337], [0, 0, 0, 8962831], [0, 0, 0, 8284326], [0, 0, 0, 7605820]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 19320612], [0, 0, 0, 17336831], [0, 0, 0, 15353049], [0, 0, 0, 13369268], [0, 0, 0, 11385487]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 19325980], [0, 0, 0, 17352861], [0, 0, 0, 15379742], [0, 0, 0, 13406624], [0, 0, 0, 11433505]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)))))

private theorem ok_b0_p41_28 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_7 spec_b0_p41 5
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨182013, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_29 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 137700352192882291⟩), (false, ⟨false, 127864612750533556⟩), (false, ⟨false, 122946743029359188⟩), (false, ⟨false, 120487808168772004⟩), (false, ⟨false, 119258340738478412⟩), (false, ⟨false, 119181499024085062⟩), (false, ⟨false, 119143078166888387⟩), (true, ⟨false, 137700352192882291⟩), (true, ⟨false, 127864612750533556⟩), (true, ⟨false, 122946743029359188⟩), (true, ⟨false, 120487808168772004⟩), (true, ⟨false, 119258340738478412⟩), (true, ⟨false, 119181499024085062⟩), (true, ⟨false, 119143078166888387⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 28519520], [0, 0, 0, 26535739], [0, 0, 0, 24551958], [0, 0, 0, 22568176], [0, 0, 0, 20584395]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 133110338434661585⟩), (false, ⟨false, 123602457117900043⟩), (false, ⟨false, 121225486788709657⟩), (false, ⟨false, 120037001624114464⟩), (false, ⟨false, 119962721301327264⟩), (false, ⟨false, 119925581139933664⟩), (true, ⟨false, 133110338434661585⟩), (true, ⟨false, 123602457117900043⟩), (true, ⟨false, 121225486788709657⟩), (true, ⟨false, 120037001624114464⟩), (true, ⟨false, 119962721301327264⟩), (true, ⟨false, 119925581139933664⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 19510113], [0, 0, 0, 18155164], [0, 0, 0, 16800214], [0, 0, 0, 15445265], [0, 0, 0, 14090316]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 19536111], [0, 0, 0, 17562992], [0, 0, 0, 15589874], [0, 0, 0, 13616755], [0, 0, 0, 11643636]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)))))

private theorem ok_b0_p41_29 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_7 spec_b0_p41 5
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨182013, 8000000⟩, lamU := ⟨364026, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_30 : SlimCountTreeJ := .split 1 t_b0_p41_28 t_b0_p41_29

private theorem ok_b0_p41_30 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_7 spec_b0_p41 5
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨182013, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨182013, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨182013, 8000000⟩, lamU := ⟨364026, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_28 ok_b0_p41_29

private def t_b0_p41_31 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_b0_p41_31 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 5
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨182013, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_31 = true := by
  prawitz_kernel_rfl

private def pc_b0_p41_32 : ProbSlabCache :=
  { n := 12, pL := ⟨166, 400⟩, pU := ⟨167, 400⟩,
    massTbl := [(⟨false, 1759344534631995⟩, ⟨false, 1852124313113466⟩), (⟨false, 15131873164817676⟩, ⟨false, 15766801844965920⟩), (⟨false, 59650753226974404⟩, ⟨false, 61517478993392664⟩), (⟨false, 142513244476462420⟩, ⟨false, 145468682519988520⟩), (⟨false, 229825543399273305⟩, ⟨false, 232190397099212310⟩), (⟨false, 263546023374147888⟩, ⟨false, 263564109606239640⟩), (⟨false, 218119999402250484⟩, ⟨false, 220387098965592636⟩), (⟨false, 132629743226277000⟩, ⟨false, 135394158898543248⟩), (⟨false, 58804854101393895⟩, ⟨false, 60651353369251260⟩), (⟨false, 18540561786954240⟩, ⟨false, 19320507415669900⟩), (⟨false, 3945811867479966⟩, ⟨false, 4154323697532492⟩), (⟨false, 508939215230508⟩, ⟨false, 541374996088896⟩), (⟨false, 30086862438841⟩, ⟨false, 32335344902306⟩)],
    cumHiTbl := [⟨false, 1852124313113466⟩, ⟨false, 17618926158079386⟩, ⟨false, 79136405151472050⟩, ⟨false, 224605087671460570⟩, ⟨false, 456795484770672880⟩, ⟨false, 720341508144821560⟩, ⟨false, 938461507547072968⟩, ⟨false, 1071091250773350760⟩, ⟨false, 1129896104874745150⟩, ⟨false, 1148436666661699610⟩, ⟨false, 1152382478529179642⟩, ⟨false, 1152891417744410174⟩, ⟨false, 1152921504606849016⟩],
    cdfMidTbl := [⟨⟨false, 1805188103278317⟩, ⟨false, 1805188103278318⟩⟩, ⟨⟨false, 17251722708631965⟩, ⟨false, 17251722708631978⟩⟩, ⟨⟨false, 77830583800077783⟩, ⟨false, 77830583800077862⟩⟩, ⟨⟨false, 221818883182315203⟩, ⟨false, 221818883182315502⟩⟩, ⟨⟨false, 452832230745786918⟩, ⟨false, 452832230745787712⟩⟩, ⟨⟨false, 716395210578372846⟩, ⟨false, 716395210578374432⟩⟩, ⟨⟨false, 935654777312761950⟩, ⟨false, 935654777312764460⟩⟩, ⟨⟨false, 1069665365974526358⟩, ⟨false, 1069665365974529660⟩⟩, ⟨⟨false, 1129389035707352193⟩, ⟨false, 1129389035707355990⟩⟩, ⟨⟨false, 1148316451382851513⟩, ⟨false, 1148316451382855750⟩⟩, ⟨⟨false, 1152365378205083629⟩, ⟨false, 1152365378205087932⟩⟩, ⟨⟨false, 1152890312069908729⟩, ⟨false, 1152890312069913056⟩⟩, ⟨⟨false, 1152921504606844268⟩, ⟨false, 1152921504606848596⟩⟩] }

private theorem pc_b0_p41_32_eq :
    pc_b0_p41_32 = buildProbSlabCache spec_b0_p41.n ⟨166, 400⟩ ⟨167, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p41_33 : ProbSlabCache :=
  { n := 12, pL := ⟨167, 400⟩, pU := ⟨168, 400⟩,
    massTbl := [(⟨false, 1670843073353296⟩, ⟨false, 1759344534631997⟩), (⟨false, 14519050154656224⟩, ⟨false, 15131873164817688⟩), (⟨false, 57825872167682520⟩, ⟨false, 59650753226974470⟩), (⟨false, 139579691439233760⟩, ⟨false, 142513244476462640⟩), (⟨false, 227418635189786040⟩, ⟨false, 229825543399273800⟩), (⟨false, 263491935944027472⟩, ⟨false, 263559593117107584⟩), (⟨false, 220387098965591712⟩, ⟨false, 222605256228576144⟩), (⟨false, 135394158898542456⟩, ⟨false, 138168779728081608⟩), (⟨false, 60651353369250270⟩, ⟨false, 62533283928657795⟩), (⟨false, 19320507415669680⟩, ⟨false, 20125654597728900⟩), (⟨false, 4154323697532360⟩, ⟨false, 4372124964334248⟩), (⟨false, 541374996088884⟩, ⟨false, 575640277435860⟩), (⟨false, 32335344902305⟩, ⟨false, 34736913293543⟩)],
    cumHiTbl := [⟨false, 1759344534631997⟩, ⟨false, 16891217699449685⟩, ⟨false, 76541970926424155⟩, ⟨false, 219055215402886795⟩, ⟨false, 448880758802160595⟩, ⟨false, 712440351919268179⟩, ⟨false, 932827450884860815⟩, ⟨false, 1068221609783404063⟩, ⟨false, 1128872963152655323⟩, ⟨false, 1148193470568325223⟩, ⟨false, 1152347794265857715⟩, ⟨false, 1152889169261946611⟩, ⟨false, 1152921504606848917⟩],
    cdfMidTbl := [⟨⟨false, 1714570434475502⟩, ⟨false, 1714570434475503⟩⟩, ⟨⟨false, 16537308384134678⟩, ⟨false, 16537308384134691⟩⟩, ⟨⟨false, 75270415206171314⟩, ⟨false, 75270415206171393⟩⟩, ⟨⟨false, 216314076750130114⟩, ⟨false, 216314076750130413⟩⟩, ⟨⟨false, 444941302317353674⟩, ⟨false, 444941302317354468⟩⟩, ⟨⟨false, 708477201035701666⟩, ⟨false, 708477201035703252⟩⟩, ⟨⟨false, 929979596195030026⟩, ⟨false, 929979596195032536⟩⟩, ⟨⟨false, 1066759877076827194⟩, ⟨false, 1066759877076830496⟩⟩, ⟨⟨false, 1128347772366345814⟩, ⟨false, 1128347772366349611⟩⟩, ⟨⟨false, 1148067671933360054⟩, ⟨false, 1148067671933364071⟩⟩, ⟨⟨false, 1152329714743005092⟩, ⟨false, 1152329714743009175⟩⟩, ⟨⟨false, 1152887988190211768⟩, ⟨false, 1152887988190215863⟩⟩, ⟨⟨false, 1152921504606845144⟩, ⟨false, 1152921504606849240⟩⟩] }

private theorem pc_b0_p41_33_eq :
    pc_b0_p41_33 = buildProbSlabCache spec_b0_p41.n ⟨167, 400⟩ ⟨168, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p41_34 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15160591], [0, 0, 0, 14178128], [0, 0, 0, 13195665], [0, 0, 0, 12213202], [0, 0, 0, 11230739]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15136483], [0, 0, 0, 14156915], [0, 0, 0, 13177348], [0, 0, 0, 12197780], [0, 0, 0, 11218212]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 121963170815231141⟩), (false, ⟨false, 119422271423247158⟩), (false, ⟨false, 118787046575251162⟩), (false, ⟨false, 118628240363252163⟩), (false, ⟨false, 118548837257252663⟩), (false, ⟨false, 118509135704252913⟩), (true, ⟨false, 121963170815231141⟩), (true, ⟨false, 119422271423247158⟩), (true, ⟨false, 118787046575251162⟩), (true, ⟨false, 118628240363252163⟩), (true, ⟨false, 118548837257252663⟩), (true, ⟨false, 118509135704252913⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 20502565], [0, 0, 0, 19520102], [0, 0, 0, 18537639], [0, 0, 0, 17555176], [0, 0, 0, 16572713]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 121963170815231141⟩), (false, ⟨false, 119422271423247158⟩), (false, ⟨false, 118787046575251162⟩), (false, ⟨false, 118628240363252163⟩), (false, ⟨false, 118588538810252413⟩), (true, ⟨false, 121963170815231141⟩), (true, ⟨false, 119422271423247158⟩), (true, ⟨false, 118787046575251162⟩), (true, ⟨false, 118628240363252163⟩), (true, ⟨false, 118588538810252413⟩)], [(false, ⟨false, 118559586530269441⟩), (true, ⟨false, 118559586530269441⟩)], (.normalized 10 (.active ⟨[0, 0, 0, 20494429], [0, 0, 0, 19514861], [0, 0, 0, 18535294], [0, 0, 0, 17555726], [0, 0, 0, 16576158]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15400587], [0, 0, 0, 14419599], [0, 0, 0, 13438611], [0, 0, 0, 12457623], [0, 0, 0, 11476635]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p41_34 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_32 spec_b0_p41 5
      { pL := ⟨166, 400⟩, pU := ⟨167, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨182013, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_34 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_35 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15143188], [0, 0, 0, 14166637], [0, 0, 0, 13190085], [0, 0, 0, 12213534], [0, 0, 0, 11236983]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [10], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15411645], [0, 0, 0, 14436714], [0, 0, 0, 13461783], [0, 0, 0, 12486852], [0, 0, 0, 11511921]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p41_35 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_33 spec_b0_p41 5
      { pL := ⟨167, 400⟩, pU := ⟨168, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨182013, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_36 : SlimCountTreeJ := .split 0 t_b0_p41_34 t_b0_p41_35

private theorem ok_b0_p41_36 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 5
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨182013, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_36 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨166, 400⟩, pU := ⟨167, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨182013, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨167, 400⟩, pU := ⟨168, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨182013, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p41_32_eq pc_b0_p41_33_eq ok_b0_p41_34 ok_b0_p41_35

private def t_b0_p41_37 : SlimCountTreeJ := .split 3 t_b0_p41_31 t_b0_p41_36

private theorem ok_b0_p41_37 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 5
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨182013, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨182013, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨182013, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_31 ok_b0_p41_36

private def t_b0_p41_38 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 19533427], [0, 0, 0, 17571451], [0, 0, 0, 15609475], [0, 0, 0, 13647499], [0, 0, 0, 11685524]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 19742188], [0, 0, 0, 17780212], [0, 0, 0, 15818236], [0, 0, 0, 13856260], [0, 0, 0, 11894285]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 19518914], [0, 0, 0, 17569052], [0, 0, 0, 15619190], [0, 0, 0, 13669327], [0, 0, 0, 11719465]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 19726333], [0, 0, 0, 17776470], [0, 0, 0, 15826608], [0, 0, 0, 13876745], [0, 0, 0, 11926883]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p41_38 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 5
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨182013, 8000000⟩, lamU := ⟨364026, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_39 : SlimCountTreeJ := .split 1 t_b0_p41_37 t_b0_p41_38

private theorem ok_b0_p41_39 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 5
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨182013, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨182013, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨182013, 8000000⟩, lamU := ⟨364026, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_37 ok_b0_p41_38

private def t_b0_p41_40 : SlimCountTreeJ := .split 0 t_b0_p41_30 t_b0_p41_39

private theorem ok_b0_p41_40 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨182013, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_40 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨182013, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨182013, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p41_7_eq pc_b0_p41_8_eq ok_b0_p41_30 ok_b0_p41_39

private def t_b0_p41_41 : SlimCountTreeJ := .split 3 t_b0_p41_27 t_b0_p41_40

private theorem ok_b0_p41_41 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨182013, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨182013, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨182013, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_27 ok_b0_p41_40

private def t_b0_p41_42 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102339196635175662⟩), (false, ⟨false, 98075063442043342⟩), (false, ⟨false, 95942996845477182⟩), (false, ⟨false, 94876963547194102⟩), (false, ⟨false, 94743709384908717⟩), (false, ⟨false, 94710395844337370⟩), (true, ⟨false, 112767305513731021⟩), (true, ⟨false, 110635238917164861⟩), (true, ⟨false, 109569205618881781⟩), (true, ⟨false, 109036188969740241⟩), (true, ⟨false, 109002875429168894⟩)], [], .fast⟩, [], [8], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))))))

private theorem ok_b0_p41_42 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_7 spec_b0_p41 5
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨364026, 8000000⟩, lamU := ⟨546039, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_42 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_43 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 25068029], [0, 0, 0, 23717186], [0, 0, 0, 22366342], [0, 0, 0, 21015499], [0, 0, 0, 19664655]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17479846], [0, 0, 0, 16523161], [0, 0, 0, 15566476], [0, 0, 0, 14609792], [0, 0, 0, 13653107]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17581450], [0, 0, 0, 16624765], [0, 0, 0, 15668081], [0, 0, 0, 14711396], [0, 0, 0, 13754711]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17438422], [0, 0, 0, 16486880], [0, 0, 0, 15535337], [0, 0, 0, 14583794], [0, 0, 0, 13632252]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17539453], [0, 0, 0, 16587910], [0, 0, 0, 15636368], [0, 0, 0, 14684825], [0, 0, 0, 13733283]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))))

private theorem ok_b0_p41_43 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_7 spec_b0_p41 5
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨546039, 8000000⟩, lamU := ⟨728052, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_44 : SlimCountTreeJ := .split 1 t_b0_p41_42 t_b0_p41_43

private theorem ok_b0_p41_44 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_7 spec_b0_p41 5
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨182013, 4000000⟩, lamU := ⟨364026, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨364026, 8000000⟩, lamU := ⟨546039, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨546039, 8000000⟩, lamU := ⟨728052, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_42 ok_b0_p41_43

private def t_b0_p41_45 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 35977802], [0, 0, 0, 34015826], [0, 0, 0, 32053850], [0, 0, 0, 30091875], [0, 0, 0, 28129899]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 35864016], [0, 0, 0, 33914153], [0, 0, 0, 31964291], [0, 0, 0, 30014428], [0, 0, 0, 28064566]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩))))))

private theorem ok_b0_p41_45 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 5
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨364026, 8000000⟩, lamU := ⟨546039, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_46 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 24938677], [0, 0, 0, 23602907], [0, 0, 0, 22267138], [0, 0, 0, 20931368], [0, 0, 0, 19595598]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17391746], [0, 0, 0, 16445577], [0, 0, 0, 15499408], [0, 0, 0, 14553239], [0, 0, 0, 13607070]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12699760], [0, 0, 0, 12012817], [0, 0, 0, 11325875], [0, 0, 0, 10638933], [0, 0, 0, 9951990]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12585952], [0, 0, 0, 11903251], [0, 0, 0, 11220550], [0, 0, 0, 10537849], [0, 0, 0, 9855148]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12658401], [0, 0, 0, 11975700], [0, 0, 0, 11292999], [0, 0, 0, 10610298], [0, 0, 0, 9927597]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))))

private theorem ok_b0_p41_46 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 5
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨546039, 8000000⟩, lamU := ⟨728052, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_46 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_47 : SlimCountTreeJ := .split 1 t_b0_p41_45 t_b0_p41_46

private theorem ok_b0_p41_47 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 5
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨182013, 4000000⟩, lamU := ⟨364026, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨364026, 8000000⟩, lamU := ⟨546039, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨546039, 8000000⟩, lamU := ⟨728052, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_45 ok_b0_p41_46

private def t_b0_p41_48 : SlimCountTreeJ := .split 0 t_b0_p41_44 t_b0_p41_47

private theorem ok_b0_p41_48 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 4000000⟩, lamU := ⟨364026, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_48 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨182013, 4000000⟩, lamU := ⟨364026, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨182013, 4000000⟩, lamU := ⟨364026, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p41_7_eq pc_b0_p41_8_eq ok_b0_p41_44 ok_b0_p41_47

private def t_b0_p41_49 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13481796], [0, 0, 0, 12525111], [0, 0, 0, 11568426], [0, 0, 0, 10611741], [0, 0, 0, 9655057]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102438766175078688⟩), (false, ⟨false, 98170484251117076⟩), (false, ⟨false, 96036343289136270⟩), (false, ⟨false, 95502808048641068⟩), (false, ⟨false, 95236040428393467⟩), (false, ⟨false, 95102656618269667⟩), (true, ⟨false, 112734115667096679⟩), (true, ⟨false, 110599974705115873⟩), (true, ⟨false, 109532904224125470⟩), (true, ⟨false, 109266136603877869⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13958596], [0, 0, 0, 13007054], [0, 0, 0, 12055511], [0, 0, 0, 11103969], [0, 0, 0, 10152426]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9655057], [0, 0, 0, 8698372], [0, 0, 0, 7741687], [0, 0, 0, 6785003], [0, 0, 0, 5828318]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 128520324676440879⟩), (false, ⟨false, 123930313080853704⟩), (false, ⟨false, 122782810181956910⟩), (false, ⟨false, 122209058732508513⟩), (false, ⟨false, 121922183007784315⟩), (false, ⟨false, 121778745145422216⟩), (false, ⟨false, 121707026214241166⟩), (false, ⟨false, 121671166748650641⟩), (true, ⟨false, 128520324676440879⟩), (true, ⟨false, 123930313080853704⟩), (true, ⟨false, 122782810181956910⟩), (true, ⟨false, 122209058732508513⟩), (true, ⟨false, 121922183007784315⟩), (true, ⟨false, 121778745145422216⟩), (true, ⟨false, 121707026214241166⟩), (true, ⟨false, 121671166748650641⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 9988614], [0, 0, 0, 9037071], [0, 0, 0, 8085529], [0, 0, 0, 7133986], [0, 0, 0, 6182443]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13696221], [0, 0, 0, 11788650], [0, 0, 0, 9881079], [0, 0, 0, 7973507], [0, 0, 0, 6065936]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p41_49 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_7 spec_b0_p41 5
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨182013, 4000000⟩, lamU := ⟨364026, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_49 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_50 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102536024146122093⟩), (false, ⟨false, 98263689806700339⟩), (false, ⟨false, 96127522636989462⟩), (false, ⟨false, 95593480844561742⟩), (false, ⟨false, 95459970396454812⟩), (false, ⟨false, 95426592784428079⟩), (true, ⟨false, 112701696343415545⟩), (true, ⟨false, 110565529173704668⟩), (true, ⟨false, 109497445588849229⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13928561], [0, 0, 0, 12982392], [0, 0, 0, 12036223], [0, 0, 0, 11090054], [0, 0, 0, 10143885]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 6, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9907471], [0, 0, 0, 8537981], [0, 0, 0, 7168491], [0, 0, 0, 5799001], [0, 0, 0, 4429511]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p41_50 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 5
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨182013, 4000000⟩, lamU := ⟨364026, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_50 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_51 : SlimCountTreeJ := .split 0 t_b0_p41_49 t_b0_p41_50

private theorem ok_b0_p41_51 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 4000000⟩, lamU := ⟨364026, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_51 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨182013, 4000000⟩, lamU := ⟨364026, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨182013, 4000000⟩, lamU := ⟨364026, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p41_7_eq pc_b0_p41_8_eq ok_b0_p41_49 ok_b0_p41_50

private def t_b0_p41_52 : SlimCountTreeJ := .split 3 t_b0_p41_48 t_b0_p41_51

private theorem ok_b0_p41_52 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 4000000⟩, lamU := ⟨364026, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 4000000⟩, lamU := ⟨364026, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 4000000⟩, lamU := ⟨364026, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_48 ok_b0_p41_51

private def t_b0_p41_53 : SlimCountTreeJ := .split 1 t_b0_p41_41 t_b0_p41_52

private theorem ok_b0_p41_53 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_53 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨182013, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 4000000⟩, lamU := ⟨364026, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_41 ok_b0_p41_52

private def t_b0_p41_54 : SlimCountTreeJ := .split 3 t_b0_p41_26 t_b0_p41_53

private theorem ok_b0_p41_54 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_54 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_26 ok_b0_p41_53

private def t_b0_p41_55 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))

private theorem ok_b0_p41_55 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_55 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_56 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))))) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward))

private theorem ok_b0_p41_56 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_7 spec_b0_p41 5
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_56 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_57 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))))) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward))

private theorem ok_b0_p41_57 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 5
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_57 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_58 : SlimCountTreeJ := .split 0 t_b0_p41_56 t_b0_p41_57

private theorem ok_b0_p41_58 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_58 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p41_7_eq pc_b0_p41_8_eq ok_b0_p41_56 ok_b0_p41_57

private def t_b0_p41_59 : SlimCountTreeJ := .split 3 t_b0_p41_55 t_b0_p41_58

private theorem ok_b0_p41_59 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_55 ok_b0_p41_58

private def t_b0_p41_60 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward))

private theorem ok_b0_p41_60 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_60 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_61 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 5, true⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18963091], [0, 0, 0, 18278346], [0, 0, 0, 17593601], [0, 0, 0, 16908856], [0, 0, 0, 16224111]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) .leafJointInward))

private theorem ok_b0_p41_61 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_61 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_62 : SlimCountTreeJ := .split 3 t_b0_p41_60 t_b0_p41_61

private theorem ok_b0_p41_62 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_62 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_60 ok_b0_p41_61

private def t_b0_p41_63 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p41_63 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_63 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_64 : SlimCountTreeJ := .split 2 t_b0_p41_62 t_b0_p41_63

private theorem ok_b0_p41_64 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_64 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_62 ok_b0_p41_63

private def t_b0_p41_65 : SlimCountTreeJ := .split 1 t_b0_p41_59 t_b0_p41_64

private theorem ok_b0_p41_65 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_65 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_59 ok_b0_p41_64

private def t_b0_p41_66 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21791952], [0, 0, 0, 20835268], [0, 0, 0, 19878583], [0, 0, 0, 18921898], [0, 0, 0, 17965213]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21729488], [0, 0, 0, 20777946], [0, 0, 0, 19826403], [0, 0, 0, 18874861], [0, 0, 0, 17923318]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17962909], [0, 0, 0, 17009123], [0, 0, 0, 16055337], [0, 0, 0, 15101552], [0, 0, 0, 14147766]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))

private theorem ok_b0_p41_66 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_7 spec_b0_p41 5
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨728052, 8000000⟩, lamU := ⟨910065, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_66 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_67 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16012446], [0, 0, 0, 15317869], [0, 0, 0, 14623292], [0, 0, 0, 13928715], [0, 0, 0, 13234138]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15966411], [0, 0, 0, 15275567], [0, 0, 0, 14584724], [0, 0, 0, 13893880], [0, 0, 0, 13203036]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))))

private theorem ok_b0_p41_67 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_7 spec_b0_p41 5
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨910065, 8000000⟩, lamU := ⟨1092078, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_67 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_68 : SlimCountTreeJ := .split 1 t_b0_p41_66 t_b0_p41_67

private theorem ok_b0_p41_68 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_7 spec_b0_p41 5
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_68 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨728052, 8000000⟩, lamU := ⟨910065, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨910065, 8000000⟩, lamU := ⟨1092078, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_66 ok_b0_p41_67

private def t_b0_p41_69 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 81390950744592118⟩), (false, ⟨false, 69397355535254459⟩), (false, ⟨false, 63400557930585629⟩), (false, ⟨false, 60402159128251214⟩), (false, ⟨false, 60027359277959412⟩), (false, ⟨false, 59839959352813511⟩), (false, ⟨false, 59746259390240560⟩), (true, ⟨false, 92480881113967721⟩), (true, ⟨false, 80487285904630062⟩), (true, ⟨false, 74490488299961232⟩), (true, ⟨false, 72991288898794024⟩), (true, ⟨false, 72241689198210420⟩), (true, ⟨false, 72054289273064519⟩), (true, ⟨false, 72030864282421281⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16158949], [0, 0, 0, 15464372], [0, 0, 0, 14769795], [0, 0, 0, 14075218], [0, 0, 0, 13380641]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 81606010967951376⟩), (false, ⟨false, 69590575285540347⟩), (false, ⟨false, 63582857444334832⟩), (false, ⟨false, 60578998523732075⟩), (false, ⟨false, 60391257341194402⟩), (false, ⟨false, 60297386749925566⟩), (false, ⟨false, 60250451454291148⟩), (true, ⟨false, 92353182782901944⟩), (true, ⟨false, 80337747100490915⟩), (true, ⟨false, 74330029259285400⟩), (true, ⟨false, 72828099798984021⟩), (true, ⟨false, 72452617433908676⟩), (true, ⟨false, 72264876251371004⟩), (true, ⟨false, 72241408603553795⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16108156], [0, 0, 0, 15417312], [0, 0, 0, 14726468], [0, 0, 0, 14035625], [0, 0, 0, 13344781]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71629948491416661⟩), (false, ⟨false, 59691623742847217⟩), (false, ⟨false, 53722461368562495⟩), (false, ⟨false, 50737880181420134⟩), (false, ⟨false, 49245589587848954⟩), (false, ⟨false, 49059053263652556⟩), (false, ⟨false, 48965785101554357⟩), (false, ⟨false, 48942468061029807⟩), (true, ⟨false, 102020801524070317⟩), (true, ⟨false, 90082476775500873⟩), (true, ⟨false, 87097895588358512⟩), (true, ⟨false, 86351750291572921⟩), (true, ⟨false, 85978677643180126⟩), (true, ⟨false, 85932043562131026⟩)], [], .fast⟩, [], [6], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17840023], [0, 0, 0, 16883338], [0, 0, 0, 15926653], [0, 0, 0, 14969968], [0, 0, 0, 14013284]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17797691], [0, 0, 0, 16846148], [0, 0, 0, 15894605], [0, 0, 0, 14943063], [0, 0, 0, 13991520]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12830360], [0, 0, 0, 12139516], [0, 0, 0, 11448672], [0, 0, 0, 10757829], [0, 0, 0, 10066985]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))))) .leafJointInward)

private theorem ok_b0_p41_69 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_7 spec_b0_p41 5
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_69 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_70 : SlimCountTreeJ := .split 2 t_b0_p41_68 t_b0_p41_69

private theorem ok_b0_p41_70 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_7 spec_b0_p41 5
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_70 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_68 ok_b0_p41_69

private def t_b0_p41_71 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21660749], [0, 0, 0, 20714580], [0, 0, 0, 19768411], [0, 0, 0, 18822243], [0, 0, 0, 17876074]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21580275], [0, 0, 0, 20639948], [0, 0, 0, 19699620], [0, 0, 0, 18759293], [0, 0, 0, 17818966]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 99214656860606153⟩), (false, ⟨false, 99110427195916297⟩), (false, ⟨false, 99084369779743833⟩), (true, ⟨false, 80048382481809152⟩), (true, ⟨false, 73377683941658389⟩), (true, ⟨false, 72543846624139543⟩), (true, ⟨false, 72335387294759831⟩), (true, ⟨false, 72231157630069975⟩), (true, ⟨false, 72205100213897511⟩)], [(false, ⟨false, 99064858525983836⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 18321516], [0, 0, 0, 17378374], [0, 0, 0, 16435231], [0, 0, 0, 15492089], [0, 0, 0, 14548946]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))

private theorem ok_b0_p41_71 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 5
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨728052, 8000000⟩, lamU := ⟨910065, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_71 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_72 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15915779], [0, 0, 0, 15228836], [0, 0, 0, 14541894], [0, 0, 0, 13854952], [0, 0, 0, 13168009]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63590534810323975⟩), (false, ⟨false, 61117955934604018⟩), (false, ⟨false, 60499811215674028⟩), (false, ⟨false, 60190738856209033⟩), (false, ⟨false, 60036202676476536⟩), (false, ⟨false, 59958934586610287⟩), (false, ⟨false, 59939617564143725⟩), (true, ⟨false, 51815456192095042⟩), (true, ⟨false, 46870298440655128⟩), (true, ⟨false, 45634009002795149⟩), (true, ⟨false, 45324936643330154⟩), (true, ⟨false, 45170400463597657⟩), (true, ⟨false, 45093132373731408⟩), (true, ⟨false, 45073815351264846⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 22444444], [0, 0, 0, 21504117], [0, 0, 0, 20563790], [0, 0, 0, 19623463], [0, 0, 0, 18683136]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18078898], [0, 0, 0, 17138571], [0, 0, 0, 16198244], [0, 0, 0, 15257917], [0, 0, 0, 14317590]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_b0_p41_72 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 5
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨910065, 8000000⟩, lamU := ⟨1092078, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_72 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_73 : SlimCountTreeJ := .split 1 t_b0_p41_71 t_b0_p41_72

private theorem ok_b0_p41_73 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 5
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_73 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨728052, 8000000⟩, lamU := ⟨910065, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨910065, 8000000⟩, lamU := ⟨1092078, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_71 ok_b0_p41_72

private def t_b0_p41_74 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21619342], [0, 0, 0, 20673173], [0, 0, 0, 19727005], [0, 0, 0, 18780836], [0, 0, 0, 17834667]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 71914346002715953⟩), (false, ⟨false, 59928621668929961⟩), (false, ⟨false, 53935759502036965⟩), (false, ⟨false, 50939328418590467⟩), (false, ⟨false, 50190220647728842⟩), (false, ⟨false, 49815666762298030⟩), (false, ⟨false, 49628389819582624⟩), (true, ⟨false, 101926002353637219⟩), (true, ⟨false, 89940278019851227⟩), (true, ⟨false, 86943846936404729⟩), (true, ⟨false, 86569293050973916⟩), (true, ⟨false, 86382016108258510⟩), (true, ⟨false, 86335196872579658⟩)], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21538126], [0, 0, 0, 20597799], [0, 0, 0, 19657472], [0, 0, 0, 18717145], [0, 0, 0, 17776818]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 72192265046845367⟩), (false, ⟨false, 60160220872371139⟩), (false, ⟨false, 54144198785134025⟩), (false, ⟨false, 51136187741515468⟩), (false, ⟨false, 50384184980610828⟩), (false, ⟨false, 50290184635497748⟩), (false, ⟨false, 50266684549219478⟩), (true, ⟨false, 101833362672260748⟩), (true, ⟨false, 89801318497786520⟩), (true, ⟨false, 86793307454167963⟩), (true, ⟨false, 86699307109054883⟩)], [(true, ⟨false, 86685376882130166⟩)], .fast⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17750031], [0, 0, 0, 16803862], [0, 0, 0, 15857693], [0, 0, 0, 14911524], [0, 0, 0, 13965355]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12795456], [0, 0, 0, 12108514], [0, 0, 0, 11421572], [0, 0, 0, 10734629], [0, 0, 0, 10047687]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17692562], [0, 0, 0, 16752235], [0, 0, 0, 15811908], [0, 0, 0, 14871581], [0, 0, 0, 13931254]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12753470], [0, 0, 0, 12070769], [0, 0, 0, 11388068], [0, 0, 0, 10705367], [0, 0, 0, 10022666]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))) .leafJointInward)

private theorem ok_b0_p41_74 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 5
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_74 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_75 : SlimCountTreeJ := .split 2 t_b0_p41_73 t_b0_p41_74

private theorem ok_b0_p41_75 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_8 spec_b0_p41 5
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_75 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_73 ok_b0_p41_74

private def t_b0_p41_76 : SlimCountTreeJ := .split 0 t_b0_p41_70 t_b0_p41_75

private theorem ok_b0_p41_76 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_76 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p41_7_eq pc_b0_p41_8_eq ok_b0_p41_70 ok_b0_p41_75

private def t_b0_p41_77 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14147766], [0, 0, 0, 12240195], [0, 0, 0, 10332623], [0, 0, 0, 8425052], [0, 0, 0, 6517480]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14409815], [0, 0, 0, 12502244], [0, 0, 0, 10594672], [0, 0, 0, 8687101], [0, 0, 0, 6779530]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10090716], [0, 0, 0, 8705771], [0, 0, 0, 7320827], [0, 0, 0, 5935882], [0, 0, 0, 4550938]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward)) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14097044], [0, 0, 0, 12210759], [0, 0, 0, 10324474], [0, 0, 0, 8438189], [0, 0, 0, 6551904]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14357120], [0, 0, 0, 12470835], [0, 0, 0, 10584550], [0, 0, 0, 8698265], [0, 0, 0, 6811980]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 7473824], [0, 0, 0, 6455655], [0, 0, 0, 5437485], [0, 0, 0, 4419315], [0, 0, 0, 3401146]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward)))

private theorem ok_b0_p41_77 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_77 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_78 : SlimCountTreeJ := .split 3 t_b0_p41_76 t_b0_p41_77

private theorem ok_b0_p41_78 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_78 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_76 ok_b0_p41_77

private def t_b0_p41_79 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)) .leafJointInward))

private theorem ok_b0_p41_79 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_79 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_80 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10651320], [0, 0, 0, 9266376], [0, 0, 0, 7881431], [0, 0, 0, 6496487], [0, 0, 0, 5111542]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10611624], [0, 0, 0, 9242134], [0, 0, 0, 7872644], [0, 0, 0, 6503154], [0, 0, 0, 5133664]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) .leafJointInward))

private theorem ok_b0_p41_80 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_80 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_81 : SlimCountTreeJ := .split 3 t_b0_p41_79 t_b0_p41_80

private theorem ok_b0_p41_81 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_81 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_79 ok_b0_p41_80

private def t_b0_p41_82 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p41_82 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_82 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_83 : SlimCountTreeJ := .split 2 t_b0_p41_81 t_b0_p41_82

private theorem ok_b0_p41_83 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_83 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_81 ok_b0_p41_82

private def t_b0_p41_84 : SlimCountTreeJ := .split 1 t_b0_p41_78 t_b0_p41_83

private theorem ok_b0_p41_84 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_84 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_78 ok_b0_p41_83

private def t_b0_p41_85 : SlimCountTreeJ := .split 3 t_b0_p41_65 t_b0_p41_84

private theorem ok_b0_p41_85 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_85 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_65 ok_b0_p41_84

private def t_b0_p41_86 : SlimCountTreeJ := .split 1 t_b0_p41_54 t_b0_p41_85

private theorem ok_b0_p41_86 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_86 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_54 ok_b0_p41_85

private def t_b0_p41_87 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8073369], [0, 0, 0, 7920279], [0, 0, 0, 10600990], [0, 0, 0, 13281702], [0, 0, 0, 15962414]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4404021], [0, 0, 0, 4326715], [0, 0, 0, 5688086], [0, 0, 0, 7049457], [0, 0, 0, 8410828]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8357299], [0, 0, 0, 8180706], [0, 0, 0, 10861418], [0, 0, 0, 13542130], [0, 0, 0, 16222841]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4429511], [0, 0, 0, 4326984], [0, 0, 0, 5701176], [0, 0, 0, 7075369], [0, 0, 0, 8449561]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p41_87 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_87 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_88 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))))

private theorem ok_b0_p41_88 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_88 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_89 : SlimCountTreeJ := .split 3 t_b0_p41_87 t_b0_p41_88

private theorem ok_b0_p41_89 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_89 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_87 ok_b0_p41_88

private def t_b0_p41_90 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2694692], [0, 0, 0, 2534018], [0, 0, 0, 3302060], [0, 0, 0, 4070102], [0, 0, 0, 4838144]⟩) (.active ⟨[0, 0, 0, 503193], [0, 0, 0, 663867], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4596859], [0, 0, 0, 4681479], [0, 0, 0, 6042850], [0, 0, 0, 7404221], [0, 0, 0, 8765592]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 112537704511878149⟩), (false, ⟨false, 105857831257212621⟩), (false, ⟨false, 102517894629879857⟩), (false, ⟨false, 100847926316213475⟩), (false, ⟨false, 100743553296609326⟩), (false, ⟨false, 100691366786807251⟩), (false, ⟨false, 100665273531906214⟩), (true, ⟨false, 80158479055986330⟩), (true, ⟨false, 76818542428653566⟩), (true, ⟨false, 75148574114987184⟩), (true, ⟨false, 74313589958153993⟩), (true, ⟨false, 74104843918945695⟩), (true, ⟨false, 74078750664044657⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 2884291], [0, 0, 0, 2670723], [0, 0, 0, 3445998], [0, 0, 0, 4221273], [0, 0, 0, 4996549]⟩) (.active ⟨[0, 0, 0, 298086], [0, 0, 0, 511654], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4620049], [0, 0, 0, 4680274], [0, 0, 0, 6054466], [0, 0, 0, 7428659], [0, 0, 0, 8802851]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_b0_p41_90 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_90 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_91 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2883768], [0, 0, 0, 2664296], [0, 0, 0, 3432338], [0, 0, 0, 4200379], [0, 0, 0, 4968421]⟩) (.active ⟨[0, 0, 0, 278663], [0, 0, 0, 498136], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 95339361012208973⟩), (false, ⟨false, 90551776026499044⟩), (false, ⟨false, 88157983533644079⟩), (false, ⟨false, 87858759472037208⟩), (false, ⟨false, 87783953456635490⟩), (false, ⟨false, 87746550448934631⟩), (true, ⟨false, 57451019828519148⟩), (true, ⟨false, 52663434842809219⟩), (true, ⟨false, 51466538596381736⟩), (true, ⟨false, 51167314534774865⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2342615], [0, 0, 0, 2131120], [0, 0, 0, 2730001], [0, 0, 0, 3328883], [0, 0, 0, 3927764]⟩) (.active ⟨[0, 0, 0, 804594], [0, 0, 0, 1016089], [0, 0, 0, 417207], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) .leafJointInward)) (.split 0 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 3837987], [0, 0, 0, 4134634], [0, 0, 0, 4431281], [0, 0, 0, 4727928], [0, 0, 0, 5024575]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 3025999], [0, 0, 0, 3260960], [0, 0, 0, 3495920], [0, 0, 0, 3730881], [0, 0, 0, 3965842]⟩) (.active ⟨[0, 0, 0, 121209], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward))) .leafJointInward)

private theorem ok_b0_p41_91 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_91 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_92 : SlimCountTreeJ := .split 1 t_b0_p41_90 t_b0_p41_91

private theorem ok_b0_p41_92 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_92 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_90 ok_b0_p41_91

private def t_b0_p41_93 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward))

private theorem ok_b0_p41_93 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_93 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_94 : SlimCountTreeJ := .split 3 t_b0_p41_92 t_b0_p41_93

private theorem ok_b0_p41_94 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_94 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_92 ok_b0_p41_93

private def t_b0_p41_95 : SlimCountTreeJ := .split 1 t_b0_p41_89 t_b0_p41_94

private theorem ok_b0_p41_95 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_95 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_89 ok_b0_p41_94

private def t_b0_p41_96 : SlimCountTreeJ := .split 3 t_b0_p41_86 t_b0_p41_95

private theorem ok_b0_p41_96 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_96 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_86 ok_b0_p41_95

private def t_b0_p41_97 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p41_97 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 1000000⟩, lamU := ⟨364026, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_97 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_98 : SlimCountTreeJ := .split 1 t_b0_p41_96 t_b0_p41_97

private theorem ok_b0_p41_98 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      spec_b0_p41.rootBoxShift t_b0_p41_98 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 1000000⟩, lamU := ⟨364026, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_96 ok_b0_p41_97

private def t_b0_p41_99 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p41_99 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_99 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_100 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward))))

private theorem ok_b0_p41_100 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_100 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_101 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)) (.slim (.split 0 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 16057738], [0, 0, 0, 15056001], [0, 0, 0, 14054265], [0, 0, 0, 13052528], [0, 0, 0, 12050792]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67890000009451692⟩), (false, ⟨false, 65047939267397126⟩), (false, ⟨false, 63626908896369843⟩), (false, ⟨false, 62916393710856201⟩), (false, ⟨false, 62738764914477790⟩), (false, ⟨false, 62694357715383187⟩), (false, ⟨false, 62672154115835886⟩), (true, ⟨false, 34104728904654792⟩), (true, ⟨false, 31262668162600226⟩), (true, ⟨false, 29841637791572943⟩), (true, ⟨false, 29486380198816122⟩), (true, ⟨false, 29308751402437711⟩), (true, ⟨false, 29219937004248506⟩)], [(false, ⟨false, 62402068143217541⟩), (false, ⟨false, 62267025156908368⟩), (false, ⟨false, 62199503663753782⟩), (false, ⟨false, 62165742917176489⟩), (false, ⟨false, 62148862543887842⟩), (false, ⟨false, 62140422357243519⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 12364552], [0, 0, 0, 11597055], [0, 0, 0, 10829558], [0, 0, 0, 10062061], [0, 0, 0, 9294564]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward)

private theorem ok_b0_p41_101 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_101 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_102 : SlimCountTreeJ := .split 1 t_b0_p41_100 t_b0_p41_101

private theorem ok_b0_p41_102 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_102 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨364026, 4000000⟩, lamU := ⟨546039, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨546039, 4000000⟩, lamU := ⟨728052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_100 ok_b0_p41_101

private def t_b0_p41_103 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9057876], [0, 0, 0, 8290379], [0, 0, 0, 7522882], [0, 0, 0, 6755385], [0, 0, 0, 5987888]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 40338489095625200⟩), (false, ⟨false, 39270122184459257⟩), (false, ⟨false, 38735938728876285⟩), (false, ⟨false, 38468847001084799⟩), (false, ⟨false, 38335301137189056⟩), (false, ⟨false, 38268528205241185⟩), (true, ⟨false, 8546935289327544⟩), (true, ⟨false, 8413389425431801⟩), (true, ⟨false, 8346616493483929⟩), (true, ⟨false, 8313230027509993⟩), (true, ⟨false, 8296536794523025⟩)], [(false, ⟨false, 38100552548309820⟩), (false, ⟨false, 38016564719844138⟩), (false, ⟨false, 37974570805611297⟩), (false, ⟨false, 37953573848494876⟩), (false, ⟨false, 37943075369936666⟩), (false, ⟨false, 37937826130657561⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward))

private theorem ok_b0_p41_103 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_103 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_104 : SlimCountTreeJ := .split 3 t_b0_p41_102 t_b0_p41_103

private theorem ok_b0_p41_104 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_104 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_102 ok_b0_p41_103

private def t_b0_p41_105 : SlimCountTreeJ := .split 1 t_b0_p41_99 t_b0_p41_104

private theorem ok_b0_p41_105 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_105 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨182013, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 2000000⟩, lamU := ⟨364026, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_99 ok_b0_p41_104

private def t_b0_p41_106 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_106 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_106 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_107 : SlimCountTreeJ := .split 3 t_b0_p41_105 t_b0_p41_106

private theorem ok_b0_p41_107 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_107 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_105 ok_b0_p41_106

private def t_b0_p41_108 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p41_108 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 1000000⟩, lamU := ⟨364026, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ } t_b0_p41_108 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_109 : SlimCountTreeJ := .split 1 t_b0_p41_107 t_b0_p41_108

private theorem ok_b0_p41_109 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      spec_b0_p41.rootBoxShift t_b0_p41_109 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨182013, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨182013, 1000000⟩, lamU := ⟨364026, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨145599, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_107 ok_b0_p41_108

private def t_b0_p41_110 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_110 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 7
      spec_b0_p41.rootBoxShift t_b0_p41_110 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_111 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_111 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 8
      spec_b0_p41.rootBoxShift t_b0_p41_111 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_112 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_112 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 9
      spec_b0_p41.rootBoxShift t_b0_p41_112 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_113 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_113 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 10
      spec_b0_p41.rootBoxShift t_b0_p41_113 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_114 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_114 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 11
      spec_b0_p41.rootBoxShift t_b0_p41_114 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_115 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_115 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 12
      spec_b0_p41.rootBoxShift t_b0_p41_115 = true := by
  prawitz_kernel_rfl

private def roots_b0_p41 : List SlimCountTreeJ :=
  [t_b0_p41_1, t_b0_p41_2, t_b0_p41_3, t_b0_p41_4, t_b0_p41_25, t_b0_p41_98, t_b0_p41_109, t_b0_p41_110, t_b0_p41_111, t_b0_p41_112, t_b0_p41_113, t_b0_p41_114, t_b0_p41_115]

private theorem roots_b0_p41_ok :
    checkJointCountForestFast spec_b0_p41 roots_b0_p41 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p41_eq rc0_b0_p41_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p41_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p41_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p41_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p41_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p41_25
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p41_98
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p41_109
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p41_110
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p41_111
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p41_112
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p41_113
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p41_114
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p41_115
    (by decide))))))))))))))

theorem b0_p41_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p41 P H) :
    Real.sqrt (spec_b0_p41.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p41.n H - gaussianCDF (H / Real.sqrt (spec_b0_p41.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p41_ok

end BerryEsseen.Data.Finite12To14.N12

end
