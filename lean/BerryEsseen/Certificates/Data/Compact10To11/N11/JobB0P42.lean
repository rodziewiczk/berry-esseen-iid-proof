module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_b0_p42 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨42, 100⟩, pU := ⟨43, 100⟩,
    lamMax := ⟨453083, 1000000⟩, d0 := ⟨98013, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨232091, 500000⟩, outer1 := ⟨143559, 250000⟩,
    hMinus := ⟨811747, 500000⟩, hPlus := ⟨811747, 500000⟩,
    dCap := ⟨307777, 250000⟩,
    bCharge := ⟨27, 1000000⟩, gCharge := ⟨6280213, 1000000⟩, hCharge := ⟨8491, 3125⟩,
    gapA := ⟨87469, 200000⟩, gapB := ⟨179469, 250000⟩,
    quads := [
    { a := ⟨false, 783593, 1000000⟩, fPlus := ⟨false, 25381, 50000⟩, fMinus := ⟨false, 699993, 1000000⟩, qBudget := ⟨41447, 125000⟩ },
    { a := ⟨false, 172989, 200000⟩, fPlus := ⟨false, 25381, 50000⟩, fMinus := ⟨false, 699993, 1000000⟩, qBudget := ⟨443859, 1000000⟩ },
    { a := ⟨false, 19597, 25000⟩, fPlus := ⟨false, 507617, 1000000⟩, fMinus := ⟨false, 700217, 1000000⟩, qBudget := ⟨165909, 500000⟩ },
    { a := ⟨false, 865279, 1000000⟩, fPlus := ⟨false, 507617, 1000000⟩, fMinus := ⟨false, 700217, 1000000⟩, qBudget := ⟨444123, 1000000⟩ },
    { a := ⟨false, 694387, 1000000⟩, fPlus := ⟨false, 20301, 40000⟩, fMinus := ⟨false, 354337, 500000⟩, qBudget := ⟨340937, 1000000⟩ },
    { a := ⟨false, 768277, 1000000⟩, fPlus := ⟨false, 20301, 40000⟩, fMinus := ⟨false, 354337, 500000⟩, qBudget := ⟨454089, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 3291, 100000⟩, ⟨false, 59727, 250000⟩)),
    useAlloc := true }

private def specTight_b0_p42 : FiniteCountSpec :=
  { spec_b0_p42 with rhoLo := ⟨1029741404, 1000000000⟩, thetaHiOpt := (some ⟨61482247, 1000000000⟩) }

private theorem tight_b0_p42_ok :
    checkScalarTightSpec spec_b0_p42 ⟨1029741404, 1000000000⟩ ⟨1029741404, 1000000000⟩
      (some ⟨61482247, 1000000000⟩) [⟨17244032, 1000000000⟩, ⟨16025512, 1000000000⟩, ⟨15961582, 1000000000⟩, ⟨15958222, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p42 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_b0_p42_eq :
    sqN_b0_p42 = sqrtCheckedF (DInterval.ofNat specTight_b0_p42.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p42 : ProbSlabCache :=
  { n := 11, pL := ⟨42, 100⟩, pU := ⟨43, 100⟩,
    massTbl := [(⟨false, 2379157275360317⟩, ⟨false, 2880763919574650⟩), (⟨false, 19742831425358415⟩, ⟨false, 22946774669715325⟩), (⟨false, 74468574674597565⟩, ⟨false, 83083149666210650⟩), (⟨false, 168534142684615455⟩, ⟨false, 180490980309354165⟩), (⟨false, 254279583699595410⟩, ⟨false, 261400730103202800⟩), (⟨false, 265006257414970764⟩, ⟨false, 268554928749397752⟩), (⟨false, 191901082955668086⟩, ⟨false, 202594069056563184⟩), (⟨false, 99259180839138540⟩, ⟨false, 109167230193386310⟩), (⟨false, 35938668924515775⟩, ⟨false, 41177113143119415⟩), (⟨false, 8674851119710655⟩, ⟨false, 10354478743591455⟩), (⟨false, 1256357748371891⟩, ⟨false, 1562254687629592⟩), (⟨false, 82706936413196⟩, ⟨false, 107140273633289⟩)],
    cumHiTbl := [⟨false, 2880763919574650⟩, ⟨false, 25827538589289975⟩, ⟨false, 108910688255500625⟩, ⟨false, 289401668564854790⟩, ⟨false, 550802398668057590⟩, ⟨false, 815808656083028816⟩, ⟨false, 1007709739038697364⟩, ⟨false, 1106968919877836564⟩, ⟨false, 1142907588802352504⟩, ⟨false, 1151582439922063269⟩, ⟨false, 1152838797670435171⟩, ⟨false, 1152921504606848369⟩],
    cdfMidTbl := [⟨⟨false, 2619063519711995⟩, ⟨false, 2619063519711997⟩⟩, ⟨⟨false, 23913188658239951⟩, ⟨false, 23913188658239975⟩⟩, ⟨⟨false, 102608868518017206⟩, ⟨false, 102608868518017285⟩⟩, ⟨⟨false, 277107984728827641⟩, ⟨false, 277107984728827885⟩⟩, ⟨⟨false, 535063199996982111⟩, ⟨false, 535063199996982685⟩⟩, ⟨⟨false, 801990770578811499⟩, ⟨false, 801990770578812535⟩⟩, ⟨⟨false, 999285061878424545⟩, ⟨false, 999285061878426043⟩⟩, ⟨⟨false, 1103446644241574175⟩, ⟨false, 1103446644241576003⟩⟩, ⟨⟨false, 1141941142071433785⟩, ⟨false, 1141941142071435778⟩⟩, ⟨⟨false, 1151425293710674525⟩, ⟨false, 1151425293710676628⟩⟩, ⟨⟨false, 1152827298735605761⟩, ⟨false, 1152827298735607886⟩⟩, ⟨⟨false, 1152921504606846200⟩, ⟨false, 1152921504606848326⟩⟩] }

private theorem rc0_b0_p42_eq :
    rc0_b0_p42 = buildProbSlabCache specTight_b0_p42.n
      specTight_b0_p42.rootBoxShift.pL specTight_b0_p42.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p42_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p42_1 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 0
      specTight_b0_p42.rootBoxShift t_b0_p42_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p42_2 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 1
      specTight_b0_p42.rootBoxShift t_b0_p42_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p42_3 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 2
      specTight_b0_p42.rootBoxShift t_b0_p42_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p42_4 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 3
      specTight_b0_p42.rootBoxShift t_b0_p42_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p42_5 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_6 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 137417507470676255⟩), (true, ⟨false, 137417507470676255⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 137491310397561120⟩), (true, ⟨false, 137491310397561120⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p42_6 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_6 = true := by
  prawitz_kernel_rfl

private def pc_b0_p42_7 : ProbSlabCache :=
  { n := 11, pL := ⟨84, 200⟩, pU := ⟨85, 200⟩,
    massTbl := [(⟨false, 2619063519711995⟩, ⟨false, 2880763919574650⟩), (⟨false, 21294125138527956⟩, ⟨false, 22946774669715325⟩), (⟨false, 78695679859777255⟩, ⟨false, 83083149666210650⟩), (⟨false, 174499116210810435⟩, ⟨false, 180490980309354165⟩), (⟨false, 257955215268154470⟩, ⟨false, 261400730103202800⟩), (⟨false, 265006257414970764⟩, ⟨false, 266927570581829850⟩), (⟨false, 191901082955668086⟩, ⟨false, 197294291299613508⟩), (⟨false, 99259180839138540⟩, ⟨false, 104161582363149960⟩), (⟨false, 35938668924515775⟩, ⟨false, 38494497829859775⟩), (⟨false, 8674851119710655⟩, ⟨false, 9484151639240850⟩), (⟨false, 1256357748371891⟩, ⟨false, 1402005024931258⟩), (⟨false, 82706936413196⟩, ⟨false, 94205871240440⟩)],
    cumHiTbl := [⟨false, 2880763919574650⟩, ⟨false, 25827538589289975⟩, ⟨false, 108910688255500625⟩, ⟨false, 289401668564854790⟩, ⟨false, 550802398668057590⟩, ⟨false, 815808656083028816⟩, ⟨false, 1007709739038697364⟩, ⟨false, 1106968919877836564⟩, ⟨false, 1142907588802352504⟩, ⟨false, 1151582439922063269⟩, ⟨false, 1152838797670435171⟩, ⟨false, 1152921504606848369⟩],
    cdfMidTbl := [⟨⟨false, 2747081941828010⟩, ⟨false, 2747081941828012⟩⟩, ⟨⟨false, 24854550902253419⟩, ⟨false, 24854550902253443⟩⟩, ⟨⟨false, 105723863766147259⟩, ⟨false, 105723863766147338⟩⟩, ⟨⟨false, 283216251740147974⟩, ⟨false, 283216251740148218⟩⟩, ⟨⟨false, 542923728515958334⟩, ⟨false, 542923728515959238⟩⟩, ⟨⟨false, 808927144122697606⟩, ⟨false, 808927144122698972⟩⟩, ⟨⟨false, 1003535703592563070⟩, ⟨false, 1003535703592564898⟩⟩, ⟨⟨false, 1105232817230185870⟩, ⟨false, 1105232817230188028⟩⟩, ⟨⟨false, 1142433709448277340⟩, ⟨false, 1142433709448279663⟩⟩, ⟨⟨false, 1151505788502905710⟩, ⟨false, 1151505788502908088⟩⟩, ⟨⟨false, 1152833218252024480⟩, ⟨false, 1152833218252026880⟩⟩, ⟨⟨false, 1152921504606845839⟩, ⟨false, 1152921504606848241⟩⟩] }

private theorem pc_b0_p42_7_eq :
    pc_b0_p42_7 = buildProbSlabCache specTight_b0_p42.n ⟨84, 200⟩ ⟨85, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p42_8 : ProbSlabCache :=
  { n := 11, pL := ⟨85, 200⟩, pU := ⟨86, 200⟩,
    massTbl := [(⟨false, 2379157275360317⟩, ⟨false, 2619063519711997⟩), (⟨false, 19742831425358415⟩, ⟨false, 21294125138527978⟩), (⟨false, 74468574674597565⟩, ⟨false, 78695679859777310⟩), (⟨false, 168534142684615455⟩, ⟨false, 174499116210810600⟩), (⟨false, 254279583699595410⟩, ⟨false, 257955215268154800⟩), (⟨false, 266927570581829388⟩, ⟨false, 268554928749397752⟩), (⟨false, 197294291299613046⟩, ⟨false, 202594069056563184⟩), (⟨false, 104161582363149630⟩, ⟨false, 109167230193386310⟩), (⟨false, 38494497829859610⟩, ⟨false, 41177113143119415⟩), (⟨false, 9484151639240740⟩, ⟨false, 10354478743591455⟩), (⟨false, 1402005024931236⟩, ⟨false, 1562254687629592⟩), (⟨false, 94205871240439⟩, ⟨false, 107140273633289⟩)],
    cumHiTbl := [⟨false, 2619063519711997⟩, ⟨false, 23913188658239975⟩, ⟨false, 102608868518017285⟩, ⟨false, 277107984728827885⟩, ⟨false, 535063199996982685⟩, ⟨false, 801990770578812535⟩, ⟨false, 999285061878426043⟩, ⟨false, 1103446644241576003⟩, ⟨false, 1141941142071435778⟩, ⟨false, 1151425293710676628⟩, ⟨false, 1152827298735607886⟩, ⟨false, 1152921504606848326⟩],
    cdfMidTbl := [⟨⟨false, 2496491783124146⟩, ⟨false, 2496491783124148⟩⟩, ⟨⟨false, 23002609879440823⟩, ⟨false, 23002609879440836⟩⟩, ⟨⟨false, 99564753863505243⟩, ⟨false, 99564753863505311⟩⟩, ⟨⟨false, 271077329688068733⟩, ⟨false, 271077329688068966⟩⟩, ⟨⟨false, 527222748605102313⟩, ⟨false, 527222748605103206⟩⟩, ⟨⟨false, 795000972573389961⟩, ⟨false, 795000972573391316⟩⟩, ⟨⟨false, 994957637632678791⟩, ⟨false, 994957637632680608⟩⟩, ⟨⟨false, 1101609508266298311⟩, ⟨false, 1101609508266300458⟩⟩, ⟨⟨false, 1141429311494134371⟩, ⟨false, 1141429311494136683⟩⟩, ⟨⟨false, 1151340790900189631⟩, ⟨false, 1151340790900191998⟩⟩, ⟨⟨false, 1152821020575679108⟩, ⟨false, 1152821020575681486⟩⟩, ⟨⟨false, 1152921504606845721⟩, ⟨false, 1152921504606848101⟩⟩] }

private theorem pc_b0_p42_8_eq :
    pc_b0_p42_8 = buildProbSlabCache specTight_b0_p42.n ⟨85, 200⟩ ⟨86, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p42_9 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134611144308347674⟩), (true, ⟨false, 134611144308347674⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134683250971623463⟩), (true, ⟨false, 134683250971623463⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p42_9 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨453083, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_9 = true := by
  prawitz_kernel_rfl

private def pc_b0_p42_10 : ProbSlabCache :=
  { n := 11, pL := ⟨168, 400⟩, pU := ⟨169, 400⟩,
    massTbl := [(⟨false, 2747081941828010⟩, ⟨false, 2880763919574650⟩), (⟨false, 22107468960425409⟩, ⟨false, 22946774669715325⟩), (⟨false, 80869312863893840⟩, ⟨false, 83083149666210650⟩), (⟨false, 177492387974000715⟩, ⟨false, 180490980309354165⟩), (⟨false, 259707476775810360⟩, ⟨false, 261400730103202800⟩), (⟨false, 265006257414970764⟩, ⟨false, 266003415606739734⟩), (⟨false, 191901082955668086⟩, ⟨false, 194608559469865926⟩), (⟨false, 99259180839138540⟩, ⟨false, 101697113637623130⟩), (⟨false, 35938668924515775⟩, ⟨false, 37200892218091635⟩), (⟨false, 8674851119710655⟩, ⟨false, 9072079054628425⟩), (⟨false, 1256357748371891⟩, ⟨false, 1327429749118792⟩), (⟨false, 82706936413196⟩, ⟨false, 88286354821361⟩)],
    cumHiTbl := [⟨false, 2880763919574650⟩, ⟨false, 25827538589289975⟩, ⟨false, 108910688255500625⟩, ⟨false, 289401668564854790⟩, ⟨false, 550802398668057590⟩, ⟨false, 815808656083028816⟩, ⟨false, 1007709739038697364⟩, ⟨false, 1106968919877836564⟩, ⟨false, 1142907588802352504⟩, ⟨false, 1151582439922063269⟩, ⟨false, 1152838797670435171⟩, ⟨false, 1152921504606848369⟩],
    cdfMidTbl := [⟨⟨false, 2813201136070768⟩, ⟨false, 2813201136070770⟩⟩, ⟨⟨false, 25337038309751842⟩, ⟨false, 25337038309751866⟩⟩, ⟨⟨false, 107308238391074977⟩, ⟨false, 107308238391075056⟩⟩, ⟨⟨false, 286299346991977102⟩, ⟨false, 286299346991977346⟩⟩, ⟨⟨false, 546860917611864892⟩, ⟨false, 546860917611865466⟩⟩, ⟨⟨false, 812374846377443770⟩, ⟨false, 812374846377444806⟩⟩, ⟨⟨false, 1005632284809409216⟩, ⟨false, 1005632284809410714⟩⟩, ⟨⟨false, 1106107071528897496⟩, ⟨false, 1106107071528899324⟩⟩, ⟨⟨false, 1142672949633074071⟩, ⟨false, 1142672949633076064⟩⟩, ⟨⟨false, 1151544584565476896⟩, ⟨false, 1151544584565478944⟩⟩, ⟨⟨false, 1152836049348293192⟩, ⟨false, 1152836049348295262⟩⟩, ⟨⟨false, 1152921504606845930⟩, ⟨false, 1152921504606848001⟩⟩] }

private theorem pc_b0_p42_10_eq :
    pc_b0_p42_10 = buildProbSlabCache specTight_b0_p42.n ⟨168, 400⟩ ⟨169, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p42_11 : ProbSlabCache :=
  { n := 11, pL := ⟨169, 400⟩, pU := ⟨170, 400⟩,
    massTbl := [(⟨false, 2619063519711995⟩, ⟨false, 2747081941828012⟩), (⟨false, 21294125138527956⟩, ⟨false, 22107468960425431⟩), (⟨false, 78695679859777255⟩, ⟨false, 80869312863893895⟩), (⟨false, 174499116210810435⟩, ⟨false, 177492387974000880⟩), (⟨false, 257955215268154470⟩, ⟨false, 259707476775811020⟩), (⟨false, 266003415606739272⟩, ⟨false, 266927570581829850⟩), (⟨false, 194608559469865464⟩, ⟨false, 197294291299613508⟩), (⟨false, 101697113637622800⟩, ⟨false, 104161582363149960⟩), (⟨false, 37200892218091470⟩, ⟨false, 38494497829859775⟩), (⟨false, 9072079054628370⟩, ⟨false, 9484151639240850⟩), (⟨false, 1327429749118770⟩, ⟨false, 1402005024931258⟩), (⟨false, 88286354821359⟩, ⟨false, 94205871240440⟩)],
    cumHiTbl := [⟨false, 2747081941828012⟩, ⟨false, 24854550902253443⟩, ⟨false, 105723863766147338⟩, ⟨false, 283216251740148218⟩, ⟨false, 542923728515959238⟩, ⟨false, 808927144122698972⟩, ⟨false, 1003535703592564898⟩, ⟨false, 1105232817230188028⟩, ⟨false, 1142433709448279663⟩, ⟨false, 1151505788502908088⟩, ⟨false, 1152833218252026880⟩, ⟨false, 1152921504606848241⟩],
    cdfMidTbl := [⟨⟨false, 2682378517098731⟩, ⟨false, 2682378517098733⟩⟩, ⟨⟨false, 24379969602263946⟩, ⟨false, 24379969602263970⟩⟩, ⟨⟨false, 104157446585680521⟩, ⟨false, 104157446585680655⟩⟩, ⟨⟨false, 280152444616341396⟩, ⟨false, 280152444616341695⟩⟩, ⟨⟨false, 538991075125642986⟩, ⟨false, 538991075125643615⟩⟩, ⟨⟨false, 805465725971010720⟩, ⟨false, 805465725971011811⟩⟩, ⟨⟨false, 1001419970301986004⟩, ⟨false, 1001419970301987557⟩⟩, ⟨⟨false, 1104346045337933574⟩, ⟨false, 1104346045337935457⟩⟩, ⟨⟨false, 1142189797439003214⟩, ⟨false, 1142189797439005262⟩⟩, ⟨⟨false, 1151466031685035429⟩, ⟨false, 1151466031685037587⟩⟩, ⟨⟨false, 1152830302144647104⟩, ⟨false, 1152830302144649284⟩⟩, ⟨⟨false, 1152921504606845558⟩, ⟨false, 1152921504606847739⟩⟩] }

private theorem pc_b0_p42_11_eq :
    pc_b0_p42_11 = buildProbSlabCache specTight_b0_p42.n ⟨169, 400⟩ ⟨170, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p42_12 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 133399724018433660⟩), (true, ⟨false, 133399724018433660⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 132613678230284152⟩), (true, ⟨false, 132613678230284152⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 5887162], [0, 0, 0, 5532637], [0, 0, 0, 5178111], [0, 0, 0, 4823586], [0, 0, 0, 4469060]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 132613678230284152⟩), (true, ⟨false, 132613678230284152⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 12207619], [0, 0, 0, 11472475], [0, 0, 0, 10737331], [0, 0, 0, 10002187], [0, 0, 0, 9267043]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 133216469845419573⟩), (true, ⟨false, 133216469845419573⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132658626788750149⟩), (true, ⟨false, 132658626788750149⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 5869030], [0, 0, 0, 5516713], [0, 0, 0, 5164397], [0, 0, 0, 4812080], [0, 0, 0, 4459764]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 133261229918554433⟩), (true, ⟨false, 133261229918554433⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 133820877854996969⟩), (true, ⟨false, 133820877854996969⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134426907205735836⟩), (true, ⟨false, 134426907205735836⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 133865446180352616⟩), (true, ⟨false, 133865446180352616⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134471283099251936⟩), (true, ⟨false, 134471283099251936⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 134611144308347674⟩), (true, ⟨false, 134611144308347674⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 2623085], [0, 0, 0, 3072517], [0, 0, 0, 3521949], [0, 0, 0, 3971380], [0, 0, 0, 4420812]⟩) (.active ⟨[0, 0, 0, 723445], [0, 0, 0, 274013], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p42_12 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_10 specTight_b0_p42 4
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨453083, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_13 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 133472651345442064⟩), (true, ⟨false, 133472651345442064⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132692973859087656⟩), (true, ⟨false, 132692973859087656⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 5850572], [0, 0, 0, 5500472], [0, 0, 0, 5150372], [0, 0, 0, 4800271], [0, 0, 0, 4450171]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 133295378453094662⟩), (true, ⟨false, 133295378453094662⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132716726176676678⟩), (true, ⟨false, 132716726176676678⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 5831794], [0, 0, 0, 5483916], [0, 0, 0, 5136038], [0, 0, 0, 4788160], [0, 0, 0, 4440283]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 133318918764110114⟩), (true, ⟨false, 133318918764110114⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 133899395231933824⟩), (true, ⟨false, 133899395231933824⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134505031247131016⟩), (true, ⟨false, 134505031247131016⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 134528144325522623⟩), (true, ⟨false, 134528144325522623⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 780785], [0, 0, 0, 1229608], [0, 0, 0, 1678431], [0, 0, 0, 2127254], [0, 0, 0, 2576076]⟩) (.active ⟨[0, 0, 0, 2557999], [0, 0, 0, 2109176], [0, 0, 0, 1660353], [0, 0, 0, 1211530], [0, 0, 0, 762707]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 134683250971623463⟩), (true, ⟨false, 134683250971623463⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p42_13 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_11 specTight_b0_p42 4
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨453083, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_14 : SlimCountTree1011 := .split 0 t_b0_p42_12 t_b0_p42_13

private theorem ok_b0_p42_14 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨453083, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_14 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨453083, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨453083, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_10_eq pc_b0_p42_11_eq ok_b0_p42_12 ok_b0_p42_13

private def t_b0_p42_15 : SlimCountTree1011 := .split 3 t_b0_p42_9 t_b0_p42_14

private theorem ok_b0_p42_15 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨453083, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_15 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨453083, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨453083, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_9 ok_b0_p42_14

private def t_b0_p42_16 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 135829074378880154⟩), (true, ⟨false, 135829074378880154⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 126814865385609751⟩), (true, ⟨false, 116610466435246267⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 117211404765773740⟩), (true, ⟨false, 127270057030948745⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 126835169032840567⟩), (true, ⟨false, 116609869186403022⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 117323982516784676⟩), (true, ⟨false, 127341093696365343⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 123721741528300197⟩), (true, ⟨false, 108836138501886988⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109824895746998183⟩), (true, ⟨false, 124479303987100520⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 126844819441513300⟩), (true, ⟨false, 116598624427969449⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 117425596561224971⟩), (true, ⟨false, 127401429125758643⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 126843821920651540⟩), (true, ⟨false, 116576728380438199⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 117516250210889941⟩), (true, ⟨false, 127451062161275501⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 123721365018170538⟩), (true, ⟨false, 108776452355183775⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110094183771633227⟩), (true, ⟨false, 124630880281927511⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p42_16 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨453083, 16000000⟩, lamU := ⟨906166, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_17 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 126814865385609751⟩), (true, ⟨false, 116610466435246267⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 117211404765773740⟩), (true, ⟨false, 127270057030948745⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 135687833459256549⟩), (true, ⟨false, 135687833459256549⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 135829074378880154⟩), (true, ⟨false, 135829074378880154⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 123721741528300197⟩), (true, ⟨false, 108836138501886988⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109824895746998183⟩), (true, ⟨false, 124479303987100520⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 135900351538246715⟩), (true, ⟨false, 135900351538246715⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 137123994829490281⟩), (true, ⟨false, 137123994829490281⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p42_17 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨453083, 16000000⟩, lamU := ⟨906166, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_18 : SlimCountTree1011 := .split 3 t_b0_p42_16 t_b0_p42_17

private theorem ok_b0_p42_18 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨453083, 16000000⟩, lamU := ⟨906166, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_18 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨453083, 16000000⟩, lamU := ⟨906166, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨453083, 16000000⟩, lamU := ⟨906166, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_16 ok_b0_p42_17

private def t_b0_p42_19 : SlimCountTree1011 := .split 1 t_b0_p42_15 t_b0_p42_18

private theorem ok_b0_p42_19 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_19 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨453083, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨453083, 16000000⟩, lamU := ⟨906166, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_15 ok_b0_p42_18

private def t_b0_p42_20 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134712834865505683⟩), (true, ⟨false, 134712834865505683⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 133503135675346476⟩), (true, ⟨false, 133503135675346476⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132729873638447208⟩), (true, ⟨false, 132729873638447208⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 133331847536530937⟩), (true, ⟨false, 133331847536530937⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132732422979779249⟩), (true, ⟨false, 132732422979779249⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 133334168085426983⟩), (true, ⟨false, 133334168085426983⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 134712834865505683⟩), (true, ⟨false, 134712834865505683⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 133491173640456897⟩), (true, ⟨false, 133491173640456897⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 133491173640456897⟩), (true, ⟨false, 133491173640456897⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 134699889465094936⟩), (true, ⟨false, 134699889465094936⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p42_20 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 4
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨453083, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_21 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 126832175745422031⟩), (true, ⟨false, 116544180382896887⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 117595949913709827⟩), (true, ⟨false, 127489985761694286⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 126809877228835868⟩), (true, ⟨false, 116500979826337394⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 117664699137509668⟩), (true, ⟨false, 127518208400513811⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 123678280551205394⟩), (true, ⟨false, 108674098763669677⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110319063529494417⟩), (true, ⟨false, 124739429358425822⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 135748003555961366⟩), (true, ⟨false, 135748003555961366⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 135728084721870134⟩), (true, ⟨false, 135728084721870134⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 123592504753748494⟩), (true, ⟨false, 108529060735400009⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110499591884849833⟩), (true, ⟨false, 124804949261081833⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 135929018999579474⟩), (true, ⟨false, 135929018999579474⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 137151737228568130⟩), (true, ⟨false, 137151737228568130⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 135915076762878432⟩), (true, ⟨false, 135915076762878432⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 137136785631969408⟩), (true, ⟨false, 137136785631969408⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p42_21 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 4
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨453083, 16000000⟩, lamU := ⟨906166, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_22 : SlimCountTree1011 := .split 1 t_b0_p42_20 t_b0_p42_21

private theorem ok_b0_p42_22 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 4
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_22 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨453083, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨453083, 16000000⟩, lamU := ⟨906166, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_20 ok_b0_p42_21

private def t_b0_p42_23 : SlimCountTree1011 := .split 0 t_b0_p42_19 t_b0_p42_22

private theorem ok_b0_p42_23 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_23 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_7_eq pc_b0_p42_8_eq ok_b0_p42_19 ok_b0_p42_22

private def t_b0_p42_24 : SlimCountTree1011 := .split 3 t_b0_p42_6 t_b0_p42_23

private theorem ok_b0_p42_24 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_24 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_6 ok_b0_p42_23

private def t_b0_p42_25 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[(false, ⟨false, 139890276997832308⟩), (true, ⟨false, 139890276997832308⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 120349205252874499⟩), (true, ⟨false, 101045229473628281⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 116894490225111788⟩), (true, ⟨false, 93437159358468781⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 102353074041557965⟩), (true, ⟨false, 121409334858420375⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 95059777885630357⟩), (true, ⟨false, 118285738352469453⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13251778], [0, 0, 0, 12546100], [0, 0, 0, 11840421], [0, 0, 0, 11134743], [0, 0, 0, 10429065]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 120324230771755207⟩), (true, ⟨false, 100945316202872088⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 116844755622146895⟩), (true, ⟨false, 93298786505615884⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 102681673457415754⟩), (true, ⟨false, 121587791812008688⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 95444946186570677⟩), (true, ⟨false, 118491503410688899⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13119910], [0, 0, 0, 12423128], [0, 0, 0, 11726347], [0, 0, 0, 11029565], [0, 0, 0, 10332783]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p42_25 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 16000000⟩, lamU := ⟨1359249, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_26 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 113350837167878939⟩), (true, ⟨false, 86003618833319425⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109710190887934836⟩), (true, ⟨false, 78736905170660732⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16525367], [0, 0, 0, 15819689], [0, 0, 0, 15114011], [0, 0, 0, 14408333], [0, 0, 0, 13702655]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 113350837167878939⟩), (true, ⟨false, 86003618833319425⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109710190887934836⟩), (true, ⟨false, 78736905170660732⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 113276117767482023⟩), (true, ⟨false, 85828441121186824⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109610173336529197⟩), (true, ⟨false, 78526472815636456⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87937154368026347⟩), (true, ⟨false, 115104565076463557⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80977903331346501⟩), (true, ⟨false, 111861236357805734⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87937154368026347⟩), (true, ⟨false, 115104565076463557⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13314755], [0, 0, 0, 12609077], [0, 0, 0, 11903399], [0, 0, 0, 11197721], [0, 0, 0, 10492042]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80977903331346501⟩), (true, ⟨false, 111861236357805734⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 7221252], [0, 0, 0, 6840344], [0, 0, 0, 6459437], [0, 0, 0, 6078529], [0, 0, 0, 5697622]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88376318881042189⟩), (true, ⟨false, 115338149637265793⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13181801], [0, 0, 0, 12485019], [0, 0, 0, 11788237], [0, 0, 0, 11091456], [0, 0, 0, 10394674]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81468649343957490⟩), (true, ⟨false, 112123248220105808⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 7148893], [0, 0, 0, 6772788], [0, 0, 0, 6396682], [0, 0, 0, 6020577], [0, 0, 0, 5644471]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p42_26 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1359249, 16000000⟩, lamU := ⟨1812332, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_27 : SlimCountTree1011 := .split 1 t_b0_p42_25 t_b0_p42_26

private theorem ok_b0_p42_27 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_27 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 16000000⟩, lamU := ⟨1359249, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1359249, 16000000⟩, lamU := ⟨1812332, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_25 ok_b0_p42_26

private def t_b0_p42_28 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 120256419739947009⟩), (true, ⟨false, 100802684061780531⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 116752031269802998⟩), (true, ⟨false, 93117655181122560⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 102965316112913025⟩), (true, ⟨false, 121722987130389249⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 95784658153508605⟩), (true, ⟨false, 118653757397285977⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12986304], [0, 0, 0, 12298469], [0, 0, 0, 11610634], [0, 0, 0, 10922799], [0, 0, 0, 10234964]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 113158214585876176⟩), (true, ⟨false, 85610471933886429⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109466733907925112⟩), (true, ⟨false, 78273229525002939⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88769570135860923⟩), (true, ⟨false, 115527938625021679⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13047115], [0, 0, 0, 12359280], [0, 0, 0, 11671444], [0, 0, 0, 10983609], [0, 0, 0, 10295774]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81913065643235297⟩), (true, ⟨false, 112341144509707759⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13108429], [0, 0, 0, 12420594], [0, 0, 0, 11732759], [0, 0, 0, 11044923], [0, 0, 0, 10357088]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p42_28 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 4
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_29 : SlimCountTree1011 := .split 0 t_b0_p42_27 t_b0_p42_28

private theorem ok_b0_p42_29 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_29 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_7_eq pc_b0_p42_8_eq ok_b0_p42_27 ok_b0_p42_28

private def t_b0_p42_30 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 120349205252874499⟩), (true, ⟨false, 101045229473628281⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 116894490225111788⟩), (true, ⟨false, 93437159358468781⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 102353074041557965⟩), (true, ⟨false, 121409334858420375⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 95059777885630357⟩), (true, ⟨false, 118285738352469453⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121544149180661534⟩), (true, ⟨false, 102270947917639471⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 188465], [0, 0, 0, 1085137]⟩) (.active ⟨[0, 0, 0, 5738575], [0, 0, 0, 4841903], [0, 0, 0, 3945231], [0, 0, 0, 3048559], [0, 0, 0, 2151887]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 102681673457415754⟩), (true, ⟨false, 121587791812008688⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 95444946186570677⟩), (true, ⟨false, 118491503410688899⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 112127707356099688⟩), (true, ⟨false, 84632696459167765⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 7935924], [0, 0, 0, 7230246], [0, 0, 0, 6524568], [0, 0, 0, 5818890], [0, 0, 0, 5113212]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 103297431243927248⟩), (true, ⟨false, 94014521532597119⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 103692459529422605⟩), (true, ⟨false, 122626323693495018⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 7563843], [0, 0, 0, 6858165], [0, 0, 0, 6152487], [0, 0, 0, 5446809], [0, 0, 0, 4932598]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121544149180661534⟩), (true, ⟨false, 102270947917639471⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1085137], [0, 0, 0, 1981809], [0, 0, 0, 2878481], [0, 0, 0, 3775153], [0, 0, 0, 4671825]⟩) (.active ⟨[0, 0, 0, 2151887], [0, 0, 0, 1255215], [0, 0, 0, 358543], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104017730811596358⟩), (true, ⟨false, 122804155169168225⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2374298], [0, 0, 0, 2153832], [0, 0, 0, 1933366], [0, 0, 0, 1712900], [0, 0, 0, 1547202]⟩) (.active ⟨[0, 0, 0, 862727], [0, 0, 0, 1083193], [0, 0, 0, 1303659], [0, 0, 0, 1524125], [0, 0, 0, 1689823]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 114580218649169342⟩), (true, ⟨false, 87378179809404149⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10795315], [0, 0, 0, 10089637], [0, 0, 0, 9383959], [0, 0, 0, 8678281], [0, 0, 0, 7972602]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 114504208022164322⟩), (true, ⟨false, 87204197038209912⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 338435], [0, 0, 0, 1235107]⟩) (.active ⟨[0, 0, 0, 5539647], [0, 0, 0, 4642975], [0, 0, 0, 3746303], [0, 0, 0, 2849632], [0, 0, 0, 1952960]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 100169736519831040⟩), (true, ⟨false, 62363090829642650⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8175239], [0, 0, 0, 7476396], [0, 0, 0, 6777552], [0, 0, 0, 6078709], [0, 0, 0, 5379866]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 88122396307743919⟩), (true, ⟨false, 75377710661228054⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87937154368026347⟩), (true, ⟨false, 115104565076463557⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3319748], [0, 0, 0, 3096467], [0, 0, 0, 2873186], [0, 0, 0, 2649905], [0, 0, 0, 2426624]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 123188], [0, 0, 0, 346469], [0, 0, 0, 569750], [0, 0, 0, 793031]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80977903331346501⟩), (true, ⟨false, 111861236357805734⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10555547], [0, 0, 0, 9849869], [0, 0, 0, 9144191], [0, 0, 0, 8438513], [0, 0, 0, 7732835]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88376318881042189⟩), (true, ⟨false, 115338149637265793⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3288940], [0, 0, 0, 3068474], [0, 0, 0, 2848008], [0, 0, 0, 2627542], [0, 0, 0, 2407076]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 143917], [0, 0, 0, 364383], [0, 0, 0, 584849], [0, 0, 0, 805315]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81468649343957490⟩), (true, ⟨false, 112123248220105808⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3308686], [0, 0, 0, 3088220], [0, 0, 0, 2867754], [0, 0, 0, 2647287], [0, 0, 0, 2426821]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 99848], [0, 0, 0, 320314], [0, 0, 0, 540780], [0, 0, 0, 761246]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 90178375226020665⟩), (true, ⟨false, 116968238255334908⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 7645656], [0, 0, 0, 6946813], [0, 0, 0, 6247970], [0, 0, 0, 5549126], [0, 0, 0, 5149199]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p42_30 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_31 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121475114738118571⟩), (true, ⟨false, 102128879990283349⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104298039742816418⟩), (true, ⟨false, 122938649630899280⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10194061], [0, 0, 0, 9506226], [0, 0, 0, 8818391], [0, 0, 0, 8130556], [0, 0, 0, 7442721]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121363184588366117⟩), (true, ⟨false, 101944037433055917⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104533465716034401⟩), (true, ⟨false, 123029802965297302⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10095560], [0, 0, 0, 9416717], [0, 0, 0, 8737874], [0, 0, 0, 8059030], [0, 0, 0, 7380187]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121475114738118571⟩), (true, ⟨false, 102128879990283349⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1056234], [0, 0, 0, 1950495], [0, 0, 0, 2844756], [0, 0, 0, 3739016], [0, 0, 0, 4633277]⟩) (.active ⟨[0, 0, 0, 2173701], [0, 0, 0, 1279440], [0, 0, 0, 385180], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104298039742816418⟩), (true, ⟨false, 122938649630899280⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121363184588366117⟩), (true, ⟨false, 101944037433055917⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1027443], [0, 0, 0, 1919075], [0, 0, 0, 2810707], [0, 0, 0, 3702339], [0, 0, 0, 4593970]⟩) (.active ⟨[0, 0, 0, 2195667], [0, 0, 0, 1304036], [0, 0, 0, 412404], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104533465716034401⟩), (true, ⟨false, 123029802965297302⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 114384937927813184⟩), (true, ⟨false, 86987405125544295⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 312118], [0, 0, 0, 1206379]⟩) (.active ⟨[0, 0, 0, 5551819], [0, 0, 0, 4657558], [0, 0, 0, 3763297], [0, 0, 0, 2869037], [0, 0, 0, 1974776]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 114222437305874283⟩), (true, ⟨false, 86727773162689815⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 114848227640410191⟩), (true, ⟨false, 87469443521951012⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1203019], [0, 0, 0, 2092703], [0, 0, 0, 2982388], [0, 0, 0, 3872073], [0, 0, 0, 4761758]⟩) (.active ⟨[0, 0, 0, 1971483], [0, 0, 0, 1081798], [0, 0, 0, 192113], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88769570135860923⟩), (true, ⟨false, 115527938625021679⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81913065643235297⟩), (true, ⟨false, 112341144509707759⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3277048], [0, 0, 0, 3059412], [0, 0, 0, 2841777], [0, 0, 0, 2624142], [0, 0, 0, 2406506]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 121744], [0, 0, 0, 339379], [0, 0, 0, 557014], [0, 0, 0, 774650]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 89117020208681432⟩), (true, ⟨false, 115673936146174699⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82311278305846789⟩), (true, ⟨false, 112514934545528250⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3244947], [0, 0, 0, 3030157], [0, 0, 0, 2815367], [0, 0, 0, 2600576], [0, 0, 0, 2385786]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 144345], [0, 0, 0, 359136], [0, 0, 0, 573926], [0, 0, 0, 788716]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 90966406284125166⟩), (true, ⟨false, 117362139000525255⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 7516511], [0, 0, 0, 6835682], [0, 0, 0, 6154854], [0, 0, 0, 5474026], [0, 0, 0, 5056624]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p42_31 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 4
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_32 : SlimCountTree1011 := .split 0 t_b0_p42_30 t_b0_p42_31

private theorem ok_b0_p42_32 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_32 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_7_eq pc_b0_p42_8_eq ok_b0_p42_30 ok_b0_p42_31

private def t_b0_p42_33 : SlimCountTree1011 := .split 3 t_b0_p42_29 t_b0_p42_32

private theorem ok_b0_p42_33 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_33 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_29 ok_b0_p42_32

private def t_b0_p42_34 : SlimCountTree1011 := .split 1 t_b0_p42_24 t_b0_p42_33

private theorem ok_b0_p42_34 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_34 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_24 ok_b0_p42_33

private def t_b0_p42_35 : SlimCountTree1011 := .split 3 t_b0_p42_5 t_b0_p42_34

private theorem ok_b0_p42_35 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_35 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_5 ok_b0_p42_34

private def t_b0_p42_36 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p42_36 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_36 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_37 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 84497220609641997⟩), (true, ⟨false, 38686758478935355⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69624476108734157⟩), (true, ⟨false, 54616644996650738⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76777573868296647⟩), (true, ⟨false, 28261353569920682⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60963659927944396⟩), (true, ⟨false, 45301631025974816⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105962831453301065⟩), (true, ⟨false, 71629867661312079⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76777573868296647⟩), (true, ⟨false, 28261353569920682⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60963659927944396⟩), (true, ⟨false, 45301631025974816⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105837087834671167⟩), (true, ⟨false, 71385640423626962⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101944795009635326⟩), (true, ⟨false, 64399196127579319⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13768089], [0, 0, 0, 13071307], [0, 0, 0, 12374525], [0, 0, 0, 11677743], [0, 0, 0, 10980962]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69608384958819513⟩), (true, ⟨false, 19641842510046192⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69608384958819513⟩), (true, ⟨false, 19641842510046192⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69305465263423599⟩), (true, ⟨false, 19182220698316316⟩)], [(false, ⟨false, 69271914012352447⟩), (false, ⟨false, 69264543901829009⟩), (false, ⟨false, 69262928488603582⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))))

private theorem ok_b0_p42_37 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_38 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 .leafJointInward (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74715281158864719⟩), (true, ⟨false, 108841566928303761⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 7182884], [0, 0, 0, 6806779], [0, 0, 0, 6430674], [0, 0, 0, 6054568], [0, 0, 0, 5678463]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))) .leafJointInward)

private theorem ok_b0_p42_38 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_39 : SlimCountTree1011 := .split 2 t_b0_p42_37 t_b0_p42_38

private theorem ok_b0_p42_39 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_39 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_37 ok_b0_p42_38

private def t_b0_p42_40 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105667624543073447⟩), (true, ⟨false, 71098587485551526⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101748652363495984⟩), (true, ⟨false, 64079717240377647⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13630669], [0, 0, 0, 12942834], [0, 0, 0, 12254999], [0, 0, 0, 11567164], [0, 0, 0, 10879329]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68996593745947006⟩), (true, ⟨false, 18679716864314321⟩)], [(false, ⟨false, 68894098550807265⟩), (false, ⟨false, 68871433707539688⟩), (false, ⟨false, 68866414250903471⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53457020587968790⟩), (true, ⟨false, 36963873516935467⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68641440773800760⟩), (true, ⟨false, 18134261977827226⟩)], [(false, ⟨false, 68465973294650186⟩), (false, ⟨false, 68426856920215273⟩), (false, ⟨false, 68418120524745044⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53517958076775634⟩), (true, ⟨false, 36682205705116636⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75208621505461606⟩), (true, ⟨false, 109088255936515570⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 7108998], [0, 0, 0, 6737722], [0, 0, 0, 6366445], [0, 0, 0, 5995169], [0, 0, 0, 5623893]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward))

private theorem ok_b0_p42_40 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 4
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_40 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_41 : SlimCountTree1011 := .split 0 t_b0_p42_39 t_b0_p42_40

private theorem ok_b0_p42_41 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_41 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_7_eq pc_b0_p42_8_eq ok_b0_p42_39 ok_b0_p42_40

private def t_b0_p42_42 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105962831453301065⟩), (true, ⟨false, 71629867661312079⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102096851356214771⟩), (true, ⟨false, 64675844933053677⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11080890], [0, 0, 0, 10375212], [0, 0, 0, 9669534], [0, 0, 0, 8963855], [0, 0, 0, 8258177]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105837087834671167⟩), (true, ⟨false, 71385640423626962⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101944795009635326⟩), (true, ⟨false, 64399196127579319⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10980962], [0, 0, 0, 10284180], [0, 0, 0, 9587398], [0, 0, 0, 8890616], [0, 0, 0, 8193835]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105962831453301065⟩), (true, ⟨false, 71629867661312079⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8158492], [0, 0, 0, 7452814], [0, 0, 0, 6747136], [0, 0, 0, 6041457], [0, 0, 0, 5335779]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102096851356214771⟩), (true, ⟨false, 64675844933053677⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8258177], [0, 0, 0, 7552499], [0, 0, 0, 6846821], [0, 0, 0, 6141143], [0, 0, 0, 5435464]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105837087834671167⟩), (true, ⟨false, 71385640423626962⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2561345], [0, 0, 0, 2340879], [0, 0, 0, 2120413], [0, 0, 0, 1899947], [0, 0, 0, 1679481]⟩) (.active ⟨[0, 0, 0, 602704], [0, 0, 0, 823170], [0, 0, 0, 1043636], [0, 0, 0, 1264102], [0, 0, 0, 1484568]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101944795009635326⟩), (true, ⟨false, 64399196127579319⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8193835], [0, 0, 0, 7497053], [0, 0, 0, 6800271], [0, 0, 0, 6103489], [0, 0, 0, 5406708]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69608384958819513⟩), (true, ⟨false, 19641842510046192⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11584848], [0, 0, 0, 10879170], [0, 0, 0, 10173492], [0, 0, 0, 9467814], [0, 0, 0, 8762136]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69305465263423599⟩), (true, ⟨false, 19182220698316316⟩)], [(false, ⟨false, 69271914012352447⟩), (false, ⟨false, 69264543901829009⟩), (false, ⟨false, 69262928488603582⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 11480290], [0, 0, 0, 10783508], [0, 0, 0, 10086727], [0, 0, 0, 9389945], [0, 0, 0, 8693163]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 68218135290274480⟩), (true, ⟨false, 18093067363335564⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2767251], [0, 0, 0, 2543970], [0, 0, 0, 2320689], [0, 0, 0, 2097408], [0, 0, 0, 1874127]⟩) (.active ⟨[0, 0, 0, 356565], [0, 0, 0, 579846], [0, 0, 0, 803127], [0, 0, 0, 1026408], [0, 0, 0, 1249689]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59363228892257000⟩), (true, ⟨false, 8168923833893447⟩)], [(false, ⟨false, 58561317623085415⟩), (false, ⟨false, 58307613420732006⟩), (false, ⟨false, 58226297906509309⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 8874493], [0, 0, 0, 8168815], [0, 0, 0, 7463136], [0, 0, 0, 6757458], [0, 0, 0, 6051780]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67871559840120823⟩), (true, ⟨false, 17629936819768120⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2745510], [0, 0, 0, 2525044], [0, 0, 0, 2304578], [0, 0, 0, 2084112], [0, 0, 0, 1863646]⟩) (.active ⟨[0, 0, 0, 371399], [0, 0, 0, 591865], [0, 0, 0, 812331], [0, 0, 0, 1032797], [0, 0, 0, 1253263]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59028727858524274⟩), (true, ⟨false, 7665955215711903⟩)], [(false, ⟨false, 58152986837637589⟩), (false, ⟨false, 57873093919523416⟩), (false, ⟨false, 57782342869179232⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward))))

private theorem ok_b0_p42_42 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_42 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_43 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74715281158864719⟩), (true, ⟨false, 108841566928303761⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3328611], [0, 0, 0, 3108145], [0, 0, 0, 2887679], [0, 0, 0, 2667212], [0, 0, 0, 2446746]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 55905], [0, 0, 0, 276371], [0, 0, 0, 496837], [0, 0, 0, 717303]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.leaf ⟨⟨[(false, ⟨false, 76606727149820876⟩), (true, ⟨false, 110523519220825720⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4194455], [0, 0, 0, 3817237], [0, 0, 0, 3440019], [0, 0, 0, 3062800], [0, 0, 0, 2903793]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 77531], [0, 0, 0, 236539]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)

private theorem ok_b0_p42_43 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_44 : SlimCountTree1011 := .split 2 t_b0_p42_42 t_b0_p42_43

private theorem ok_b0_p42_44 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_44 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_42 ok_b0_p42_43

private def t_b0_p42_45 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105667624543073447⟩), (true, ⟨false, 71098587485551526⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101748652363495984⟩), (true, ⟨false, 64079717240377647⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10879329], [0, 0, 0, 10191493], [0, 0, 0, 9503658], [0, 0, 0, 8815823], [0, 0, 0, 8127988]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105454465421636428⟩), (true, ⟨false, 70768671904550364⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101508443119995297⟩), (true, ⟨false, 63717363674728131⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105667624543073447⟩), (true, ⟨false, 71098587485551526⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2540821], [0, 0, 0, 2323186], [0, 0, 0, 2105550], [0, 0, 0, 1887915], [0, 0, 0, 1670280]⟩) (.active ⟨[0, 0, 0, 616403], [0, 0, 0, 834038], [0, 0, 0, 1051674], [0, 0, 0, 1269309], [0, 0, 0, 1486944]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101748652363495984⟩), (true, ⟨false, 64079717240377647⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8127988], [0, 0, 0, 7440153], [0, 0, 0, 6752318], [0, 0, 0, 6064482], [0, 0, 0, 5376647]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105454465421636428⟩), (true, ⟨false, 70768671904550364⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2519840], [0, 0, 0, 2305049], [0, 0, 0, 2090259], [0, 0, 0, 1875469], [0, 0, 0, 1660679]⟩) (.active ⟨[0, 0, 0, 630814], [0, 0, 0, 845604], [0, 0, 0, 1060394], [0, 0, 0, 1275185], [0, 0, 0, 1489975]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101508443119995297⟩), (true, ⟨false, 63717363674728131⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8060683], [0, 0, 0, 7381840], [0, 0, 0, 6702997], [0, 0, 0, 6024154], [0, 0, 0, 5345310]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68996593745947006⟩), (true, ⟨false, 18679716864314321⟩)], [(false, ⟨false, 68894098550807265⟩), (false, ⟨false, 68871433707539688⟩), (false, ⟨false, 68866414250903471⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53457020587968790⟩), (true, ⟨false, 36963873516935467⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3543565], [0, 0, 0, 3325930], [0, 0, 0, 3108295], [0, 0, 0, 2890659], [0, 0, 0, 2673024]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 196542], [0, 0, 0, 414177]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68641440773800760⟩), (true, ⟨false, 18134261977827226⟩)], [(false, ⟨false, 68465973294650186⟩), (false, ⟨false, 68426856920215273⟩), (false, ⟨false, 68418120524745044⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53517958076775634⟩), (true, ⟨false, 36682205705116636⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3509312], [0, 0, 0, 3294522], [0, 0, 0, 3079731], [0, 0, 0, 2864941], [0, 0, 0, 2650151]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1140], [0, 0, 0, 215930], [0, 0, 0, 430721]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67473067286883318⟩), (true, ⟨false, 17123879346064860⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2723269], [0, 0, 0, 2505634], [0, 0, 0, 2287998], [0, 0, 0, 2070363], [0, 0, 0, 1852728]⟩) (.active ⟨[0, 0, 0, 386983], [0, 0, 0, 604619], [0, 0, 0, 822254], [0, 0, 0, 1039889], [0, 0, 0, 1257525]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58641947035307144⟩), (true, ⟨false, 7120057091503855⟩)], [(false, ⟨false, 57687615792245200⟩), (false, ⟨false, 57379035800053036⟩), (false, ⟨false, 57277655132731429⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 53457020587968790⟩), (true, ⟨false, 36963873516935467⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8448075], [0, 0, 0, 7760240], [0, 0, 0, 7072405], [0, 0, 0, 6384569], [0, 0, 0, 5696734]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [787210, 0, 0, 0], [1681471, 0, 0, 0], [2575731, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67022300078726203⟩), (true, ⟨false, 16574822513068107⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58202168375403365⟩), (true, ⟨false, 6531157782309921⟩)], [(false, ⟨false, 57164456009558309⟩), (false, ⟨false, 56824460454623034⟩), (false, ⟨false, 56711083345333098⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 53517958076775634⟩), (true, ⟨false, 36682205705116636⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8375784], [0, 0, 0, 7696941], [0, 0, 0, 7018098], [0, 0, 0, 6339255], [0, 0, 0, 5660411]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [754196, 0, 0, 0], [1645828, 0, 0, 0], [2537460, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p42_45 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 4
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_46 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75208621505461606⟩), (true, ⟨false, 109088255936515570⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3296623], [0, 0, 0, 3078988], [0, 0, 0, 2861352], [0, 0, 0, 2643717], [0, 0, 0, 2426082]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 78237], [0, 0, 0, 295872], [0, 0, 0, 513508], [0, 0, 0, 731143]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75655392338075750⟩), (true, ⟨false, 109290480138967141⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3264175], [0, 0, 0, 3049385], [0, 0, 0, 2834595], [0, 0, 0, 2619804], [0, 0, 0, 2405014]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 101269], [0, 0, 0, 316060], [0, 0, 0, 530850], [0, 0, 0, 745640]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.leaf ⟨⟨[(false, ⟨false, 77591005211667615⟩), (true, ⟨false, 111030245741164955⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4122383], [0, 0, 0, 3754889], [0, 0, 0, 3387395], [0, 0, 0, 3019900], [0, 0, 0, 2851766]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 107202], [0, 0, 0, 275336]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)

private theorem ok_b0_p42_46 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 4
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_46 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_47 : SlimCountTree1011 := .split 2 t_b0_p42_45 t_b0_p42_46

private theorem ok_b0_p42_47 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 4
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_47 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_45 ok_b0_p42_46

private def t_b0_p42_48 : SlimCountTree1011 := .split 0 t_b0_p42_44 t_b0_p42_47

private theorem ok_b0_p42_48 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_48 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_7_eq pc_b0_p42_8_eq ok_b0_p42_44 ok_b0_p42_47

private def t_b0_p42_49 : SlimCountTree1011 := .split 3 t_b0_p42_41 t_b0_p42_48

private theorem ok_b0_p42_49 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_49 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_41 ok_b0_p42_48

private def t_b0_p42_50 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)) .leafJointInward))) .leafJointInward)

private theorem ok_b0_p42_50 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1359249, 8000000⟩, lamU := ⟨1812332, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_50 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_51 : SlimCountTree1011 := .split 1 t_b0_p42_49 t_b0_p42_50

private theorem ok_b0_p42_51 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_51 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1359249, 8000000⟩, lamU := ⟨1812332, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_49 ok_b0_p42_50

private def t_b0_p42_52 : SlimCountTree1011 := .split 3 t_b0_p42_36 t_b0_p42_51

private theorem ok_b0_p42_52 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_52 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_36 ok_b0_p42_51

private def t_b0_p42_53 : SlimCountTree1011 := .split 1 t_b0_p42_35 t_b0_p42_52

private theorem ok_b0_p42_53 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨453083, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_53 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_35 ok_b0_p42_52

private def t_b0_p42_54 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 133399724018433660⟩), (true, ⟨false, 133399724018433660⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134611144308347674⟩), (true, ⟨false, 134611144308347674⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 133472651345442064⟩), (true, ⟨false, 133472651345442064⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134683250971623463⟩), (true, ⟨false, 134683250971623463⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 135829074378880154⟩), (true, ⟨false, 135829074378880154⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 137053558434735860⟩), (true, ⟨false, 137053558434735860⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 137123994341792849⟩), (true, ⟨false, 137123994341792849⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 137417507470676255⟩), (true, ⟨false, 137417507470676255⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 133503135675346476⟩), (true, ⟨false, 133503135675346476⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134712834865505683⟩), (true, ⟨false, 134712834865505683⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 134699888097774901⟩), (true, ⟨false, 134699888097774901⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 137491310397561120⟩), (true, ⟨false, 137491310397561120⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p42_54 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_55 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121570272056103721⟩), (true, ⟨false, 102370257156956666⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 4709585], [0, 0, 0, 5608449], [0, 0, 0, 6507312], [0, 0, 0, 7406175], [0, 0, 0, 8305039]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 103692459529422605⟩), (true, ⟨false, 122626323693495018⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121544149180661534⟩), (true, ⟨false, 102270947917639471⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1478195], [0, 0, 0, 1761908], [0, 0, 0, 2045620], [0, 0, 0, 2329333], [0, 0, 0, 2613046]⟩) (.active ⟨[0, 0, 0, 1758829], [0, 0, 0, 1475117], [0, 0, 0, 1191405], [0, 0, 0, 907692], [0, 0, 0, 623980]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104017730811596358⟩), (true, ⟨false, 122804155169168225⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121570272056103721⟩), (true, ⟨false, 102370257156956666⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 103692459529422605⟩), (true, ⟨false, 122626323693495018⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121544149180661534⟩), (true, ⟨false, 102270947917639471⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104017730811596358⟩), (true, ⟨false, 122804155169168225⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 114580218649169342⟩), (true, ⟨false, 87378179809404149⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 2779782], [0, 0, 0, 3108139], [0, 0, 0, 3593323], [0, 0, 0, 4078507], [0, 0, 0, 4563691]⟩) (.active ⟨[0, 0, 0, 415457], [0, 0, 0, 87101], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 114504208022164322⟩), (true, ⟨false, 87204197038209912⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 2602685], [0, 0, 0, 3086686], [0, 0, 0, 3570688], [0, 0, 0, 4054689], [0, 0, 0, 4538690]⟩) (.active ⟨[0, 0, 0, 585382], [0, 0, 0, 101381], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 114580218649169342⟩), (true, ⟨false, 87378179809404149⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2675152], [0, 0, 0, 2959558], [0, 0, 0, 3243964], [0, 0, 0, 3528370], [0, 0, 0, 3812776]⟩) (.active ⟨[0, 0, 0, 520088], [0, 0, 0, 235682], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 114504208022164322⟩), (true, ⟨false, 87204197038209912⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2660497], [0, 0, 0, 2944210], [0, 0, 0, 3227922], [0, 0, 0, 3511635], [0, 0, 0, 3795347]⟩) (.active ⟨[0, 0, 0, 527570], [0, 0, 0, 243858], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 90178375226020665⟩), (true, ⟨false, 116968238255334908⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1629239], [0, 0, 0, 2195436], [0, 0, 0, 2761633], [0, 0, 0, 3327830], [0, 0, 0, 3894027]⟩) (.active ⟨[0, 0, 0, 1558828], [0, 0, 0, 992631], [0, 0, 0, 426434], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p42_55 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_55 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_56 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121475114738118571⟩), (true, ⟨false, 102128879990283349⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1465998], [0, 0, 0, 1748948], [0, 0, 0, 2031897], [0, 0, 0, 2314847], [0, 0, 0, 2597797]⟩) (.active ⟨[0, 0, 0, 1763937], [0, 0, 0, 1480988], [0, 0, 0, 1198038], [0, 0, 0, 915089], [0, 0, 0, 632139]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104298039742816418⟩), (true, ⟨false, 122938649630899280⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121363184588366117⟩), (true, ⟨false, 101944037433055917⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104533465716034401⟩), (true, ⟨false, 123029802965297302⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121475114738118571⟩), (true, ⟨false, 102128879990283349⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104298039742816418⟩), (true, ⟨false, 122938649630899280⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121363184588366117⟩), (true, ⟨false, 101944037433055917⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104533465716034401⟩), (true, ⟨false, 123029802965297302⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 114384937927813184⟩), (true, ⟨false, 86987405125544295⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1513505], [0, 0, 0, 1796454], [0, 0, 0, 2079404], [0, 0, 0, 2362354], [0, 0, 0, 2645303]⟩) (.active ⟨[0, 0, 0, 1667650], [0, 0, 0, 1384701], [0, 0, 0, 1101752], [0, 0, 0, 818802], [0, 0, 0, 535852]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 114222437305874283⟩), (true, ⟨false, 86727773162689815⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1501113], [0, 0, 0, 1783230], [0, 0, 0, 2065348], [0, 0, 0, 2347466], [0, 0, 0, 2629584]⟩) (.active ⟨[0, 0, 0, 1673389], [0, 0, 0, 1391272], [0, 0, 0, 1109154], [0, 0, 0, 827036], [0, 0, 0, 544918]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 114384937927813184⟩), (true, ⟨false, 86987405125544295⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2645303], [0, 0, 0, 2928253], [0, 0, 0, 3211203], [0, 0, 0, 3494152], [0, 0, 0, 3777102]⟩) (.active ⟨[0, 0, 0, 535852], [0, 0, 0, 252903], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 114222437305874283⟩), (true, ⟨false, 86727773162689815⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 90966406284125166⟩), (true, ⟨false, 117362139000525255⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1599948], [0, 0, 0, 2162951], [0, 0, 0, 2725955], [0, 0, 0, 3288959], [0, 0, 0, 3851963]⟩) (.active ⟨[0, 0, 0, 1574554], [0, 0, 0, 1011551], [0, 0, 0, 448547], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p42_56 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 4
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_56 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_57 : SlimCountTree1011 := .split 0 t_b0_p42_55 t_b0_p42_56

private theorem ok_b0_p42_57 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_57 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_7_eq pc_b0_p42_8_eq ok_b0_p42_55 ok_b0_p42_56

private def t_b0_p42_58 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 139890276997832308⟩), (true, ⟨false, 139890276997832308⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 115065948146793146⟩), (true, ⟨false, 87881420379265782⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90178375226020665⟩), (true, ⟨false, 116968238255334908⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 114848227640410191⟩), (true, ⟨false, 87469443521951012⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90966406284125166⟩), (true, ⟨false, 117362139000525255⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p42_58 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_58 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_59 : SlimCountTree1011 := .split 3 t_b0_p42_57 t_b0_p42_58

private theorem ok_b0_p42_59 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_59 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_57 ok_b0_p42_58

private def t_b0_p42_60 : SlimCountTree1011 := .split 1 t_b0_p42_54 t_b0_p42_59

private theorem ok_b0_p42_60 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_60 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_54 ok_b0_p42_59

private def t_b0_p42_61 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)

private theorem ok_b0_p42_61 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_61 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_62 : SlimCountTree1011 := .split 3 t_b0_p42_60 t_b0_p42_61

private theorem ok_b0_p42_62 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_62 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_60 ok_b0_p42_61

private def t_b0_p42_63 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105962831453301065⟩), (true, ⟨false, 71629867661312079⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1688274], [0, 0, 0, 1865807], [0, 0, 0, 2150213], [0, 0, 0, 2434619], [0, 0, 0, 2719025]⟩) (.active ⟨[0, 0, 0, 1482858], [0, 0, 0, 1305325], [0, 0, 0, 1020919], [0, 0, 0, 736513], [0, 0, 0, 452107]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76777573868296647⟩), (true, ⟨false, 28261353569920682⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1832651], [0, 0, 0, 1990834], [0, 0, 0, 2275240], [0, 0, 0, 2559646], [0, 0, 0, 2844052]⟩) (.active ⟨[0, 0, 0, 1314675], [0, 0, 0, 1156491], [0, 0, 0, 872085], [0, 0, 0, 587679], [0, 0, 0, 303273]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60963659927944396⟩), (true, ⟨false, 45301631025974816⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105837087834671167⟩), (true, ⟨false, 71385640423626962⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1679481], [0, 0, 0, 1853313], [0, 0, 0, 2137026], [0, 0, 0, 2420738], [0, 0, 0, 2704451]⟩) (.active ⟨[0, 0, 0, 1484568], [0, 0, 0, 1310736], [0, 0, 0, 1027023], [0, 0, 0, 743311], [0, 0, 0, 459598]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76495123646522210⟩), (true, ⟨false, 27840003742451615⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1822572], [0, 0, 0, 1978646], [0, 0, 0, 2262359], [0, 0, 0, 2546071], [0, 0, 0, 2829784]⟩) (.active ⟨[0, 0, 0, 1317760], [0, 0, 0, 1161685], [0, 0, 0, 877972], [0, 0, 0, 594260], [0, 0, 0, 310547]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61120621624953061⟩), (true, ⟨false, 45133418968204490⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 84497220609641997⟩), (true, ⟨false, 38686758478935355⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69624476108734157⟩), (true, ⟨false, 54616644996650738⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76777573868296647⟩), (true, ⟨false, 28261353569920682⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60963659927944396⟩), (true, ⟨false, 45301631025974816⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 84265115441892372⟩), (true, ⟨false, 38309273267699728⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69772402375864508⟩), (true, ⟨false, 54469838492704418⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76495123646522210⟩), (true, ⟨false, 27840003742451615⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61120621624953061⟩), (true, ⟨false, 45133418968204490⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69608384958819513⟩), (true, ⟨false, 19641842510046192⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 3205953], [0, 0, 0, 3477980], [0, 0, 0, 3963164], [0, 0, 0, 4448348], [0, 0, 0, 4933532]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69305465263423599⟩), (true, ⟨false, 19182220698316316⟩)], [(false, ⟨false, 69271914012352447⟩), (false, ⟨false, 69264543901829009⟩), (false, ⟨false, 69262928488603582⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 3187931], [0, 0, 0, 3457387], [0, 0, 0, 3941388], [0, 0, 0, 4425389], [0, 0, 0, 4909390]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69608384958819513⟩), (true, ⟨false, 19641842510046192⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2891946], [0, 0, 0, 3176352], [0, 0, 0, 3460758], [0, 0, 0, 3745164], [0, 0, 0, 4029570]⟩) (.active ⟨[0, 0, 0, 208650], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69305465263423599⟩), (true, ⟨false, 19182220698316316⟩)], [(false, ⟨false, 69271914012352447⟩), (false, ⟨false, 69264543901829009⟩), (false, ⟨false, 69262928488603582⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 2877795], [0, 0, 0, 3161507], [0, 0, 0, 3445220], [0, 0, 0, 3728932], [0, 0, 0, 4012645]⟩) (.active ⟨[0, 0, 0, 215980], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))))

private theorem ok_b0_p42_63 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_63 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_64 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 76606727149820876⟩), (true, ⟨false, 110523519220825720⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 2903793], [0, 0, 0, 3386746], [0, 0, 0, 3869700], [0, 0, 0, 4352653], [0, 0, 0, 4835607]⟩) (.active ⟨[0, 0, 0, 236539], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 76156104242031668⟩), (true, ⟨false, 110070787487148074⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2831119], [0, 0, 0, 3114831], [0, 0, 0, 3398544], [0, 0, 0, 3682256], [0, 0, 0, 3965969]⟩) (.active ⟨[0, 0, 0, 309213], [0, 0, 0, 25500], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward)

private theorem ok_b0_p42_64 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_64 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_65 : SlimCountTree1011 := .split 2 t_b0_p42_63 t_b0_p42_64

private theorem ok_b0_p42_65 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_65 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_63 ok_b0_p42_64

private def t_b0_p42_66 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105667624543073447⟩), (true, ⟨false, 71098587485551526⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1670280], [0, 0, 0, 1840480], [0, 0, 0, 2123430], [0, 0, 0, 2406380], [0, 0, 0, 2689329]⟩) (.active ⟨[0, 0, 0, 1486944], [0, 0, 0, 1316744], [0, 0, 0, 1033794], [0, 0, 0, 750844], [0, 0, 0, 467895]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76164639225092837⟩), (true, ⟨false, 27375733349324458⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1812062], [0, 0, 0, 1966101], [0, 0, 0, 2249051], [0, 0, 0, 2532001], [0, 0, 0, 2814950]⟩) (.active ⟨[0, 0, 0, 1321529], [0, 0, 0, 1167489], [0, 0, 0, 884540], [0, 0, 0, 601590], [0, 0, 0, 318640]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61228661965065316⟩), (true, ⟨false, 44920673646169842⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105454465421636428⟩), (true, ⟨false, 70768671904550364⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1660679], [0, 0, 0, 1827319], [0, 0, 0, 2109436], [0, 0, 0, 2391554], [0, 0, 0, 2673672]⟩) (.active ⟨[0, 0, 0, 1489975], [0, 0, 0, 1323335], [0, 0, 0, 1041217], [0, 0, 0, 759099], [0, 0, 0, 476982]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 75786003373137127⟩), (true, ⟨false, 26868476733076452⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61287926992870233⟩), (true, ⟨false, 44663339968148949⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105667624543073447⟩), (true, ⟨false, 71098587485551526⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2689329], [0, 0, 0, 2972279], [0, 0, 0, 3255229], [0, 0, 0, 3538178], [0, 0, 0, 3821128]⟩) (.active ⟨[0, 0, 0, 467895], [0, 0, 0, 184945], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101748652363495984⟩), (true, ⟨false, 64079717240377647⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2714489], [0, 0, 0, 2997439], [0, 0, 0, 3280389], [0, 0, 0, 3563338], [0, 0, 0, 3846288]⟩) (.active ⟨[0, 0, 0, 419102], [0, 0, 0, 136152], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105454465421636428⟩), (true, ⟨false, 70768671904550364⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2673672], [0, 0, 0, 2955790], [0, 0, 0, 3237908], [0, 0, 0, 3520026], [0, 0, 0, 3802143]⟩) (.active ⟨[0, 0, 0, 476982], [0, 0, 0, 194864], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101508443119995297⟩), (true, ⟨false, 63717363674728131⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2698857], [0, 0, 0, 2980975], [0, 0, 0, 3263093], [0, 0, 0, 3545211], [0, 0, 0, 3827328]⟩) (.active ⟨[0, 0, 0, 428245], [0, 0, 0, 146128], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68996593745947006⟩), (true, ⟨false, 18679716864314321⟩)], [(false, ⟨false, 68894098550807265⟩), (false, ⟨false, 68871433707539688⟩), (false, ⟨false, 68866414250903471⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 3169164], [0, 0, 0, 3436185], [0, 0, 0, 3918884], [0, 0, 0, 4401584], [0, 0, 0, 4884283]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52043059680047803⟩), (true, ⟨false, 35514969734932529⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68641440773800760⟩), (true, ⟨false, 18134261977827226⟩)], [(false, ⟨false, 68465973294650186⟩), (false, ⟨false, 68426856920215273⟩), (false, ⟨false, 68418120524745044⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 1846278], [0, 0, 0, 2001456], [0, 0, 0, 2283574], [0, 0, 0, 2565692], [0, 0, 0, 2847810]⟩) (.active ⟨[0, 0, 0, 1234594], [0, 0, 0, 1079414], [0, 0, 0, 797296], [0, 0, 0, 515178], [0, 0, 0, 233061]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52107814864544194⟩), (true, ⟨false, 35234182330549873⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68996593745947006⟩), (true, ⟨false, 18679716864314321⟩)], [(false, ⟨false, 68894098550807265⟩), (false, ⟨false, 68871433707539688⟩), (false, ⟨false, 68866414250903471⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 2863077], [0, 0, 0, 3146027], [0, 0, 0, 3428977], [0, 0, 0, 3711926], [0, 0, 0, 3994876]⟩) (.active ⟨[0, 0, 0, 224123], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53457020587968790⟩), (true, ⟨false, 36963873516935467⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2923586], [0, 0, 0, 3206535], [0, 0, 0, 3489485], [0, 0, 0, 3772435], [0, 0, 0, 4055384]⟩) (.active ⟨[0, 0, 0, 163614], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68641440773800760⟩), (true, ⟨false, 18134261977827226⟩)], [(false, ⟨false, 68465973294650186⟩), (false, ⟨false, 68426856920215273⟩), (false, ⟨false, 68418120524745044⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 2847810], [0, 0, 0, 3129928], [0, 0, 0, 3412046], [0, 0, 0, 3694163], [0, 0, 0, 3976281]⟩) (.active ⟨[0, 0, 0, 233061], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53517958076775634⟩), (true, ⟨false, 36682205705116636⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2906147], [0, 0, 0, 3188264], [0, 0, 0, 3470382], [0, 0, 0, 3752500], [0, 0, 0, 4034618]⟩) (.active ⟨[0, 0, 0, 174724], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p42_66 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 4
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_66 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_67 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 77591005211667615⟩), (true, ⟨false, 111030245741164955⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 5283249], [0, 0, 0, 6172934], [0, 0, 0, 7062619], [0, 0, 0, 7952304], [0, 0, 0, 8841989]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 76644218659150165⟩), (true, ⟨false, 110316858905407951⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2813067], [0, 0, 0, 3096017], [0, 0, 0, 3378966], [0, 0, 0, 3661916], [0, 0, 0, 3944866]⟩) (.active ⟨[0, 0, 0, 320524], [0, 0, 0, 37574], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77085815652313834⟩), (true, ⟨false, 110518399841638391⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2794476], [0, 0, 0, 3076594], [0, 0, 0, 3358711], [0, 0, 0, 3640829], [0, 0, 0, 3922947]⟩) (.active ⟨[0, 0, 0, 332627], [0, 0, 0, 50509], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward)

private theorem ok_b0_p42_67 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 4
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_67 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_68 : SlimCountTree1011 := .split 2 t_b0_p42_66 t_b0_p42_67

private theorem ok_b0_p42_68 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 4
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_68 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_66 ok_b0_p42_67

private def t_b0_p42_69 : SlimCountTree1011 := .split 0 t_b0_p42_65 t_b0_p42_68

private theorem ok_b0_p42_69 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_69 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_7_eq pc_b0_p42_8_eq ok_b0_p42_65 ok_b0_p42_68

private def t_b0_p42_70 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105962831453301065⟩), (true, ⟨false, 71629867661312079⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102096851356214771⟩), (true, ⟨false, 64675844933053677⟩)], [], (.normalized 20 (.active ⟨[0, 0, 0, 1589962], [0, 0, 0, 1706455], [0, 0, 0, 1822948], [0, 0, 0, 1939440], [0, 0, 0, 2055933]⟩) (.active ⟨[0, 0, 0, 1557363], [0, 0, 0, 1440870], [0, 0, 0, 1324378], [0, 0, 0, 1207885], [0, 0, 0, 1091392]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105837087834671167⟩), (true, ⟨false, 71385640423626962⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101944795009635326⟩), (true, ⟨false, 64399196127579319⟩)], [], (.normalized 20 (.active ⟨[0, 0, 0, 1582871], [0, 0, 0, 1699080], [0, 0, 0, 1815289], [0, 0, 0, 1931497], [0, 0, 0, 2047706]⟩) (.active ⟨[0, 0, 0, 1557460], [0, 0, 0, 1441251], [0, 0, 0, 1325043], [0, 0, 0, 1208834], [0, 0, 0, 1092625]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 107739040055105701⟩), (true, ⟨false, 73596321200379801⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69608384958819513⟩), (true, ⟨false, 19641842510046192⟩)], [], (.normalized 20 (.active ⟨[0, 0, 0, 1650512], [0, 0, 0, 1767005], [0, 0, 0, 1883498], [0, 0, 0, 1999990], [0, 0, 0, 2116483]⟩) (.active ⟨[0, 0, 0, 1450084], [0, 0, 0, 1333592], [0, 0, 0, 1217099], [0, 0, 0, 1100606], [0, 0, 0, 984114]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69305465263423599⟩), (true, ⟨false, 19182220698316316⟩)], [(false, ⟨false, 69271914012352447⟩), (false, ⟨false, 69264543901829009⟩), (false, ⟨false, 69262928488603582⟩)], (.normalized 20 (.active ⟨[0, 0, 0, 1643580], [0, 0, 0, 1759788], [0, 0, 0, 1875997], [0, 0, 0, 1992206], [0, 0, 0, 2108414]⟩) (.active ⟨[0, 0, 0, 1450195], [0, 0, 0, 1333986], [0, 0, 0, 1217778], [0, 0, 0, 1101569], [0, 0, 0, 985360]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69608384958819513⟩), (true, ⟨false, 19641842510046192⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.leaf ⟨⟨[(false, ⟨false, 99177524128204334⟩), (true, ⟨false, 59024817641423242⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 3 (.split 0 .leafJointInward (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74715281158864719⟩), (true, ⟨false, 108841566928303761⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.leaf ⟨⟨[(false, ⟨false, 76606727149820876⟩), (true, ⟨false, 110523519220825720⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward))

private theorem ok_b0_p42_70 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 4
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_70 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_71 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 106906511398032693⟩), (true, ⟨false, 72522025347108653⟩)], [], (.normalized 18 (.active ⟨[0, 0, 0, 2388575], [0, 0, 0, 2565219], [0, 0, 0, 2741863], [0, 0, 0, 2918507], [0, 0, 0, 3095151]⟩) (.active ⟨[0, 0, 0, 745017], [0, 0, 0, 568373], [0, 0, 0, 391729], [0, 0, 0, 215085], [0, 0, 0, 38440]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 106691826455845014⟩), (true, ⟨false, 72193824500608094⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3807035], [0, 0, 0, 4089152], [0, 0, 0, 4371270], [0, 0, 0, 4653388], [0, 0, 0, 4935506]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 107419047251859533⟩), (true, ⟨false, 73048139685179437⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68996593745947006⟩), (true, ⟨false, 18679716864314321⟩)], [(false, ⟨false, 68894098550807265⟩), (false, ⟨false, 68871433707539688⟩), (false, ⟨false, 68866414250903471⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53457020587968790⟩), (true, ⟨false, 36963873516935467⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68641440773800760⟩), (true, ⟨false, 18134261977827226⟩)], [(false, ⟨false, 68465973294650186⟩), (false, ⟨false, 68426856920215273⟩), (false, ⟨false, 68418120524745044⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53517958076775634⟩), (true, ⟨false, 36682205705116636⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 98952313118796305⟩), (true, ⟨false, 58676423059762173⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 98682527151587568⟩), (true, ⟨false, 58285164878678949⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75208621505461606⟩), (true, ⟨false, 109088255936515570⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75655392338075750⟩), (true, ⟨false, 109290480138967141⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.leaf ⟨⟨[(false, ⟨false, 77591005211667615⟩), (true, ⟨false, 111030245741164955⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward))

private theorem ok_b0_p42_71 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 4
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_71 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_72 : SlimCountTree1011 := .split 0 t_b0_p42_70 t_b0_p42_71

private theorem ok_b0_p42_72 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_72 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_7_eq pc_b0_p42_8_eq ok_b0_p42_70 ok_b0_p42_71

private def t_b0_p42_73 : SlimCountTree1011 := .split 3 t_b0_p42_69 t_b0_p42_72

private theorem ok_b0_p42_73 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_73 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_69 ok_b0_p42_72

private def t_b0_p42_74 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 .leafJointInward (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)) .leafJointInward))) .leafJointInward)

private theorem ok_b0_p42_74 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1359249, 8000000⟩, lamU := ⟨1812332, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_74 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_75 : SlimCountTree1011 := .split 1 t_b0_p42_73 t_b0_p42_74

private theorem ok_b0_p42_75 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_75 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1359249, 8000000⟩, lamU := ⟨1812332, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_73 ok_b0_p42_74

private def t_b0_p42_76 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 147471322565486671⟩), (true, ⟨false, 147471322565486671⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 147529016148627446⟩), (true, ⟨false, 147529016148627446⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 110244557264467901⟩), (true, ⟨false, 76449047254006036⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76606727149820876⟩), (true, ⟨false, 110523519220825720⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 109918440159042568⟩), (true, ⟨false, 75907309945717237⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 77591005211667615⟩), (true, ⟨false, 111030245741164955⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)))) (.split 2 (.split 3 (.split 0 .leafJointInward (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89053396906352587⟩), (true, ⟨false, 43711734589482234⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward))) .leafJointInward))

private theorem ok_b0_p42_76 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_76 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_77 : SlimCountTree1011 := .split 3 t_b0_p42_75 t_b0_p42_76

private theorem ok_b0_p42_77 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_77 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_75 ok_b0_p42_76

private def t_b0_p42_78 : SlimCountTree1011 := .split 1 t_b0_p42_62 t_b0_p42_77

private theorem ok_b0_p42_78 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨453083, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_78 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_62 ok_b0_p42_77

private def t_b0_p42_79 : SlimCountTree1011 := .split 3 t_b0_p42_53 t_b0_p42_78

private theorem ok_b0_p42_79 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨453083, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_79 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨453083, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨453083, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_53 ok_b0_p42_78

private def t_b0_p42_80 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p42_80 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 2000000⟩, lamU := ⟨906166, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_80 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_81 : SlimCountTree1011 := .split 1 t_b0_p42_79 t_b0_p42_80

private theorem ok_b0_p42_81 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 4
      specTight_b0_p42.rootBoxShift t_b0_p42_81 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨453083, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 2000000⟩, lamU := ⟨906166, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_79 ok_b0_p42_80

private def t_b0_p42_82 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 143098760762856435⟩), (true, ⟨false, 143098760762856435⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90178375226020665⟩), (true, ⟨false, 116968238255334908⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90966406284125166⟩), (true, ⟨false, 117362139000525255⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))))))

private theorem ok_b0_p42_82 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_82 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_83 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p42_83 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_83 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_84 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 134971206042842186⟩), (true, ⟨false, 134971206042842186⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134971206042842186⟩), (true, ⟨false, 134971206042842186⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 135829074378880154⟩), (true, ⟨false, 135829074378880154⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 137053558434735860⟩), (true, ⟨false, 137053558434735860⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 135900351538246715⟩), (true, ⟨false, 135900351538246715⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 137123994829490281⟩), (true, ⟨false, 137123994829490281⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 137417507470676255⟩), (true, ⟨false, 137417507470676255⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 135048787517434318⟩), (true, ⟨false, 135048787517434318⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 134712833498145269⟩), (true, ⟨false, 134712833498145269⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 133491173640456897⟩), (true, ⟨false, 133491173640456897⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134699889465094936⟩), (true, ⟨false, 134699889465094936⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 135929018999579474⟩), (true, ⟨false, 135929018999579474⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 137151737228568130⟩), (true, ⟨false, 137151737228568130⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 135915076762878432⟩), (true, ⟨false, 135915076762878432⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 137136785631969408⟩), (true, ⟨false, 137136785631969408⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 137491310397561120⟩), (true, ⟨false, 137491310397561120⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p42_84 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_84 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_85 : SlimCountTree1011 := .split 3 t_b0_p42_83 t_b0_p42_84

private theorem ok_b0_p42_85 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_85 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_83 ok_b0_p42_84

private def t_b0_p42_86 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 139890276997832308⟩), (true, ⟨false, 139890276997832308⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121570272056103721⟩), (true, ⟨false, 102370257156956666⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 103692459529422605⟩), (true, ⟨false, 122626323693495018⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9094385], [0, 0, 0, 8608536], [0, 0, 0, 8122687], [0, 0, 0, 7636838], [0, 0, 0, 7150989]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121544149180661534⟩), (true, ⟨false, 102270947917639471⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 102681673457415754⟩), (true, ⟨false, 121587791812008688⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 95444946186570677⟩), (true, ⟨false, 118491503410688899⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5350925], [0, 0, 0, 5066744], [0, 0, 0, 4782563], [0, 0, 0, 4498382], [0, 0, 0, 4214202]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 2 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 114580218649169342⟩), (true, ⟨false, 87378179809404149⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 113276117767482023⟩), (true, ⟨false, 85828441121186824⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109610173336529197⟩), (true, ⟨false, 78526472815636456⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 115065948146793146⟩), (true, ⟨false, 87881420379265782⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87937154368026347⟩), (true, ⟨false, 115104565076463557⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 65085332331968677⟩), (true, ⟨false, 79261450725505095⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52562760342647816⟩), (true, ⟨false, 95620897759489207⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88376318881042189⟩), (true, ⟨false, 115338149637265793⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 65509750802932989⟩), (true, ⟨false, 79369821109607074⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53239541358135227⟩), (true, ⟨false, 95991607194381750⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 89332232862612873⟩), (true, ⟨false, 116326678995402053⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9180624], [0, 0, 0, 8694775], [0, 0, 0, 8208926], [0, 0, 0, 7723078], [0, 0, 0, 7237229]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88376318881042189⟩), (true, ⟨false, 115338149637265793⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5376167], [0, 0, 0, 5091986], [0, 0, 0, 4807805], [0, 0, 0, 4523624], [0, 0, 0, 4239444]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81468649343957490⟩), (true, ⟨false, 112123248220105808⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5401619], [0, 0, 0, 5117438], [0, 0, 0, 4833257], [0, 0, 0, 4549077], [0, 0, 0, 4264896]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_b0_p42_86 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_86 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_87 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 139960202872091739⟩), (true, ⟨false, 139960202872091739⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121475114738118571⟩), (true, ⟨false, 102128879990283349⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 102965316112913025⟩), (true, ⟨false, 121722987130389249⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 95784658153508605⟩), (true, ⟨false, 118653757397285977⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5352387], [0, 0, 0, 5068891], [0, 0, 0, 4785396], [0, 0, 0, 4501900], [0, 0, 0, 4218405]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121363184588366117⟩), (true, ⟨false, 101944037433055917⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 103204080193957231⟩), (true, ⟨false, 121814924969245912⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 96079006902646701⟩), (true, ⟨false, 118772497184189892⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5352506], [0, 0, 0, 5069765], [0, 0, 0, 4787024], [0, 0, 0, 4504284], [0, 0, 0, 4221543]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 113158214585876176⟩), (true, ⟨false, 85610471933886429⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109466733907925112⟩), (true, ⟨false, 78273229525002939⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 112997146158050557⟩), (true, ⟨false, 85349684016835679⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109279891831536949⟩), (true, ⟨false, 77977139229143794⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 114848227640410191⟩), (true, ⟨false, 87469443521951012⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88769570135860923⟩), (true, ⟨false, 115527938625021679⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 65887120566527713⟩), (true, ⟨false, 79433620500693117⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53868496264227032⟩), (true, ⟨false, 96316815955999952⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 89117020208681432⟩), (true, ⟨false, 115673936146174699⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 66217600765726760⟩), (true, ⟨false, 79452851026755474⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54449812426979682⟩), (true, ⟨false, 96596571806227194⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88769570135860923⟩), (true, ⟨false, 115527938625021679⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5377450], [0, 0, 0, 5093955], [0, 0, 0, 4810459], [0, 0, 0, 4526964], [0, 0, 0, 4243468]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81913065643235297⟩), (true, ⟨false, 112341144509707759⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5402721], [0, 0, 0, 5119226], [0, 0, 0, 4835730], [0, 0, 0, 4552235], [0, 0, 0, 4268739]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 89117020208681432⟩), (true, ⟨false, 115673936146174699⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5377387], [0, 0, 0, 5094646], [0, 0, 0, 4811905], [0, 0, 0, 4529165], [0, 0, 0, 4246424]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82311278305846789⟩), (true, ⟨false, 112514934545528250⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5402473], [0, 0, 0, 5119732], [0, 0, 0, 4836991], [0, 0, 0, 4554250], [0, 0, 0, 4271510]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_b0_p42_87 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_87 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_88 : SlimCountTree1011 := .split 0 t_b0_p42_86 t_b0_p42_87

private theorem ok_b0_p42_88 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_88 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_7_eq pc_b0_p42_8_eq ok_b0_p42_86 ok_b0_p42_87

private def t_b0_p42_89 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121570272056103721⟩), (true, ⟨false, 102370257156956666⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 103692459529422605⟩), (true, ⟨false, 122626323693495018⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121544149180661534⟩), (true, ⟨false, 102270947917639471⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104017730811596358⟩), (true, ⟨false, 122804155169168225⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 139890276997832308⟩), (true, ⟨false, 139890276997832308⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 115065948146793146⟩), (true, ⟨false, 87881420379265782⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90178375226020665⟩), (true, ⟨false, 116968238255334908⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4242386], [0, 0, 0, 3674480], [0, 0, 0, 3106574], [0, 0, 0, 2538668], [0, 0, 0, 1970761]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 81494], [0, 0, 0, 649400], [0, 0, 0, 1217306]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121475114738118571⟩), (true, ⟨false, 102128879990283349⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104298039742816418⟩), (true, ⟨false, 122938649630899280⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121363184588366117⟩), (true, ⟨false, 101944037433055917⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104533465716034401⟩), (true, ⟨false, 123029802965297302⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4204838], [0, 0, 0, 3922097], [0, 0, 0, 3639356], [0, 0, 0, 3356616], [0, 0, 0, 3073875]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 149236]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 139960202872091739⟩), (true, ⟨false, 139960202872091739⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 114848227640410191⟩), (true, ⟨false, 87469443521951012⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90966406284125166⟩), (true, ⟨false, 117362139000525255⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4251376], [0, 0, 0, 3686042], [0, 0, 0, 3120709], [0, 0, 0, 2555376], [0, 0, 0, 1990043]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 53793], [0, 0, 0, 619126], [0, 0, 0, 1184459]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p42_89 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_89 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_90 : SlimCountTree1011 := .split 3 t_b0_p42_88 t_b0_p42_89

private theorem ok_b0_p42_90 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_90 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_88 ok_b0_p42_89

private def t_b0_p42_91 : SlimCountTree1011 := .split 1 t_b0_p42_85 t_b0_p42_90

private theorem ok_b0_p42_91 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_91 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨453083, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 8000000⟩, lamU := ⟨906166, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_85 ok_b0_p42_90

private def t_b0_p42_92 : SlimCountTree1011 := .split 3 t_b0_p42_82 t_b0_p42_91

private theorem ok_b0_p42_92 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_92 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_82 ok_b0_p42_91

private def t_b0_p42_93 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 99947523792851942⟩), (true, ⟨false, 59918317658801793⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99947523792851942⟩), (true, ⟨false, 59918317658801793⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76606727149820876⟩), (true, ⟨false, 110523519220825720⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)) (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 99520330194018321⟩), (true, ⟨false, 59244814115075500⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99520330194018321⟩), (true, ⟨false, 59244814115075500⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77591005211667615⟩), (true, ⟨false, 111030245741164955⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)))

private theorem ok_b0_p42_93 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_93 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_94 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 107739040055105701⟩), (true, ⟨false, 73596321200379801⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105962831453301065⟩), (true, ⟨false, 71629867661312079⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76777573868296647⟩), (true, ⟨false, 28261353569920682⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60963659927944396⟩), (true, ⟨false, 45301631025974816⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105837087834671167⟩), (true, ⟨false, 71385640423626962⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76495123646522210⟩), (true, ⟨false, 27840003742451615⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61120621624953061⟩), (true, ⟨false, 45133418968204490⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69608384958819513⟩), (true, ⟨false, 19641842510046192⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69305465263423599⟩), (true, ⟨false, 19182220698316316⟩)], [(false, ⟨false, 69271914012352447⟩), (false, ⟨false, 69264543901829009⟩), (false, ⟨false, 69262928488603582⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69608384958819513⟩), (true, ⟨false, 19641842510046192⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69305465263423599⟩), (true, ⟨false, 19182220698316316⟩)], [(false, ⟨false, 69271914012352447⟩), (false, ⟨false, 69264543901829009⟩), (false, ⟨false, 69262928488603582⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 76606727149820876⟩), (true, ⟨false, 110523519220825720⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 .leafJointInward (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74715281158864719⟩), (true, ⟨false, 108841566928303761⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))) .leafJointInward))

private theorem ok_b0_p42_94 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_94 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_95 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 107419047251859533⟩), (true, ⟨false, 73048139685179437⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105667624543073447⟩), (true, ⟨false, 71098587485551526⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76164639225092837⟩), (true, ⟨false, 27375733349324458⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61228661965065316⟩), (true, ⟨false, 44920673646169842⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105454465421636428⟩), (true, ⟨false, 70768671904550364⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 75786003373137127⟩), (true, ⟨false, 26868476733076452⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61287926992870233⟩), (true, ⟨false, 44663339968148949⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68996593745947006⟩), (true, ⟨false, 18679716864314321⟩)], [(false, ⟨false, 68894098550807265⟩), (false, ⟨false, 68871433707539688⟩), (false, ⟨false, 68866414250903471⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53457020587968790⟩), (true, ⟨false, 36963873516935467⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68641440773800760⟩), (true, ⟨false, 18134261977827226⟩)], [(false, ⟨false, 68465973294650186⟩), (false, ⟨false, 68426856920215273⟩), (false, ⟨false, 68418120524745044⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53517958076775634⟩), (true, ⟨false, 36682205705116636⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68996593745947006⟩), (true, ⟨false, 18679716864314321⟩)], [(false, ⟨false, 68894098550807265⟩), (false, ⟨false, 68871433707539688⟩), (false, ⟨false, 68866414250903471⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52043059680047803⟩), (true, ⟨false, 35514969734932529⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 8010951], [0, 0, 0, 7727455], [0, 0, 0, 7443959], [0, 0, 0, 7160464], [0, 0, 0, 6876968]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68641440773800760⟩), (true, ⟨false, 18134261977827226⟩)], [(false, ⟨false, 68465973294650186⟩), (false, ⟨false, 68426856920215273⟩), (false, ⟨false, 68418120524745044⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52107814864544194⟩), (true, ⟨false, 35234182330549873⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 8005514], [0, 0, 0, 7722774], [0, 0, 0, 7440033], [0, 0, 0, 7157292], [0, 0, 0, 6874552]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 77591005211667615⟩), (true, ⟨false, 111030245741164955⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75208621505461606⟩), (true, ⟨false, 109088255936515570⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75655392338075750⟩), (true, ⟨false, 109290480138967141⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))) .leafJointInward))

private theorem ok_b0_p42_95 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_95 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_96 : SlimCountTree1011 := .split 0 t_b0_p42_94 t_b0_p42_95

private theorem ok_b0_p42_96 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_96 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_7_eq pc_b0_p42_8_eq ok_b0_p42_94 ok_b0_p42_95

private def t_b0_p42_97 : SlimCountTree1011 := .split 3 t_b0_p42_93 t_b0_p42_96

private theorem ok_b0_p42_97 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_97 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_93 ok_b0_p42_96

private def t_b0_p42_98 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 .leafJointInward (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)) .leafJointInward))) .leafJointInward)

private theorem ok_b0_p42_98 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1359249, 8000000⟩, lamU := ⟨1812332, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_98 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_99 : SlimCountTree1011 := .split 1 t_b0_p42_97 t_b0_p42_98

private theorem ok_b0_p42_99 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_99 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1359249, 8000000⟩, lamU := ⟨1812332, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_97 ok_b0_p42_98

private def t_b0_p42_100 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105962831453301065⟩), (true, ⟨false, 71629867661312079⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21207327], [0, 0, 0, 20307232], [0, 0, 0, 19407137], [0, 0, 0, 18507042], [0, 0, 0, 17606947]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102096851356214771⟩), (true, ⟨false, 64675844933053677⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11515819], [0, 0, 0, 11029970], [0, 0, 0, 10544121], [0, 0, 0, 10058272], [0, 0, 0, 9572423]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105837087834671167⟩), (true, ⟨false, 71385640423626962⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21212425], [0, 0, 0, 20314273], [0, 0, 0, 19416121], [0, 0, 0, 18517969], [0, 0, 0, 17619818]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76495123646522210⟩), (true, ⟨false, 27840003742451615⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61120621624953061⟩), (true, ⟨false, 45133418968204490⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 107739040055105701⟩), (true, ⟨false, 73596321200379801⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9509921], [0, 0, 0, 9025509], [0, 0, 0, 8541098], [0, 0, 0, 8056686], [0, 0, 0, 7572275]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69608384958819513⟩), (true, ⟨false, 19641842510046192⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69305465263423599⟩), (true, ⟨false, 19182220698316316⟩)], [(false, ⟨false, 69271914012352447⟩), (false, ⟨false, 69264543901829009⟩), (false, ⟨false, 69262928488603582⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 99358147143253261⟩), (true, ⟨false, 59330391199469195⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9651790], [0, 0, 0, 9165941], [0, 0, 0, 8680092], [0, 0, 0, 8194243], [0, 0, 0, 7708394]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69305465263423599⟩), (true, ⟨false, 19182220698316316⟩)], [(false, ⟨false, 69271914012352447⟩), (false, ⟨false, 69264543901829009⟩), (false, ⟨false, 69262928488603582⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))))

private theorem ok_b0_p42_100 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_100 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_101 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 56249162138565921⟩), (true, ⟨false, 71478680614197409⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 6711377], [0, 0, 0, 6427196], [0, 0, 0, 6143016], [0, 0, 0, 5858835], [0, 0, 0, 5574654]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74715281158864719⟩), (true, ⟨false, 108841566928303761⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5427302], [0, 0, 0, 5143121], [0, 0, 0, 4858941], [0, 0, 0, 4574760], [0, 0, 0, 4290579]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))) .leafJointInward)

private theorem ok_b0_p42_101 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_101 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_102 : SlimCountTree1011 := .split 2 t_b0_p42_100 t_b0_p42_101

private theorem ok_b0_p42_102 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_7 specTight_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_102 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_100 ok_b0_p42_101

private def t_b0_p42_103 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105667624543073447⟩), (true, ⟨false, 71098587485551526⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21212174], [0, 0, 0, 20316188], [0, 0, 0, 19420202], [0, 0, 0, 18524216], [0, 0, 0, 17628230]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76164639225092837⟩), (true, ⟨false, 27375733349324458⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61228661965065316⟩), (true, ⟨false, 44920673646169842⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105454465421636428⟩), (true, ⟨false, 70768671904550364⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11446790], [0, 0, 0, 10964447], [0, 0, 0, 10482103], [0, 0, 0, 9999760], [0, 0, 0, 9517417]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 75786003373137127⟩), (true, ⟨false, 26868476733076452⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61287926992870233⟩), (true, ⟨false, 44663339968148949⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 85257950558720365⟩), (true, ⟨false, 39388656965634425⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71178323360080181⟩), (true, ⟨false, 55637800431391815⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105454465421636428⟩), (true, ⟨false, 70768671904550364⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101508443119995297⟩), (true, ⟨false, 63717363674728131⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68996593745947006⟩), (true, ⟨false, 18679716864314321⟩)], [(false, ⟨false, 68894098550807265⟩), (false, ⟨false, 68871433707539688⟩), (false, ⟨false, 68866414250903471⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53457020587968790⟩), (true, ⟨false, 36963873516935467⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 6883874], [0, 0, 0, 6600379], [0, 0, 0, 6316883], [0, 0, 0, 6033387], [0, 0, 0, 5749892]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68641440773800760⟩), (true, ⟨false, 18134261977827226⟩)], [(false, ⟨false, 68465973294650186⟩), (false, ⟨false, 68426856920215273⟩), (false, ⟨false, 68418120524745044⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53517958076775634⟩), (true, ⟨false, 36682205705116636⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 6881434], [0, 0, 0, 6598693], [0, 0, 0, 6315952], [0, 0, 0, 6033212], [0, 0, 0, 5750471]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68996593745947006⟩), (true, ⟨false, 18679716864314321⟩)], [(false, ⟨false, 68894098550807265⟩), (false, ⟨false, 68871433707539688⟩), (false, ⟨false, 68866414250903471⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53457020587968790⟩), (true, ⟨false, 36963873516935467⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68641440773800760⟩), (true, ⟨false, 18134261977827226⟩)], [(false, ⟨false, 68465973294650186⟩), (false, ⟨false, 68426856920215273⟩), (false, ⟨false, 68418120524745044⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53517958076775634⟩), (true, ⟨false, 36682205705116636⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p42_103 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_103 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_104 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 56669749995732232⟩), (true, ⟨false, 71551894620363660⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 6709882], [0, 0, 0, 6426386], [0, 0, 0, 6142890], [0, 0, 0, 5859395], [0, 0, 0, 5575899]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) .leafJointInward) (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 57042644842971109⟩), (true, ⟨false, 71579834929905995⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 6706716], [0, 0, 0, 6423975], [0, 0, 0, 6141234], [0, 0, 0, 5858494], [0, 0, 0, 5575753]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44368675223623188⟩), (true, ⟨false, 90630688979106398⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 6631964], [0, 0, 0, 6349223], [0, 0, 0, 6066482], [0, 0, 0, 5783742], [0, 0, 0, 5501001]⟩) (.active ⟨[3481310, 0, 0, 0], [3198569, 0, 0, 0], [2915828, 0, 0, 0], [2633088, 0, 0, 0], [2350347, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75208621505461606⟩), (true, ⟨false, 109088255936515570⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5428220], [0, 0, 0, 5144725], [0, 0, 0, 4861229], [0, 0, 0, 4577734], [0, 0, 0, 4294238]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75655392338075750⟩), (true, ⟨false, 109290480138967141⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5427783], [0, 0, 0, 5145043], [0, 0, 0, 4862302], [0, 0, 0, 4579561], [0, 0, 0, 4296820]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))) .leafJointInward)

private theorem ok_b0_p42_104 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_104 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_105 : SlimCountTree1011 := .split 2 t_b0_p42_103 t_b0_p42_104

private theorem ok_b0_p42_105 :
    checkSlimSubtree1011Fast sqN_b0_p42 pc_b0_p42_8 specTight_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_105 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_103 ok_b0_p42_104

private def t_b0_p42_106 : SlimCountTree1011 := .split 0 t_b0_p42_102 t_b0_p42_105

private theorem ok_b0_p42_106 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_106 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_7_eq pc_b0_p42_8_eq ok_b0_p42_102 ok_b0_p42_105

private def t_b0_p42_107 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 107739040055105701⟩), (true, ⟨false, 73596321200379801⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99947523792851942⟩), (true, ⟨false, 59918317658801793⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76606727149820876⟩), (true, ⟨false, 110523519220825720⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4293212], [0, 0, 0, 3725306], [0, 0, 0, 3157400], [0, 0, 0, 2589494], [0, 0, 0, 2021587]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 550838], [0, 0, 0, 1118745]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 107419047251859533⟩), (true, ⟨false, 73048139685179437⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99520330194018321⟩), (true, ⟨false, 59244814115075500⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 77591005211667615⟩), (true, ⟨false, 111030245741164955⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4301493], [0, 0, 0, 3736160], [0, 0, 0, 3170827], [0, 0, 0, 2605493], [0, 0, 0, 2040160]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 521609], [0, 0, 0, 1086943]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)))

private theorem ok_b0_p42_107 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_107 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_108 : SlimCountTree1011 := .split 3 t_b0_p42_106 t_b0_p42_107

private theorem ok_b0_p42_108 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_108 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_106 ok_b0_p42_107

private def t_b0_p42_109 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 .leafJointInward (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward) (.leaf ⟨⟨[(false, ⟨false, 89053396906352587⟩), (true, ⟨false, 43711734589482234⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward))) .leafJointInward)

private theorem ok_b0_p42_109 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1359249, 8000000⟩, lamU := ⟨1812332, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_109 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_110 : SlimCountTree1011 := .split 1 t_b0_p42_108 t_b0_p42_109

private theorem ok_b0_p42_110 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_110 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨906166, 8000000⟩, lamU := ⟨1359249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1359249, 8000000⟩, lamU := ⟨1812332, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_108 ok_b0_p42_109

private def t_b0_p42_111 : SlimCountTree1011 := .split 3 t_b0_p42_99 t_b0_p42_110

private theorem ok_b0_p42_111 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_111 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_99 ok_b0_p42_110

private def t_b0_p42_112 : SlimCountTree1011 := .split 1 t_b0_p42_92 t_b0_p42_111

private theorem ok_b0_p42_112 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨453083, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_112 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_92 ok_b0_p42_111

private def t_b0_p42_113 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 138111213259836873⟩), (true, ⟨false, 138111213259836873⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 142389898631125522⟩), (true, ⟨false, 142389898631125522⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 139960202872091739⟩), (true, ⟨false, 139960202872091739⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 142455850158256812⟩), (true, ⟨false, 142455850158256812⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p42_113 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_113 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_114 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 107739040055105701⟩), (true, ⟨false, 73596321200379801⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99947523792851942⟩), (true, ⟨false, 59918317658801793⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 79504248746913942⟩), (true, ⟨false, 113006201357748273⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 107419047251859533⟩), (true, ⟨false, 73048139685179437⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99520330194018321⟩), (true, ⟨false, 59244814115075500⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 77591005211667615⟩), (true, ⟨false, 111030245741164955⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 110244557264467901⟩), (true, ⟨false, 76449047254006036⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79504248746913942⟩), (true, ⟨false, 113006201357748273⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 109918440159042568⟩), (true, ⟨false, 75907309945717237⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80468050475085784⟩), (true, ⟨false, 113510338735889260⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.split 0 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 89053396906352587⟩), (true, ⟨false, 43711734589482234⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 89053396906352587⟩), (true, ⟨false, 43711734589482234⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p42_114 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_114 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_115 : SlimCountTree1011 := .split 1 t_b0_p42_113 t_b0_p42_114

private theorem ok_b0_p42_115 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨453083, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_115 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨453083, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 4000000⟩, lamU := ⟨906166, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_113 ok_b0_p42_114

private def t_b0_p42_116 : SlimCountTree1011 := .split 3 t_b0_p42_112 t_b0_p42_115

private theorem ok_b0_p42_116 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨453083, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_116 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨453083, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨453083, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_112 ok_b0_p42_115

private def t_b0_p42_117 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p42_117 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 2000000⟩, lamU := ⟨906166, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ } t_b0_p42_117 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_118 : SlimCountTree1011 := .split 1 t_b0_p42_116 t_b0_p42_117

private theorem ok_b0_p42_118 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 5
      specTight_b0_p42.rootBoxShift t_b0_p42_118 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨453083, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨453083, 2000000⟩, lamU := ⟨906166, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨98013, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_116 ok_b0_p42_117

private def t_b0_p42_119 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 128320587478509856⟩), (true, ⟨false, 128320587478509856⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 2 (.split 3 (.split 0 .leafJointInward (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_b0_p42_119 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 6
      specTight_b0_p42.rootBoxShift t_b0_p42_119 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_120 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p42_120 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 7
      specTight_b0_p42.rootBoxShift t_b0_p42_120 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_121 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p42_121 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 8
      specTight_b0_p42.rootBoxShift t_b0_p42_121 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_122 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p42_122 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 9
      specTight_b0_p42.rootBoxShift t_b0_p42_122 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_123 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p42_123 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 10
      specTight_b0_p42.rootBoxShift t_b0_p42_123 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_124 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p42_124 :
    checkSlimSubtree1011Fast sqN_b0_p42 rc0_b0_p42 specTight_b0_p42 11
      specTight_b0_p42.rootBoxShift t_b0_p42_124 = true := by
  prawitz_kernel_rfl

private def roots_b0_p42 : List SlimCountTree1011 :=
  [t_b0_p42_1, t_b0_p42_2, t_b0_p42_3, t_b0_p42_4, t_b0_p42_81, t_b0_p42_118, t_b0_p42_119, t_b0_p42_120, t_b0_p42_121, t_b0_p42_122, t_b0_p42_123, t_b0_p42_124]

private theorem roots_b0_p42_ok :
    checkSlimCountForest1011Fast specTight_b0_p42 roots_b0_p42 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p42_eq rc0_b0_p42_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p42_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p42_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p42_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p42_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p42_81
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p42_118
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p42_119
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p42_120
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p42_121
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p42_122
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p42_123
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p42_124
    (by decide)))))))))))))

theorem b0_p42_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p42 P H) :
    Real.sqrt (spec_b0_p42.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p42.n H - gaussianCDF (H / Real.sqrt (spec_b0_p42.n : ℝ))) ≤
      spec_b0_p42.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p42) (checkScalarTightSpec_sound tight_b0_p42_ok hyp) roots_b0_p42_ok

theorem b0_p42_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p42 P H) :
    Real.sqrt (spec_b0_p42.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p42.n H - gaussianCDF (H / Real.sqrt (spec_b0_p42.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p42) (checkScalarTightSpec_sound tight_b0_p42_ok hyp) (by prawitz_kernel_rfl) roots_b0_p42_ok

end BerryEsseen.Data.Compact10To11.N11

end
