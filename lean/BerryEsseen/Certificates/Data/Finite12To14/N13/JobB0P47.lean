module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p47 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨47, 100⟩, pU := ⟨48, 100⟩,
    lamMax := ⟨27947, 200000⟩, d0 := ⟨47289, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨210299, 200000⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨9, 5⟩,
    outer0 := ⟨77597, 200000⟩, outer1 := ⟨77691, 200000⟩,
    hMinus := ⟨1221837, 1000000⟩, hPlus := ⟨1160861, 1000000⟩,
    dCap := ⟨556063, 1000000⟩,
    bCharge := ⟨31289, 500000⟩, gCharge := ⟨10435533, 1000000⟩, hCharge := ⟨3531583, 1000000⟩,
    gapA := ⟨419197, 500000⟩, gapB := ⟨93653, 100000⟩,
    quads := [
    { a := ⟨false, 209217, 500000⟩, fPlus := ⟨false, 221799, 1000000⟩, fMinus := ⟨false, 270371, 1000000⟩, qBudget := ⟨501567, 1000000⟩ },
    { a := ⟨false, 89567, 200000⟩, fPlus := ⟨false, 221799, 1000000⟩, fMinus := ⟨false, 270371, 1000000⟩, qBudget := ⟨561783, 1000000⟩ },
    { a := ⟨false, 209263, 500000⟩, fPlus := ⟨false, 55447, 250000⟩, fMinus := ⟨false, 270433, 1000000⟩, qBudget := ⟨31363, 62500⟩ },
    { a := ⟨false, 89589, 200000⟩, fPlus := ⟨false, 55447, 250000⟩, fMinus := ⟨false, 270433, 1000000⟩, qBudget := ⟨112407, 200000⟩ },
    { a := ⟨false, 151973, 500000⟩, fPlus := ⟨false, 2767, 12500⟩, fMinus := ⟨false, 34097, 125000⟩, qBudget := ⟨510889, 1000000⟩ },
    { a := ⟨false, 328233, 1000000⟩, fPlus := ⟨false, 2767, 12500⟩, fMinus := ⟨false, 34097, 125000⟩, qBudget := ⟨285781, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 19099, 1000000⟩, ⟨false, 78891, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p47 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_b0_p47_eq :
    sqN_b0_p47 = sqrtCheckedF (DInterval.ofNat spec_b0_p47.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p47 : ProbSlabCache :=
  { n := 13, pL := ⟨47, 100⟩, pU := ⟨48, 100⟩,
    massTbl := [(⟨false, 234338263345860⟩, ⟨false, 300182966175004⟩), (⟨false, 2812059160150318⟩, ⟨false, 3460599855338249⟩), (⟨false, 15574481502370986⟩, ⟨false, 18413003003875272⟩), (⟨false, 52713629700332744⟩, ⟨false, 59871211025179268⟩), (⟨false, 121646837769998255⟩, ⟨false, 132733345197331450⟩), (⟨false, 202120899679382112⟩, ⟨false, 211872471767815716⟩), (⟨false, 248764184220778512⟩, ⟨false, 250515878568234708⟩), (⟨false, 222155590428432804⟩, ⟨false, 229628477742257880⟩), (⟨false, 147754425709476729⟩, ⟨false, 158973561513871533⟩), (⟨false, 72793060884123580⟩, ⟨false, 81524903340446995⟩), (⟨false, 25820934804179658⟩, ⟨false, 30101502771857374⟩), (⟨false, 6244857302554572⟩, ⟨false, 7578000697810218⟩), (⟨false, 922982054151144⟩, ⟨false, 1165846261201583⟩), (⟨false, 62961039978380⟩, ⟨false, 82781983043899⟩)],
    cumHiTbl := [⟨false, 300182966175004⟩, ⟨false, 3760782821513253⟩, ⟨false, 22173785825388525⟩, ⟨false, 82044996850567793⟩, ⟨false, 214778342047899243⟩, ⟨false, 426650813815714959⟩, ⟨false, 677166692383949667⟩, ⟨false, 899322282812384187⟩, ⟨false, 1047076708521862203⟩, ⟨false, 1119869769405986498⟩, ⟨false, 1145690704210166442⟩, ⟨false, 1151935561512721170⟩, ⟨false, 1152858543566872340⟩, ⟨false, 1152921504606850722⟩],
    cdfMidTbl := [⟨⟨false, 265381524209950⟩, ⟨false, 265381524209952⟩⟩, ⟨⟨false, 3386773737536493⟩, ⟨false, 3386773737536521⟩⟩, ⟨⟨false, 20331474324166335⟩, ⟨false, 20331474324166441⟩⟩, ⟨⟨false, 76544846111557439⟩, ⟨false, 76544846111557831⟩⟩, ⟨⟨false, 203694139440180004⟩, ⟨false, 203694139440181111⟩⟩, ⟨⟨false, 410765845718222896⟩, ⟨false, 410765845718225290⟩⟩, ⟨⟨false, 660566634244115500⟩, ⟨false, 660566634244119610⟩⟩, ⟨⟨false, 886576871481827284⟩, ⟨false, 886576871481833110⟩⟩, ⟨⟨false, 1039940961035989771⟩, ⟨false, 1039940961035996884⟩⟩, ⟨⟨false, 1117028730917710941⟩, ⟨false, 1117028730917719484⟩⟩, ⟨⟨false, 1144927161922524453⟩, ⟨false, 1144927161922533282⟩⟩, ⟨⟨false, 1151811190352283609⟩, ⟨false, 1151811190352292516⟩⟩, ⟨⟨false, 1152849258131374276⟩, ⟨false, 1152849258131383196⟩⟩, ⟨⟨false, 1152921504606842124⟩, ⟨false, 1152921504606851046⟩⟩] }

private theorem rc0_b0_p47_eq :
    rc0_b0_p47 = buildProbSlabCache spec_b0_p47.n
      spec_b0_p47.rootBoxShift.pL spec_b0_p47.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p47_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_1 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 0
      spec_b0_p47.rootBoxShift t_b0_p47_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_2 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 1
      spec_b0_p47.rootBoxShift t_b0_p47_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_3 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 2
      spec_b0_p47.rootBoxShift t_b0_p47_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_4 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 3
      spec_b0_p47.rootBoxShift t_b0_p47_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_5 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 4
      spec_b0_p47.rootBoxShift t_b0_p47_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_6 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 5
      spec_b0_p47.rootBoxShift t_b0_p47_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_7 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_b0_p47_7 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_8 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))))))

private theorem ok_b0_p47_8 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27947, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_8 = true := by
  prawitz_kernel_rfl

private def pc_b0_p47_9 : ProbSlabCache :=
  { n := 13, pL := ⟨94, 200⟩, pU := ⟨95, 200⟩,
    massTbl := [(⟨false, 265381524209950⟩, ⟨false, 300182966175004⟩), (⟨false, 3121392213326543⟩, ⟨false, 3460599855338249⟩), (⟨false, 16944700586629842⟩, ⟨false, 18413003003875272⟩), (⟨false, 56213371787391104⟩, ⟨false, 59871211025179268⟩), (⟨false, 127149293328622565⟩, ⟨false, 132733345197331450⟩), (⟨false, 207071706278042892⟩, ⟨false, 211872471767815716⟩), (⟨false, 249800788525892604⟩, ⟨false, 250515878568234708⟩), (⟨false, 222155590428432804⟩, ⟨false, 226010237237713500⟩), (⟨false, 147754425709476729⟩, ⟨false, 153364089554163774⟩), (⟨false, 72793060884123580⟩, ⟨false, 77087769881722600⟩), (⟨false, 25820934804179658⟩, ⟨false, 27898431004813798⟩), (⟨false, 6244857302554572⟩, ⟨false, 6884028429759234⟩), (⟨false, 922982054151144⟩, ⟨false, 1038067779090680⟩), (⟨false, 62961039978380⟩, ⟨false, 72246475467850⟩)],
    cumHiTbl := [⟨false, 300182966175004⟩, ⟨false, 3760782821513253⟩, ⟨false, 22173785825388525⟩, ⟨false, 82044996850567793⟩, ⟨false, 214778342047899243⟩, ⟨false, 426650813815714959⟩, ⟨false, 677166692383949667⟩, ⟨false, 899322282812384187⟩, ⟨false, 1047076708521862203⟩, ⟨false, 1119869769405986498⟩, ⟨false, 1145690704210166442⟩, ⟨false, 1151935561512721170⟩, ⟨false, 1152858543566872340⟩, ⟨false, 1152921504606850722⟩],
    cdfMidTbl := [⟨⟨false, 282287580539414⟩, ⟨false, 282287580539415⟩⟩, ⟨⟨false, 3569399359616852⟩, ⟨false, 3569399359616879⟩⟩, ⟨⟨false, 21235677831056762⟩, ⟨false, 21235677831056867⟩⟩, ⟨⟨false, 79258099540572740⟩, ⟨false, 79258099540573131⟩⟩, ⟨⟨false, 209189825880602640⟩, ⟨false, 209189825880603746⟩⟩, ⟨⟨false, 418681642472441421⟩, ⟨false, 418681642472443814⟩⟩, ⟨⟨false, 668880399729046149⟩, ⟨false, 668880399729050258⟩⟩, ⟨⟨false, 892992082769320893⟩, ⟨false, 892992082769328434⟩⟩, ⟨⟨false, 1043550523863913281⟩, ⟨false, 1043550523863922109⟩⟩, ⟨⟨false, 1118472970854113376⟩, ⟨false, 1118472970854122919⟩⟩, ⟨⟨false, 1145317222003208756⟩, ⟨false, 1145317222003218585⟩⟩, ⟨⟨false, 1151875037772936056⟩, ⟨false, 1151875037772945963⟩⟩, ⟨⟨false, 1152854048184056473⟩, ⟨false, 1152854048184066406⟩⟩, ⟨⟨false, 1152921504606842386⟩, ⟨false, 1152921504606852321⟩⟩] }

private theorem pc_b0_p47_9_eq :
    pc_b0_p47_9 = buildProbSlabCache spec_b0_p47.n ⟨94, 200⟩ ⟨95, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p47_10 : ProbSlabCache :=
  { n := 13, pL := ⟨95, 200⟩, pU := ⟨96, 200⟩,
    massTbl := [(⟨false, 234338263345860⟩, ⟨false, 265381524209952⟩), (⟨false, 2812059160150318⟩, ⟨false, 3121392213326569⟩), (⟨false, 15574481502370986⟩, ⟨false, 16944700586629920⟩), (⟨false, 52713629700332744⟩, ⟨false, 56213371787391390⟩), (⟨false, 121646837769998255⟩, ⟨false, 127149293328623280⟩), (⟨false, 202120899679382112⟩, ⟨false, 207071706278044179⟩), (⟨false, 248764184220778512⟩, ⟨false, 249800788525894320⟩), (⟨false, 226010237237711784⟩, ⟨false, 229628477742257880⟩), (⟨false, 153364089554162487⟩, ⟨false, 158973561513871533⟩), (⟨false, 77087769881721170⟩, ⟨false, 81524903340446995⟩), (⟨false, 27898431004813512⟩, ⟨false, 30101502771857374⟩), (⟨false, 6884028429759156⟩, ⟨false, 7578000697810218⟩), (⟨false, 1038067779090667⟩, ⟨false, 1165846261201583⟩), (⟨false, 72246475467848⟩, ⟨false, 82781983043899⟩)],
    cumHiTbl := [⟨false, 265381524209952⟩, ⟨false, 3386773737536521⟩, ⟨false, 20331474324166441⟩, ⟨false, 76544846111557831⟩, ⟨false, 203694139440181111⟩, ⟨false, 410765845718225290⟩, ⟨false, 660566634244119610⟩, ⟨false, 886576871481833110⟩, ⟨false, 1039940961035996884⟩, ⟨false, 1117028730917719484⟩, ⟨false, 1144927161922533282⟩, ⟨false, 1151811190352292516⟩, ⟨false, 1152849258131383196⟩, ⟨false, 1152921504606851046⟩],
    cdfMidTbl := [⟨⟨false, 249414427599012⟩, ⟨false, 249414427599014⟩⟩, ⟨⟨false, 3212553297112640⟩, ⟨false, 3212553297112655⟩⟩, ⟨⟨false, 19460195136646628⟩, ⟨false, 19460195136646799⟩⟩, ⟨⟨false, 73904047616488596⟩, ⟨false, 73904047616489339⟩⟩, ⟨⟨false, 198291318234309521⟩, ⟨false, 198291318234310979⟩⟩, ⟨⟨false, 402905402628600950⟩, ⟨false, 402905402628603695⟩⟩, ⟨⟨false, 652227827632171154⟩, ⟨false, 652227827632175615⟩⟩, ⟨⟨false, 880077507898590794⟩, ⟨false, 880077507898598687⟩⟩, ⟨⟨false, 1036247205018996191⟩, ⟨false, 1036247205019005371⟩⟩, ⟨⟨false, 1115535913551684846⟩, ⟨false, 1115535913551694741⟩⟩, ⟨⟨false, 1144519919924399668⟩, ⟨false, 1144519919924409849⟩⟩, ⟨⟨false, 1151743858876798798⟩, ⟨false, 1151743858876809057⟩⟩, ⟨⟨false, 1152844155798575695⟩, ⟨false, 1152844155798585980⟩⟩, ⟨⟨false, 1152921504606841940⟩, ⟨false, 1152921504606852226⟩⟩] }

private theorem pc_b0_p47_10_eq :
    pc_b0_p47_10 = buildProbSlabCache spec_b0_p47.n ⟨95, 200⟩ ⟨96, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p47_11 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14797115], [0, 0, 0, 13769672], [0, 0, 0, 12742230], [0, 0, 0, 11714787], [0, 0, 0, 11369337]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14788972], [0, 0, 0, 13768577], [0, 0, 0, 12748182], [0, 0, 0, 11727787], [0, 0, 0, 11331305]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))

private theorem ok_b0_p47_11 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_9 spec_b0_p47 6
      { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_12 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 7006932], [0, 0, 0, 8081683], [0, 0, 0, 9156434], [0, 0, 0, 10231185], [0, 0, 0, 11305936]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))

private theorem ok_b0_p47_12 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_10 spec_b0_p47 6
      { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_13 : SlimCountTreeJ := .split 0 t_b0_p47_11 t_b0_p47_12

private theorem ok_b0_p47_13 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_13 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p47_9_eq pc_b0_p47_10_eq ok_b0_p47_11 ok_b0_p47_12

private def t_b0_p47_14 : SlimCountTreeJ :=
  (.slim (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1691486], [0, 0, 0, 3753905], [0, 0, 0, 5816324]⟩) (.active ⟨[0, 0, 0, 5619972], [0, 0, 0, 3557553], [0, 0, 0, 1495134], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1636390], [0, 0, 0, 3709904], [0, 0, 0, 5783419]⟩) (.active ⟨[0, 0, 0, 5693042], [0, 0, 0, 3619528], [0, 0, 0, 1546013], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))

private theorem ok_b0_p47_14 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨27947, 800000⟩, lamU := ⟨55894, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_15 : SlimCountTreeJ := .split 1 t_b0_p47_13 t_b0_p47_14

private theorem ok_b0_p47_15 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27947, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨27947, 800000⟩, lamU := ⟨55894, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_13 ok_b0_p47_14

private def t_b0_p47_16 : SlimCountTreeJ := .split 3 t_b0_p47_8 t_b0_p47_15

private theorem ok_b0_p47_16 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27947, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27947, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27947, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_8 ok_b0_p47_15

private def t_b0_p47_17 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_b0_p47_17 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨27947, 400000⟩, lamU := ⟨55894, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_18 : SlimCountTreeJ := .split 1 t_b0_p47_16 t_b0_p47_17

private theorem ok_b0_p47_18 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27947, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨27947, 400000⟩, lamU := ⟨55894, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_16 ok_b0_p47_17

private def t_b0_p47_19 : SlimCountTreeJ := .split 3 t_b0_p47_7 t_b0_p47_18

private theorem ok_b0_p47_19 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_7 ok_b0_p47_18

private def t_b0_p47_20 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward)

private theorem ok_b0_p47_20 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_21 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 24697155], [0, 0, 0, 23299580], [0, 0, 0, 21902005], [0, 0, 0, 20504431], [0, 0, 0, 19106856]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 24549801], [0, 0, 0, 23172599], [0, 0, 0, 21795398], [0, 0, 0, 20418196], [0, 0, 0, 19040995]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))))))

private theorem ok_b0_p47_21 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27947, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_22 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))

private theorem ok_b0_p47_22 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_9 spec_b0_p47 6
      { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_22 = true := by
  prawitz_kernel_rfl

private def pc_b0_p47_23 : ProbSlabCache :=
  { n := 13, pL := ⟨188, 400⟩, pU := ⟨189, 400⟩,
    massTbl := [(⟨false, 282287580539414⟩, ⟨false, 300182966175004⟩), (⟨false, 3287111779077438⟩, ⟨false, 3460599855338249⟩), (⟨false, 17666278471439910⟩, ⟨false, 18413003003875272⟩), (⟨false, 58022421709515978⟩, ⟨false, 59871211025179268⟩), (⟨false, 129931726340029900⟩, ⟨false, 132733345197331450⟩), (⟨false, 209491816591838781⟩, ⟨false, 211872471767815716⟩), (⟨false, 250198757256604728⟩, ⟨false, 250515878568234708⟩), (⟨false, 222155590428432804⟩, ⟨false, 224111683040278176⟩), (⟨false, 147754425709476729⟩, ⟨false, 150558441094593675⟩), (⟨false, 72793060884123580⟩, ⟨false, 74922446990200810⟩), (⟨false, 25820934804179658⟩, ⟨false, 26844251149095666⟩), (⟨false, 6244857302554572⟩, ⟨false, 6557815769727378⟩), (⟨false, 922982054151144⟩, ⟨false, 979010411120443⟩), (⟨false, 62961039978380⟩, ⟨false, 67456422785915⟩)],
    cumHiTbl := [⟨false, 300182966175004⟩, ⟨false, 3760782821513253⟩, ⟨false, 22173785825388525⟩, ⟨false, 82044996850567793⟩, ⟨false, 214778342047899243⟩, ⟨false, 426650813815714959⟩, ⟨false, 677166692383949667⟩, ⟨false, 899322282812384187⟩, ⟨false, 1047076708521862203⟩, ⟨false, 1119869769405986498⟩, ⟨false, 1145690704210166442⟩, ⟨false, 1151935561512721170⟩, ⟨false, 1152858543566872340⟩, ⟨false, 1152921504606850722⟩],
    cdfMidTbl := [⟨⟨false, 291108364830692⟩, ⟨false, 291108364830694⟩⟩, ⟨⟨false, 3663973840091272⟩, ⟨false, 3663973840091287⟩⟩, ⟨⟨false, 21700431771626536⟩, ⟨false, 21700431771626629⟩⟩, ⟨⟨false, 80642268684216596⟩, ⟨false, 80642268684216975⟩⟩, ⟨⟨false, 211972484500093531⟩, ⟨false, 211972484500095340⟩⟩, ⟨⟨false, 422659681787691991⟩, ⟨false, 422659681787695087⟩⟩, ⟨⟨false, 673027131361922551⟩, ⟨false, 673027131361927363⟩⟩, ⟨⟨false, 896167860651485779⟩, ⟨false, 896167860651492307⟩⟩, ⟨⟨false, 1045323986435466952⟩, ⟨false, 1045323986435474767⟩⟩, ⟨⟨false, 1119177229698614872⟩, ⟨false, 1119177229698623402⟩⟩, ⟨⟨false, 1145505998218904822⟩, ⟨false, 1145505998218913638⟩⟩, ⟨⟨false, 1151905705331831534⟩, ⟨false, 1151905705331840428⟩⟩, ⟨⟨false, 1152856331644508198⟩, ⟨false, 1152856331644517105⟩⟩, ⟨⟨false, 1152921504606843004⟩, ⟨false, 1152921504606851913⟩⟩] }

private theorem pc_b0_p47_23_eq :
    pc_b0_p47_23 = buildProbSlabCache spec_b0_p47.n ⟨188, 400⟩ ⟨189, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p47_24 : ProbSlabCache :=
  { n := 13, pL := ⟨189, 400⟩, pU := ⟨190, 400⟩,
    massTbl := [(⟨false, 265381524209950⟩, ⟨false, 282287580539415⟩), (⟨false, 3121392213326543⟩, ⟨false, 3287111779077464⟩), (⟨false, 16944700586629842⟩, ⟨false, 17666278471439988⟩), (⟨false, 56213371787391104⟩, ⟨false, 58022421709516264⟩), (⟨false, 127149293328622565⟩, ⟨false, 129931726340030615⟩), (⟨false, 207071706278042892⟩, ⟨false, 209491816591840068⟩), (⟨false, 249800788525892604⟩, ⟨false, 250198757256606444⟩), (⟨false, 224111683040274744⟩, ⟨false, 226010237237713500⟩), (⟨false, 150558441094592388⟩, ⟨false, 153364089554163774⟩), (⟨false, 74922446990200095⟩, ⟨false, 77087769881722600⟩), (⟨false, 26844251149095380⟩, ⟨false, 27898431004813798⟩), (⟨false, 6557815769727300⟩, ⟨false, 6884028429759234⟩), (⟨false, 979010411120430⟩, ⟨false, 1038067779090680⟩), (⟨false, 67456422785913⟩, ⟨false, 72246475467850⟩)],
    cumHiTbl := [⟨false, 282287580539415⟩, ⟨false, 3569399359616879⟩, ⟨false, 21235677831056867⟩, ⟨false, 79258099540573131⟩, ⟨false, 209189825880603746⟩, ⟨false, 418681642472443814⟩, ⟨false, 668880399729050258⟩, ⟨false, 892992082769328434⟩, ⟨false, 1043550523863922109⟩, ⟨false, 1118472970854122919⟩, ⟨false, 1145317222003218585⟩, ⟨false, 1151875037772945963⟩, ⟨false, 1152854048184066406⟩, ⟨false, 1152921504606852321⟩],
    cdfMidTbl := [⟨⟨false, 273714090386525⟩, ⟨false, 273714090386527⟩⟩, ⟨⟨false, 3477014145812684⟩, ⟨false, 3477014145812699⟩⟩, ⟨⟨false, 20779399718352050⟩, ⟨false, 20779399718352143⟩⟩, ⟨⟨false, 77892341485506752⟩, ⟨false, 77892341485507417⟩⟩, ⟨⟨false, 206430375510160577⟩, ⟨false, 206430375510161957⟩⟩, ⟨⟨false, 414716947509255452⟩, ⟨false, 414716947509258119⟩⟩, ⟨⟨false, 664726799568342572⟩, ⟨false, 664726799568346955⟩⟩, ⟨⟨false, 889795051184480216⟩, ⟨false, 889795051184486315⟩⟩, ⟨⟨false, 1041756216319604561⟩, ⟨false, 1041756216319611947⟩⟩, ⟨⟨false, 1117756851825294456⟩, ⟨false, 1117756851825302557⟩⟩, ⟨⟨false, 1145124301570336148⟩, ⟨false, 1145124301570344535⟩⟩, ⟨⟨false, 1151843539393724732⟩, ⟨false, 1151843539393733197⟩⟩, ⟨⟨false, 1152851691070313906⟩, ⟨false, 1152851691070322397⟩⟩, ⟨⟨false, 1152921504606843652⟩, ⟨false, 1152921504606852144⟩⟩] }

private theorem pc_b0_p47_24_eq :
    pc_b0_p47_24 = buildProbSlabCache spec_b0_p47.n ⟨189, 400⟩ ⟨190, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p47_25 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14781405], [0, 0, 0, 13751905], [0, 0, 0, 12722404], [0, 0, 0, 11692903], [0, 0, 0, 11359485]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))

private theorem ok_b0_p47_25 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_23 spec_b0_p47 6
      { pL := ⟨188, 400⟩, pU := ⟨189, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27947, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_26 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [12], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))

private theorem ok_b0_p47_26 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_24 spec_b0_p47 6
      { pL := ⟨189, 400⟩, pU := ⟨190, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27947, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_27 : SlimCountTreeJ := .split 0 t_b0_p47_25 t_b0_p47_26

private theorem ok_b0_p47_27 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_9 spec_b0_p47 6
      { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27947, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_27 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨188, 400⟩, pU := ⟨189, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27947, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨189, 400⟩, pU := ⟨190, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27947, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p47_23_eq pc_b0_p47_24_eq ok_b0_p47_25 ok_b0_p47_26

private def t_b0_p47_28 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))

private theorem ok_b0_p47_28 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_9 spec_b0_p47 6
      { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨27947, 1600000⟩, lamU := ⟨55894, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_29 : SlimCountTreeJ := .split 1 t_b0_p47_27 t_b0_p47_28

private theorem ok_b0_p47_29 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_9 spec_b0_p47 6
      { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27947, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨27947, 1600000⟩, lamU := ⟨55894, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_27 ok_b0_p47_28

private def t_b0_p47_30 : SlimCountTreeJ := .split 3 t_b0_p47_22 t_b0_p47_29

private theorem ok_b0_p47_30 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_9 spec_b0_p47 6
      { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_22 ok_b0_p47_29

private def t_b0_p47_31 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))

private theorem ok_b0_p47_31 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_10 spec_b0_p47 6
      { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_31 = true := by
  prawitz_kernel_rfl

private def pc_b0_p47_32 : ProbSlabCache :=
  { n := 13, pL := ⟨190, 400⟩, pU := ⟨191, 400⟩,
    massTbl := [(⟨false, 249414427599012⟩, ⟨false, 265381524209952⟩), (⟨false, 2963138869513628⟩, ⟨false, 3121392213326569⟩), (⟨false, 16247641839533988⟩, ⟨false, 16944700586629920⟩), (⟨false, 54443852479841968⟩, ⟨false, 56213371787391390⟩), (⟨false, 124387270617820925⟩, ⟨false, 127149293328623280⟩), (⟨false, 204614084394291429⟩, ⟨false, 207071706278044179⟩), (⟨false, 249322425003570204⟩, ⟨false, 249800788525894320⟩), (⟨false, 226010237237711784⟩, ⟨false, 227849680266423072⟩), (⟨false, 153364089554162487⟩, ⟨false, 156169697120406684⟩), (⟨false, 77087769881721170⟩, ⟨false, 79288708532689370⟩), (⟨false, 27898431004813512⟩, ⟨false, 28984006372715108⟩), (⟨false, 6884028429759156⟩, ⟨false, 7223938952399208⟩), (⟨false, 1038067779090667⟩, ⟨false, 1100296921776923⟩), (⟨false, 72246475467848⟩, ⟨false, 77348808266246⟩)],
    cumHiTbl := [⟨false, 265381524209952⟩, ⟨false, 3386773737536521⟩, ⟨false, 20331474324166441⟩, ⟨false, 76544846111557831⟩, ⟨false, 203694139440181111⟩, ⟨false, 410765845718225290⟩, ⟨false, 660566634244119610⟩, ⟨false, 886576871481833110⟩, ⟨false, 1039940961035996884⟩, ⟨false, 1117028730917719484⟩, ⟨false, 1144927161922533282⟩, ⟨false, 1151811190352292516⟩, ⟨false, 1152849258131383196⟩, ⟨false, 1152921504606851046⟩],
    cdfMidTbl := [⟨⟨false, 257283661373179⟩, ⟨false, 257283661373181⟩⟩, ⟨⟨false, 3298634436507682⟩, ⟨false, 3298634436507697⟩⟩, ⟨⟨false, 19891779715642444⟩, ⟨false, 19891779715642537⟩⟩, ⟨⟨false, 75215464572328118⟩, ⟨false, 75215464572328497⟩⟩, ⟨⟨false, 200981120481619373⟩, ⟨false, 200981120481620467⟩⟩, ⟨⟨false, 406828583065370504⟩, ⟨false, 406828583065372885⟩⟩, ⟨⟨false, 656400208345909208⟩, ⟨false, 656400208345913305⟩⟩, ⟨⟨false, 883337652813414980⟩, ⟨false, 883337652813422509⟩⟩, ⟨⟨false, 1038104657005754090⟩, ⟨false, 1038104657005762906⟩⟩, ⟨⟨false, 1116288465806179990⟩, ⟨false, 1116288465806189521⟩⟩, ⟨⟨false, 1144725727050058048⟩, ⟨false, 1144725727050067865⟩⟩, ⟨⟨false, 1151777970400405750⟩, ⟨false, 1151777970400415645⟩⟩, ⟨⟨false, 1152846747137272277⟩, ⟨false, 1152846747137282198⟩⟩, ⟨⟨false, 1152921504606841976⟩, ⟨false, 1152921504606851898⟩⟩] }

private theorem pc_b0_p47_32_eq :
    pc_b0_p47_32 = buildProbSlabCache spec_b0_p47.n ⟨190, 400⟩ ⟨191, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p47_33 : ProbSlabCache :=
  { n := 13, pL := ⟨191, 400⟩, pU := ⟨192, 400⟩,
    massTbl := [(⟨false, 234338263345860⟩, ⟨false, 249414427599014⟩), (⟨false, 2812059160150318⟩, ⟨false, 2963138869513641⟩), (⟨false, 15574481502370986⟩, ⟨false, 16247641839534144⟩), (⟨false, 52713629700332744⟩, ⟨false, 54443852479842540⟩), (⟨false, 121646837769998255⟩, ⟨false, 124387270617821640⟩), (⟨false, 202120899679382112⟩, ⟨false, 204614084394292716⟩), (⟨false, 248764184220778512⟩, ⟨false, 249322425003571920⟩), (⟨false, 227849680266419640⟩, ⟨false, 229628477742257880⟩), (⟨false, 156169697120405397⟩, ⟨false, 158973561513871533⟩), (⟨false, 79288708532688655⟩, ⟨false, 81524903340446995⟩), (⟨false, 28984006372714822⟩, ⟨false, 30101502771857374⟩), (⟨false, 7223938952399130⟩, ⟨false, 7578000697810218⟩), (⟨false, 1100296921776897⟩, ⟨false, 1165846261201583⟩), (⟨false, 77348808266245⟩, ⟨false, 82781983043899⟩)],
    cumHiTbl := [⟨false, 249414427599014⟩, ⟨false, 3212553297112655⟩, ⟨false, 19460195136646799⟩, ⟨false, 73904047616489339⟩, ⟨false, 198291318234310979⟩, ⟨false, 402905402628603695⟩, ⟨false, 652227827632175615⟩, ⟨false, 880077507898598687⟩, ⟨false, 1036247205019005371⟩, ⟨false, 1115535913551694741⟩, ⟨false, 1144519919924409849⟩, ⟨false, 1151743858876809057⟩, ⟨false, 1152844155798585980⟩, ⟨false, 1152921504606852226⟩],
    cdfMidTbl := [⟨⟨false, 241767891863037⟩, ⟨false, 241767891863039⟩⟩, ⟨⟨false, 3128488116290050⟩, ⟨false, 3128488116290065⟩⟩, ⟨⟨false, 19036601007736774⟩, ⟨false, 19036601007736867⟩⟩, ⟨⟨false, 72610445621377840⟩, ⟨false, 72610445621378219⟩⟩, ⟨⟨false, 195624729116728945⟩, ⟨false, 195624729116730039⟩⟩, ⟨⟨false, 398996544564438568⟩, ⟨false, 398996544564440949⟩⟩, ⟨⟨false, 648049798973624080⟩, ⟨false, 648049798973628177⟩⟩, ⟨⟨false, 876796553023307092⟩, ⟨false, 876796553023312905⟩⟩, ⟨⟨false, 1034368507701416206⟩, ⟨false, 1034368507701423306⟩⟩, ⟨⟨false, 1114770930618703391⟩, ⟨false, 1114770930618711206⟩⟩, ⟨⟨false, 1144309662491433185⟩, ⟨false, 1144309662491441572⟩⟩, ⟨⟨false, 1151708834700233375⟩, ⟨false, 1151708834700241918⟩⟩, ⟨⟨false, 1152841481764969783⟩, ⟨false, 1152841481764978339⟩⟩, ⟨⟨false, 1152921504606842877⟩, ⟨false, 1152921504606851435⟩⟩] }

private theorem pc_b0_p47_33_eq :
    pc_b0_p47_33 = buildProbSlabCache spec_b0_p47.n ⟨191, 400⟩ ⟨192, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p47_34 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 6, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))

private theorem ok_b0_p47_34 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_32 spec_b0_p47 6
      { pL := ⟨190, 400⟩, pU := ⟨191, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27947, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_34 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_35 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14810087], [0, 0, 0, 13805850], [0, 0, 0, 12801613], [0, 0, 0, 11797376], [0, 0, 0, 10793139]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [12], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))

private theorem ok_b0_p47_35 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_33 spec_b0_p47 6
      { pL := ⟨191, 400⟩, pU := ⟨192, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27947, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_36 : SlimCountTreeJ := .split 0 t_b0_p47_34 t_b0_p47_35

private theorem ok_b0_p47_36 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_10 spec_b0_p47 6
      { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27947, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_36 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨190, 400⟩, pU := ⟨191, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27947, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨191, 400⟩, pU := ⟨192, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27947, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p47_32_eq pc_b0_p47_33_eq ok_b0_p47_34 ok_b0_p47_35

private def t_b0_p47_37 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))

private theorem ok_b0_p47_37 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_10 spec_b0_p47 6
      { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨27947, 1600000⟩, lamU := ⟨55894, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_38 : SlimCountTreeJ := .split 1 t_b0_p47_36 t_b0_p47_37

private theorem ok_b0_p47_38 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_10 spec_b0_p47 6
      { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27947, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨27947, 1600000⟩, lamU := ⟨55894, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_36 ok_b0_p47_37

private def t_b0_p47_39 : SlimCountTreeJ := .split 3 t_b0_p47_31 t_b0_p47_38

private theorem ok_b0_p47_39 :
    checkJointSubtreeFast sqN_b0_p47 pc_b0_p47_10 spec_b0_p47 6
      { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_31 ok_b0_p47_38

private def t_b0_p47_40 : SlimCountTreeJ := .split 0 t_b0_p47_30 t_b0_p47_39

private theorem ok_b0_p47_40 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_40 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨94, 200⟩, pU := ⟨95, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨95, 200⟩, pU := ⟨96, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p47_9_eq pc_b0_p47_10_eq ok_b0_p47_30 ok_b0_p47_39

private def t_b0_p47_41 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p47_41 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨27947, 800000⟩, lamU := ⟨55894, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_41 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_42 : SlimCountTreeJ := .split 1 t_b0_p47_40 t_b0_p47_41

private theorem ok_b0_p47_42 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27947, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_42 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27947, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨27947, 800000⟩, lamU := ⟨55894, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_40 ok_b0_p47_41

private def t_b0_p47_43 : SlimCountTreeJ := .split 3 t_b0_p47_21 t_b0_p47_42

private theorem ok_b0_p47_43 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27947, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27947, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27947, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_21 ok_b0_p47_42

private def t_b0_p47_44 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p47_44 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨27947, 400000⟩, lamU := ⟨55894, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_45 : SlimCountTreeJ := .split 1 t_b0_p47_43 t_b0_p47_44

private theorem ok_b0_p47_45 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27947, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨27947, 400000⟩, lamU := ⟨55894, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_43 ok_b0_p47_44

private def t_b0_p47_46 : SlimCountTreeJ := .split 3 t_b0_p47_20 t_b0_p47_45

private theorem ok_b0_p47_46 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_20 ok_b0_p47_45

private def t_b0_p47_47 : SlimCountTreeJ := .split 2 t_b0_p47_19 t_b0_p47_46

private theorem ok_b0_p47_47 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_19 ok_b0_p47_46

private def t_b0_p47_48 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)))

private theorem ok_b0_p47_48 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ } t_b0_p47_48 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_49 : SlimCountTreeJ := .split 3 t_b0_p47_47 t_b0_p47_48

private theorem ok_b0_p47_49 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 6
      spec_b0_p47.rootBoxShift t_b0_p47_49 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ }) (rBox := { pL := ⟨47, 100⟩, pU := ⟨48, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27947, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨47289, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p47_47 ok_b0_p47_48

private def t_b0_p47_50 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)))) (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 9197598507496129⟩), (false, ⟨false, 9044305199037860⟩), (false, ⟨false, 8967658544808725⟩), (false, ⟨false, 8929335217694158⟩), (false, ⟨false, 8910173554136874⟩), (true, ⟨false, 9197598507496129⟩), (true, ⟨false, 9044305199037860⟩), (true, ⟨false, 8967658544808725⟩), (true, ⟨false, 8929335217694158⟩), (true, ⟨false, 8910173554136874⟩)], [], (.coupledZero 13)⟩, [], [6], 2, true⟩)) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p47_50 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 7
      spec_b0_p47.rootBoxShift t_b0_p47_50 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_51 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_51 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 8
      spec_b0_p47.rootBoxShift t_b0_p47_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_52 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_52 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 9
      spec_b0_p47.rootBoxShift t_b0_p47_52 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_53 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_53 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 10
      spec_b0_p47.rootBoxShift t_b0_p47_53 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_54 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_54 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 11
      spec_b0_p47.rootBoxShift t_b0_p47_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_55 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_55 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 12
      spec_b0_p47.rootBoxShift t_b0_p47_55 = true := by
  prawitz_kernel_rfl

private def t_b0_p47_56 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p47_56 :
    checkJointSubtreeFast sqN_b0_p47 rc0_b0_p47 spec_b0_p47 13
      spec_b0_p47.rootBoxShift t_b0_p47_56 = true := by
  prawitz_kernel_rfl

private def roots_b0_p47 : List SlimCountTreeJ :=
  [t_b0_p47_1, t_b0_p47_2, t_b0_p47_3, t_b0_p47_4, t_b0_p47_5, t_b0_p47_6, t_b0_p47_49, t_b0_p47_50, t_b0_p47_51, t_b0_p47_52, t_b0_p47_53, t_b0_p47_54, t_b0_p47_55, t_b0_p47_56]

private theorem roots_b0_p47_ok :
    checkJointCountForestFast spec_b0_p47 roots_b0_p47 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p47_eq rc0_b0_p47_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p47_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p47_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p47_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p47_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p47_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p47_6
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p47_49
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p47_50
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p47_51
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p47_52
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p47_53
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p47_54
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p47_55
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p47_56
    (by decide)))))))))))))))

theorem b0_p47_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p47 P H) :
    Real.sqrt (spec_b0_p47.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p47.n H - gaussianCDF (H / Real.sqrt (spec_b0_p47.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p47_ok

end BerryEsseen.Data.Finite12To14.N13

end
