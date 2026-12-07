module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p48 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨48, 100⟩, pU := ⟨49, 100⟩,
    lamMax := ⟨51771, 500000⟩, d0 := ⟨17117, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨1032641, 1000000⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨17, 10⟩,
    outer0 := ⟨47, 125⟩, outer1 := ⟨173, 500⟩,
    hMinus := ⟨1057783, 1000000⟩, hPlus := ⟨1027931, 1000000⟩,
    dCap := ⟨92159, 200000⟩,
    bCharge := ⟨90177, 1000000⟩, gCharge := ⟨10826089, 1000000⟩, hCharge := ⟨894851, 250000⟩,
    gapA := ⟨110727, 125000⟩, gapB := ⟨944823, 1000000⟩,
    quads := [
    { a := ⟨false, 36061, 100000⟩, fPlus := ⟨false, 188371, 1000000⟩, fMinus := ⟨false, 21393, 100000⟩, qBudget := ⟨524531, 1000000⟩ },
    { a := ⟨false, 188899, 500000⟩, fPlus := ⟨false, 188371, 1000000⟩, fMinus := ⟨false, 21393, 100000⟩, qBudget := ⟨563943, 1000000⟩ },
    { a := ⟨false, 11271, 31250⟩, fPlus := ⟨false, 188369, 1000000⟩, fMinus := ⟨false, 53493, 250000⟩, qBudget := ⟨524771, 1000000⟩ },
    { a := ⟨false, 37787, 100000⟩, fPlus := ⟨false, 188369, 1000000⟩, fMinus := ⟨false, 53493, 250000⟩, qBudget := ⟨564191, 1000000⟩ },
    { a := ⟨false, 49031, 200000⟩, fPlus := ⟨false, 23537, 125000⟩, fMinus := ⟨false, 43111, 200000⟩, qBudget := ⟨533837, 1000000⟩ },
    { a := ⟨false, 3237, 12500⟩, fPlus := ⟨false, 23537, 125000⟩, fMinus := ⟨false, 43111, 200000⟩, qBudget := ⟨573547, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 107, 20000⟩, ⟨false, 13447, 250000⟩)),
    useAlloc := false }

private def sqN_b0_p48 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_b0_p48_eq :
    sqN_b0_p48 = sqrtCheckedF (DInterval.ofNat spec_b0_p48.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p48 : ProbSlabCache :=
  { n := 13, pL := ⟨48, 100⟩, pU := ⟨49, 100⟩,
    massTbl := [(⟨false, 182058948089865⟩, ⟨false, 234338263345861⟩), (⟨false, 2273951959475378⟩, ⟨false, 2812059160150344⟩), (⟨false, 13108664236975710⟩, ⟨false, 15574481502371142⟩), (⟨false, 46180196233528786⟩, ⟨false, 52713629700333030⟩), (⟨false, 110923020364848835⟩, ⟨false, 121646837769998970⟩), (⟨false, 191831576395679649⟩, ⟨false, 202120899679383399⟩), (⟨false, 245745025970935920⟩, ⟨false, 248764184220780228⟩), (⟨false, 229628477742256164⟩, ⟨false, 236107966128940620⟩), (⟨false, 158973561513870246⟩, ⟨false, 170136622651736169⟩), (⟨false, 81524903340446280⟩, ⟨false, 90813665685567110⟩), (⟨false, 30101502771856802⟩, ⟨false, 34900938185041500⟩), (⟨false, 7578000697810140⟩, ⟨false, 9145165620679374⟩), (⟨false, 1165846261201557⟩, ⟨false, 1464421945795068⟩), (⟨false, 82781983043897⟩, ⟨false, 108230279553481⟩)],
    cumHiTbl := [⟨false, 234338263345861⟩, ⟨false, 3046397423496205⟩, ⟨false, 18620878925867347⟩, ⟨false, 71334508626200377⟩, ⟨false, 192981346396199347⟩, ⟨false, 395102246075582746⟩, ⟨false, 643866430296362974⟩, ⟨false, 873494908038620854⟩, ⟨false, 1032468469552492387⟩, ⟨false, 1113993372892939382⟩, ⟨false, 1144094875664796756⟩, ⟨false, 1151672876362606974⟩, ⟨false, 1152838722623808557⟩, ⟨false, 1152921504606852456⟩],
    cdfMidTbl := [⟨⟨false, 206677746396295⟩, ⟨false, 206677746396297⟩⟩, ⟨⟨false, 2736975204704343⟩, ⟨false, 2736975204704358⟩⟩, ⟨⟨false, 17034384143881785⟩, ⟨false, 17034384143881956⟩⟩, ⟨⟨false, 66404401419294047⟩, ⟨false, 66404401419294504⟩⟩, ⟨⟨false, 182639636266745052⟩, ⟨false, 182639636266746224⟩⟩, ⟨⟨false, 379675286794560294⟩, ⟨false, 379675286794562753⟩⟩, ⟨⟨false, 627085747651493382⟩, ⟨false, 627085747651497557⟩⟩, ⟨⟨false, 860083948652681862⟩, ⟨false, 860083948652689469⟩⟩, ⟨⟨false, 1024653066350124177⟩, ⟨false, 1024653066350133071⟩⟩, ⟨⟨false, 1110754492545657497⟩, ⟨false, 1110754492545667106⟩⟩, ⟨⟨false, 1143188816199897147⟩, ⟨false, 1143188816199907042⟩⟩, ⟨⟨false, 1151519255902795395⟩, ⟨false, 1151519255902805446⟩⟩, ⟨⟨false, 1152826784464577162⟩, ⟨false, 1152826784464587226⟩⟩, ⟨⟨false, 1152921504606842159⟩, ⟨false, 1152921504606852225⟩⟩] }

private theorem rc0_b0_p48_eq :
    rc0_b0_p48 = buildProbSlabCache spec_b0_p48.n
      spec_b0_p48.rootBoxShift.pL spec_b0_p48.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p48_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_1 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 0
      spec_b0_p48.rootBoxShift t_b0_p48_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_2 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 1
      spec_b0_p48.rootBoxShift t_b0_p48_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_3 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 2
      spec_b0_p48.rootBoxShift t_b0_p48_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_4 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 3
      spec_b0_p48.rootBoxShift t_b0_p48_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_5 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 4
      spec_b0_p48.rootBoxShift t_b0_p48_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_6 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 5
      spec_b0_p48.rootBoxShift t_b0_p48_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_7 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_8 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))

private theorem ok_b0_p48_8 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_8 = true := by
  prawitz_kernel_rfl

private def pc_b0_p48_9 : ProbSlabCache :=
  { n := 13, pL := ⟨96, 200⟩, pU := ⟨97, 200⟩,
    massTbl := [(⟨false, 206677746396295⟩, ⟨false, 234338263345861⟩), (⟨false, 2530297458308048⟩, ⟨false, 2812059160150344⟩), (⟨false, 14297408939177442⟩, ⟨false, 15574481502371142⟩), (⟨false, 49370017275412262⟩, ⟨false, 52713629700333030⟩), (⟨false, 116235234847451005⟩, ⟨false, 121646837769998970⟩), (⟨false, 197035650527815242⟩, ⟨false, 202120899679383399⟩), (⟨false, 247410460856933088⟩, ⟨false, 248764184220780228⟩), (⟨false, 229628477742256164⟩, ⟨false, 232998201001191912⟩), (⟨false, 158973561513870246⟩, ⟨false, 164569117697443602⟩), (⟨false, 81524903340446280⟩, ⟨false, 86101426195534035⟩), (⟨false, 30101502771856802⟩, ⟨false, 32434323654239936⟩), (⟨false, 7578000697810140⟩, ⟨false, 8330439702898404⟩), (⟨false, 1165846261201557⟩, ⟨false, 1307528561781780⟩), (⟨false, 82781983043897⟩, ⟨false, 94720142264999⟩)],
    cumHiTbl := [⟨false, 234338263345861⟩, ⟨false, 3046397423496205⟩, ⟨false, 18620878925867347⟩, ⟨false, 71334508626200377⟩, ⟨false, 192981346396199347⟩, ⟨false, 395102246075582746⟩, ⟨false, 643866430296362974⟩, ⟨false, 873494908038620854⟩, ⟨false, 1032468469552492387⟩, ⟨false, 1113993372892939382⟩, ⟨false, 1144094875664796756⟩, ⟨false, 1151672876362606974⟩, ⟨false, 1152838722623808557⟩, ⟨false, 1152921504606852456⟩],
    cdfMidTbl := [⟨⟨false, 220107247832242⟩, ⟨false, 220107247832244⟩⟩, ⟨⟨false, 2887977222765080⟩, ⟨false, 2887977222765095⟩⟩, ⟨⟨false, 17812583169490802⟩, ⟨false, 17812583169490895⟩⟩, ⟨⟨false, 68835028298152094⟩, ⟨false, 68835028298152473⟩⟩, ⟨⟨false, 187764157643944574⟩, ⟨false, 187764157643945668⟩⟩, ⟨⟨false, 387358261676449184⟩, ⟨false, 387358261676451565⟩⟩, ⟨⟨false, 635484909523619276⟩, ⟨false, 635484909523625089⟩⟩, ⟨⟨false, 866830044956006252⟩, ⟨false, 866830044956013781⟩⟩, ⟨⟨false, 1028603998356189662⟩, ⟨false, 1028603998356198478⟩⟩, ⟨⟨false, 1112399953821126377⟩, ⟨false, 1112399953821135908⟩⟩, ⟨⟨false, 1143651392284377955⟩, ⟨false, 1143651392284387772⟩⟩, ⟨⟨false, 1151598068995059859⟩, ⟨false, 1151598068995069754⟩⟩, ⟨⟨false, 1152832939047524921⟩, ⟨false, 1152832939047534829⟩⟩, ⟨⟨false, 1152921504606843299⟩, ⟨false, 1152921504606853209⟩⟩] }

private theorem pc_b0_p48_9_eq :
    pc_b0_p48_9 = buildProbSlabCache spec_b0_p48.n ⟨96, 200⟩ ⟨97, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p48_10 : ProbSlabCache :=
  { n := 13, pL := ⟨97, 200⟩, pU := ⟨98, 200⟩,
    massTbl := [(⟨false, 182058948089865⟩, ⟨false, 206677746396297⟩), (⟨false, 2273951959475378⟩, ⟨false, 2530297458308061⟩), (⟨false, 13108664236975710⟩, ⟨false, 14297408939177598⟩), (⟨false, 46180196233528786⟩, ⟨false, 49370017275412548⟩), (⟨false, 110923020364848835⟩, ⟨false, 116235234847451720⟩), (⟨false, 191831576395679649⟩, ⟨false, 197035650527816529⟩), (⟨false, 245745025970935920⟩, ⟨false, 247410460856934804⟩), (⟨false, 232998201001188480⟩, ⟨false, 236107966128940620⟩), (⟨false, 164569117697442315⟩, ⟨false, 170136622651736169⟩), (⟨false, 86101426195533320⟩, ⟨false, 90813665685567110⟩), (⟨false, 32434323654239650⟩, ⟨false, 34900938185041500⟩), (⟨false, 8330439702898248⟩, ⟨false, 9145165620679374⟩), (⟨false, 1307528561781767⟩, ⟨false, 1464421945795068⟩), (⟨false, 94720142264997⟩, ⟨false, 108230279553481⟩)],
    cumHiTbl := [⟨false, 206677746396297⟩, ⟨false, 2736975204704358⟩, ⟨false, 17034384143881956⟩, ⟨false, 66404401419294504⟩, ⟨false, 182639636266746224⟩, ⟨false, 379675286794562753⟩, ⟨false, 627085747651497557⟩, ⟨false, 860083948652689469⟩, ⟨false, 1024653066350133071⟩, ⟨false, 1110754492545667106⟩, ⟨false, 1143188816199907042⟩, ⟨false, 1151519255902805446⟩, ⟨false, 1152826784464587226⟩, ⟨false, 1152921504606852225⟩],
    cdfMidTbl := [⟨⟨false, 194008182122613⟩, ⟨false, 194008182122614⟩⟩, ⟨⟨false, 2593084970809555⟩, ⟨false, 2593084970809582⟩⟩, ⟨⟨false, 16285376886730147⟩, ⟨false, 16285376886730330⟩⟩, ⟨⟨false, 64041419422745961⟩, ⟨false, 64041419422746430⟩⟩, ⟨⟨false, 177607618136442261⟩, ⟨false, 177607618136443445⟩⟩, ⟨⟨false, 372055109592576177⟩, ⟨false, 372055109592578648⟩⟩, ⟨⟨false, 618671440219866801⟩, ⟨false, 618671440219870988⟩⟩, ⟨⟨false, 853257705938509353⟩, ⟨false, 853257705938515256⟩⟩, ⟨⟨false, 1020614980871930640⟩, ⟨false, 1020614980871937830⟩⟩, ⟨⟨false, 1109055817218860850⟩, ⟨false, 1109055817218868755⟩⟩, ⟨⟨false, 1142706476902083146⟩, ⟨false, 1142706476902091337⟩⟩, ⟨⟨false, 1151436248926333670⟩, ⟨false, 1151436248926342017⟩⟩, ⟨⟨false, 1152820237174080710⟩, ⟨false, 1152820237174089070⟩⟩, ⟨⟨false, 1152921504606842688⟩, ⟨false, 1152921504606851050⟩⟩] }

private theorem pc_b0_p48_10_eq :
    pc_b0_p48_10 = buildProbSlabCache spec_b0_p48.n ⟨97, 200⟩ ⟨98, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p48_11 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩))

private theorem ok_b0_p48_11 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_9 spec_b0_p48 6
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_12 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))

private theorem ok_b0_p48_12 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_9 spec_b0_p48 6
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_13 : SlimCountTreeJ := .split 3 t_b0_p48_11 t_b0_p48_12

private theorem ok_b0_p48_13 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_9 spec_b0_p48 6
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_11 ok_b0_p48_12

private def t_b0_p48_14 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))

private theorem ok_b0_p48_14 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_9 spec_b0_p48 6
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨51771, 2000000⟩, lamU := ⟨103542, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_15 : SlimCountTreeJ := .split 1 t_b0_p48_13 t_b0_p48_14

private theorem ok_b0_p48_15 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_9 spec_b0_p48 6
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨51771, 2000000⟩, lamU := ⟨103542, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_13 ok_b0_p48_14

private def t_b0_p48_16 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))

private theorem ok_b0_p48_16 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_10 spec_b0_p48 6
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_17 : SlimCountTreeJ := .split 0 t_b0_p48_15 t_b0_p48_16

private theorem ok_b0_p48_17 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_17 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p48_9_eq pc_b0_p48_10_eq ok_b0_p48_15 ok_b0_p48_16

private def t_b0_p48_18 : SlimCountTreeJ := .split 3 t_b0_p48_8 t_b0_p48_17

private theorem ok_b0_p48_18 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_8 ok_b0_p48_17

private def t_b0_p48_19 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p48_19 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨51771, 1000000⟩, lamU := ⟨103542, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_20 : SlimCountTreeJ := .split 1 t_b0_p48_18 t_b0_p48_19

private theorem ok_b0_p48_20 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨51771, 1000000⟩, lamU := ⟨103542, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_18 ok_b0_p48_19

private def t_b0_p48_21 : SlimCountTreeJ := .split 3 t_b0_p48_7 t_b0_p48_20

private theorem ok_b0_p48_21 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_7 ok_b0_p48_20

private def t_b0_p48_22 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_22 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_23 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))

private theorem ok_b0_p48_23 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_24 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩))

private theorem ok_b0_p48_24 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_9 spec_b0_p48 6
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_25 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))

private theorem ok_b0_p48_25 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_9 spec_b0_p48 6
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_26 : SlimCountTreeJ := .split 3 t_b0_p48_24 t_b0_p48_25

private theorem ok_b0_p48_26 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_9 spec_b0_p48 6
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_24 ok_b0_p48_25

private def t_b0_p48_27 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))

private theorem ok_b0_p48_27 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_9 spec_b0_p48 6
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨51771, 2000000⟩, lamU := ⟨103542, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_27 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_28 : SlimCountTreeJ := .split 1 t_b0_p48_26 t_b0_p48_27

private theorem ok_b0_p48_28 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_9 spec_b0_p48 6
      { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨51771, 2000000⟩, lamU := ⟨103542, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_26 ok_b0_p48_27

private def t_b0_p48_29 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))

private theorem ok_b0_p48_29 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_10 spec_b0_p48 6
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_30 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 4 (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 25364116154746464⟩), (false, ⟨false, 24425856361347953⟩), (false, ⟨false, 23956726464648697⟩), (false, ⟨false, 23722161516299069⟩), (false, ⟨false, 23604879042124255⟩), (false, ⟨false, 23575558423580551⟩), (false, ⟨false, 23560898114308699⟩), (true, ⟨false, 5629558760391065⟩), (true, ⟨false, 4691298966992554⟩), (true, ⟨false, 4222169070293298⟩), (true, ⟨false, 3987604121943670⟩), (true, ⟨false, 3870321647768856⟩), (true, ⟨false, 3811680410681449⟩), (true, ⟨false, 3782359792137746⟩), (true, ⟨false, 3767699482865894⟩), (true, ⟨false, 3760369328229968⟩), (true, ⟨false, 3758536789570986⟩)], [(false, ⟨false, 23559963949093866⟩)], (.coupledZero 10)⟩, [], [8], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))

private theorem ok_b0_p48_30 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_10 spec_b0_p48 6
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_31 : SlimCountTreeJ := .split 3 t_b0_p48_29 t_b0_p48_30

private theorem ok_b0_p48_31 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_10 spec_b0_p48 6
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_29 ok_b0_p48_30

private def t_b0_p48_32 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))

private theorem ok_b0_p48_32 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_10 spec_b0_p48 6
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨51771, 2000000⟩, lamU := ⟨103542, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_32 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_33 : SlimCountTreeJ := .split 1 t_b0_p48_31 t_b0_p48_32

private theorem ok_b0_p48_33 :
    checkJointSubtreeFast sqN_b0_p48 pc_b0_p48_10 spec_b0_p48 6
      { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_33 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨51771, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨51771, 2000000⟩, lamU := ⟨103542, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_31 ok_b0_p48_32

private def t_b0_p48_34 : SlimCountTreeJ := .split 0 t_b0_p48_28 t_b0_p48_33

private theorem ok_b0_p48_34 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_34 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨96, 200⟩, pU := ⟨97, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨97, 200⟩, pU := ⟨98, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p48_9_eq pc_b0_p48_10_eq ok_b0_p48_28 ok_b0_p48_33

private def t_b0_p48_35 : SlimCountTreeJ := .split 3 t_b0_p48_23 t_b0_p48_34

private theorem ok_b0_p48_35 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_23 ok_b0_p48_34

private def t_b0_p48_36 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p48_36 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨51771, 1000000⟩, lamU := ⟨103542, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_36 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_37 : SlimCountTreeJ := .split 1 t_b0_p48_35 t_b0_p48_36

private theorem ok_b0_p48_37 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨51771, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨51771, 1000000⟩, lamU := ⟨103542, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_35 ok_b0_p48_36

private def t_b0_p48_38 : SlimCountTreeJ := .split 3 t_b0_p48_22 t_b0_p48_37

private theorem ok_b0_p48_38 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_22 ok_b0_p48_37

private def t_b0_p48_39 : SlimCountTreeJ := .split 2 t_b0_p48_21 t_b0_p48_38

private theorem ok_b0_p48_39 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_21 ok_b0_p48_38

private def t_b0_p48_40 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_b0_p48_40 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ } t_b0_p48_40 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_41 : SlimCountTreeJ := .split 3 t_b0_p48_39 t_b0_p48_40

private theorem ok_b0_p48_41 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 6
      spec_b0_p48.rootBoxShift t_b0_p48_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨51771, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨17117, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_39 ok_b0_p48_40

private def t_b0_p48_42 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) .leafJointInward)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p48_42 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 7
      spec_b0_p48.rootBoxShift t_b0_p48_42 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_43 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_43 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 8
      spec_b0_p48.rootBoxShift t_b0_p48_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_44 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_44 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 9
      spec_b0_p48.rootBoxShift t_b0_p48_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_45 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_45 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 10
      spec_b0_p48.rootBoxShift t_b0_p48_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_46 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_46 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 11
      spec_b0_p48.rootBoxShift t_b0_p48_46 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_47 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_47 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 12
      spec_b0_p48.rootBoxShift t_b0_p48_47 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_48 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p48_48 :
    checkJointSubtreeFast sqN_b0_p48 rc0_b0_p48 spec_b0_p48 13
      spec_b0_p48.rootBoxShift t_b0_p48_48 = true := by
  prawitz_kernel_rfl

private def roots_b0_p48 : List SlimCountTreeJ :=
  [t_b0_p48_1, t_b0_p48_2, t_b0_p48_3, t_b0_p48_4, t_b0_p48_5, t_b0_p48_6, t_b0_p48_41, t_b0_p48_42, t_b0_p48_43, t_b0_p48_44, t_b0_p48_45, t_b0_p48_46, t_b0_p48_47, t_b0_p48_48]

private theorem roots_b0_p48_ok :
    checkJointCountForestFast spec_b0_p48 roots_b0_p48 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p48_eq rc0_b0_p48_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p48_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p48_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p48_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p48_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p48_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p48_6
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p48_41
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p48_42
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p48_43
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p48_44
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p48_45
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p48_46
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p48_47
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p48_48
    (by decide)))))))))))))))

theorem b0_p48_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p48 P H) :
    Real.sqrt (spec_b0_p48.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p48.n H - gaussianCDF (H / Real.sqrt (spec_b0_p48.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p48_ok

end BerryEsseen.Data.Finite12To14.N13

end
