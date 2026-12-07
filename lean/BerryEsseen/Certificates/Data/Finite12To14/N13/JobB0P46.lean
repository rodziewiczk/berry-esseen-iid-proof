module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p46 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨46, 100⟩, pU := ⟨47, 100⟩,
    lamMax := ⟨22719, 125000⟩, d0 := ⟨63089, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨538241, 500000⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨19, 10⟩,
    outer0 := ⟨641, 1600⟩, outer1 := ⟨691, 1600⟩,
    hMinus := ⟨705117, 500000⟩, hPlus := ⟨40763, 31250⟩,
    dCap := ⟨334083, 500000⟩,
    bCharge := ⟨8009, 200000⟩, gCharge := ⟨2489033, 250000⟩, hCharge := ⟨691187, 200000⟩,
    gapA := ⟨392563, 500000⟩, gapB := ⟨461059, 500000⟩,
    quads := [
    { a := ⟨false, 240931, 500000⟩, fPlus := ⟨false, 62791, 250000⟩, fMinus := ⟨false, 164613, 500000⟩, qBudget := ⟨475747, 1000000⟩ },
    { a := ⟨false, 529023, 1000000⟩, fPlus := ⟨false, 62791, 250000⟩, fMinus := ⟨false, 164613, 500000⟩, qBudget := ⟨281313, 500000⟩ },
    { a := ⟨false, 120497, 250000⟩, fPlus := ⟨false, 125573, 500000⟩, fMinus := ⟨false, 329311, 1000000⟩, qBudget := ⟨118997, 250000⟩ },
    { a := ⟨false, 21167, 40000⟩, fPlus := ⟨false, 125573, 500000⟩, fMinus := ⟨false, 329311, 1000000⟩, qBudget := ⟨140721, 250000⟩ },
    { a := ⟨false, 184149, 500000⟩, fPlus := ⟨false, 62609, 250000⟩, fMinus := ⟨false, 166253, 500000⟩, qBudget := ⟨485097, 1000000⟩ },
    { a := ⟨false, 408159, 1000000⟩, fPlus := ⟨false, 62609, 250000⟩, fMinus := ⟨false, 166253, 500000⟩, qBudget := ⟨572637, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 15133, 500000⟩, ⟨false, 105807, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p46 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_b0_p46_eq :
    sqN_b0_p46 = sqrtCheckedF (DInterval.ofNat spec_b0_p46.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p46 : ProbSlabCache :=
  { n := 13, pL := ⟨46, 100⟩, pU := ⟨47, 100⟩,
    massTbl := [(⟨false, 300182966175002⟩, ⟨false, 382753012491950⟩), (⟨false, 3460599855338236⟩, ⟨false, 4238635212410859⟩), (⟨false, 18413003003875116⟩, ⟨false, 21664135530099972⟩), (⟨false, 59871211025178982⟩, ⟨false, 67666991223645528⟩), (⟨false, 132733345197330735⟩, ⟨false, 144105629457763545⟩), (⟨false, 211872471767814429⟩, ⟨false, 220961965168570626⟩), (⟨false, 250515878568232992⟩, ⟨false, 250984687297893120⟩), (⟨false, 213788531457106320⟩, ⟨false, 222155590428434520⟩), (⟨false, 136587117319818165⟩, ⟨false, 147754425709478016⟩), (⟨false, 64639993793329240⟩, ⟨false, 72793060884124295⟩), (⟨false, 22025479366615868⟩, ⟨false, 25820934804179944⟩), (⟨false, 5117030559920838⟩, ⟨false, 6244857302554728⟩), (⟨false, 726491993075173⟩, ⟨false, 922982054151170⟩), (⟨false, 47604888435126⟩, ⟨false, 62961039978382⟩)],
    cumHiTbl := [⟨false, 382753012491950⟩, ⟨false, 4621388224902809⟩, ⟨false, 26285523755002781⟩, ⟨false, 93952514978648309⟩, ⟨false, 238058144436411854⟩, ⟨false, 459020109604982480⟩, ⟨false, 709989255228545132⟩, ⟨false, 923777786685653168⟩, ⟨false, 1060364904005472620⟩, ⟨false, 1125004897798803290⟩, ⟨false, 1147030377165419730⟩, ⟨false, 1152147407725340724⟩, ⟨false, 1152873899718415936⟩, ⟨false, 1152921504606851064⟩],
    cdfMidTbl := [⟨⟨false, 339155532652115⟩, ⟨false, 339155532652116⟩⟩, ⟨⟨false, 4171296083833486⟩, ⟨false, 4171296083833513⟩⟩, ⟨⟨false, 24155729986255930⟩, ⟨false, 24155729986256113⟩⟩, ⟨⟨false, 87844439899583572⟩, ⟨false, 87844439899584041⟩⟩, ⟨⟨false, 226233459103777187⟩, ⟨false, 226233459103778371⟩⟩, ⟨⟨false, 442741139615757902⟩, ⟨false, 442741139615760373⟩⟩, ⟨⟨false, 693647236657679366⟩, ⟨false, 693647236657683553⟩⟩, ⟨⟨false, 911724498572619794⟩, ⟨false, 911724498572625697⟩⟩, ⟨⟨false, 1053882339867640202⟩, ⟨false, 1053882339867647392⟩⟩, ⟨⟨false, 1122525534262431647⟩, ⟨false, 1122525534262439552⟩⟩, ⟨⟨false, 1146390271005293805⟩, ⟨false, 1146390271005301996⟩⟩, ⟨⟨false, 1152047247684357957⟩, ⟨false, 1152047247684366226⟩⟩, ⟨⟨false, 1152866716268708373⟩, ⟨false, 1152866716268716655⟩⟩, ⟨⟨false, 1152921504606842512⟩, ⟨false, 1152921504606850796⟩⟩] }

private theorem rc0_b0_p46_eq :
    rc0_b0_p46 = buildProbSlabCache spec_b0_p46.n
      spec_b0_p46.rootBoxShift.pL spec_b0_p46.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p46_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_1 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 0
      spec_b0_p46.rootBoxShift t_b0_p46_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_2 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 1
      spec_b0_p46.rootBoxShift t_b0_p46_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_3 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 2
      spec_b0_p46.rootBoxShift t_b0_p46_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_4 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 3
      spec_b0_p46.rootBoxShift t_b0_p46_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_5 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 4
      spec_b0_p46.rootBoxShift t_b0_p46_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_6 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_b0_p46_6 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      spec_b0_p46.rootBoxShift t_b0_p46_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_7 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_b0_p46_7 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨22719, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_8 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))

private theorem ok_b0_p46_8 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨22719, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_8 = true := by
  prawitz_kernel_rfl

private def pc_b0_p46_9 : ProbSlabCache :=
  { n := 13, pL := ⟨92, 200⟩, pU := ⟨93, 200⟩,
    massTbl := [(⟨false, 339155532652115⟩, ⟨false, 382753012491950⟩), (⟨false, 3832140551181371⟩, ⟨false, 4238635212410859⟩), (⟨false, 19984433902422444⟩, ⟨false, 21664135530099972⟩), (⟨false, 63688709913327642⟩, ⟨false, 67666991223645528⟩), (⟨false, 138389019204193615⟩, ⟨false, 144105629457763545⟩), (⟨false, 216507680511980715⟩, ⟨false, 220961965168570626⟩), (⟨false, 250906097041921464⟩, ⟨false, 250984687297893120⟩), (⟨false, 213788531457106320⟩, ⟨false, 218077261914942144⟩), (⟨false, 136587117319818165⟩, ⟨false, 142157841295021695⟩), (⟨false, 64639993793329240⟩, ⟨false, 68643194394792160⟩), (⟨false, 22025479366615868⟩, ⟨false, 23864736742862444⟩), (⟨false, 5117030559920838⟩, ⟨false, 5656976679064230⟩), (⟨false, 726491993075173⟩, ⟨false, 819468584350429⟩), (⟨false, 47604888435126⟩, ⟨false, 54788338134141⟩)],
    cumHiTbl := [⟨false, 382753012491950⟩, ⟨false, 4621388224902809⟩, ⟨false, 26285523755002781⟩, ⟨false, 93952514978648309⟩, ⟨false, 238058144436411854⟩, ⟨false, 459020109604982480⟩, ⟨false, 709989255228545132⟩, ⟨false, 923777786685653168⟩, ⟨false, 1060364904005472620⟩, ⟨false, 1125004897798803290⟩, ⟨false, 1147030377165419730⟩, ⟨false, 1152147407725340724⟩, ⟨false, 1152873899718415936⟩, ⟨false, 1152921504606851064⟩],
    cdfMidTbl := [⟨⟨false, 360346104476685⟩, ⟨false, 360346104476686⟩⟩, ⟨⟨false, 4391194389436805⟩, ⟨false, 4391194389436832⟩⟩, ⟨⟨false, 25201620418765793⟩, ⟨false, 25201620418765976⟩⟩, ⟨⟨false, 90859321146958795⟩, ⟨false, 90859321146959264⟩⟩, ⟨⟨false, 232099723876211050⟩, ⟨false, 232099723876212234⟩⟩, ⟨⟨false, 450858115080123610⟩, ⟨false, 450858115080126081⟩⟩, ⟨⟨false, 701836734445852150⟩, ⟨false, 701836734445856337⟩⟩, ⟨⟨false, 917795081341943950⟩, ⟨false, 917795081341949853⟩⟩, ⟨⟨false, 1057163549396980027⟩, ⟨false, 1057163549396987217⟩⟩, ⟨⟨false, 1123786718880653687⟩, ⟨false, 1123786718880661592⟩⟩, ⟨⟨false, 1146717484191313465⟩, ⟨false, 1146717484191321656⟩⟩, ⟨⟨false, 1152098699729332903⟩, ⟨false, 1152098699729341250⟩⟩, ⟨⟨false, 1152870424438273673⟩, ⟨false, 1152870424438282046⟩⟩, ⟨⟨false, 1152921504606843993⟩, ⟨false, 1152921504606852367⟩⟩] }

private theorem pc_b0_p46_9_eq :
    pc_b0_p46_9 = buildProbSlabCache spec_b0_p46.n ⟨92, 200⟩ ⟨93, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p46_10 : ProbSlabCache :=
  { n := 13, pL := ⟨93, 200⟩, pU := ⟨94, 200⟩,
    massTbl := [(⟨false, 300182966175002⟩, ⟨false, 339155532652116⟩), (⟨false, 3460599855338236⟩, ⟨false, 3832140551181397⟩), (⟨false, 18413003003875116⟩, ⟨false, 19984433902422600⟩), (⟨false, 59871211025178982⟩, ⟨false, 63688709913327928⟩), (⟨false, 132733345197330735⟩, ⟨false, 138389019204194330⟩), (⟨false, 211872471767814429⟩, ⟨false, 216507680511982002⟩), (⟨false, 250515878568232992⟩, ⟨false, 250906097041923180⟩), (⟨false, 218077261914940428⟩, ⟨false, 222155590428434520⟩), (⟨false, 142157841295020408⟩, ⟨false, 147754425709478016⟩), (⟨false, 68643194394791445⟩, ⟨false, 72793060884124295⟩), (⟨false, 23864736742862158⟩, ⟨false, 25820934804179944⟩), (⟨false, 5656976679064152⟩, ⟨false, 6244857302554728⟩), (⟨false, 819468584350416⟩, ⟨false, 922982054151170⟩), (⟨false, 54788338134139⟩, ⟨false, 62961039978382⟩)],
    cumHiTbl := [⟨false, 339155532652116⟩, ⟨false, 4171296083833513⟩, ⟨false, 24155729986256113⟩, ⟨false, 87844439899584041⟩, ⟨false, 226233459103778371⟩, ⟨false, 442741139615760373⟩, ⟨false, 693647236657683553⟩, ⟨false, 911724498572625697⟩, ⟨false, 1053882339867647392⟩, ⟨false, 1122525534262439552⟩, ⟨false, 1146390271005301996⟩, ⟨false, 1152047247684366226⟩, ⟨false, 1152866716268716655⟩, ⟨false, 1152921504606850796⟩],
    cdfMidTbl := [⟨⟨false, 319120495239450⟩, ⟨false, 319120495239452⟩⟩, ⟨⟨false, 3961289152174206⟩, ⟨false, 3961289152174221⟩⟩, ⟨⟨false, 23146797288703746⟩, ⟨false, 23146797288703917⟩⟩, ⟨⟨false, 84906719412086086⟩, ⟨false, 84906719412086543⟩⟩, ⟨⟨false, 220459600128899646⟩, ⟨false, 220459600128900818⟩⟩, ⟨⟨false, 434671335571525281⟩, ⟨false, 434671335571527740⟩⟩, ⟨⟨false, 685423101003581169⟩, ⟨false, 685423101003585344⟩⟩, ⟨⟨false, 905566669716231609⟩, ⟨false, 905566669716237500⟩⟩, ⟨⟨false, 1050520357565757879⟩, ⟨false, 1050520357565765057⟩⟩, ⟨⟨false, 1121220252265448564⟩, ⟨false, 1121220252265456457⟩⟩, ⟨⟨false, 1146048196507405706⟩, ⟨false, 1146048196507413885⟩⟩, ⟨⟨false, 1151992915551254564⟩, ⟨false, 1151992915551262899⟩⟩, ⟨⟨false, 1152862760982553265⟩, ⟨false, 1152862760982561626⟩⟩, ⟨⟨false, 1152921504606841043⟩, ⟨false, 1152921504606849405⟩⟩] }

private theorem pc_b0_p46_10_eq :
    pc_b0_p46_10 = buildProbSlabCache spec_b0_p46.n ⟨93, 200⟩ ⟨94, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p46_11 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p46_11 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_9 spec_b0_p46 6
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨22719, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_12 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p46_12 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_9 spec_b0_p46 6
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨22719, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_13 : SlimCountTreeJ := .split 3 t_b0_p46_11 t_b0_p46_12

private theorem ok_b0_p46_13 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_9 spec_b0_p46 6
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨22719, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨22719, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ }) (rBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨22719, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_11 ok_b0_p46_12

private def t_b0_p46_14 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 29029376], [0, 0, 0, 24830015], [0, 0, 0, 20630654], [0, 0, 0, 16431293], [0, 0, 0, 12231932]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))

private theorem ok_b0_p46_14 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_9 spec_b0_p46 6
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨22719, 1000000⟩, lamU := ⟨45438, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_15 : SlimCountTreeJ := .split 1 t_b0_p46_13 t_b0_p46_14

private theorem ok_b0_p46_15 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_9 spec_b0_p46 6
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨22719, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨22719, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ }) (rBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨22719, 1000000⟩, lamU := ⟨45438, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_13 ok_b0_p46_14

private def t_b0_p46_16 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p46_16 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_10 spec_b0_p46 6
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨22719, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_17 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p46_17 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_10 spec_b0_p46 6
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨22719, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_18 : SlimCountTreeJ := .split 3 t_b0_p46_16 t_b0_p46_17

private theorem ok_b0_p46_18 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_10 spec_b0_p46 6
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨22719, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨22719, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ }) (rBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨22719, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_16 ok_b0_p46_17

private def t_b0_p46_19 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 19712143], [0, 0, 0, 16879012], [0, 0, 0, 14045881], [0, 0, 0, 11212750], [0, 0, 0, 8379619]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p46_19 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_10 spec_b0_p46 6
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨22719, 1000000⟩, lamU := ⟨45438, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_20 : SlimCountTreeJ := .split 1 t_b0_p46_18 t_b0_p46_19

private theorem ok_b0_p46_20 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_10 spec_b0_p46 6
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨22719, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨22719, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ }) (rBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨22719, 1000000⟩, lamU := ⟨45438, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_18 ok_b0_p46_19

private def t_b0_p46_21 : SlimCountTreeJ := .split 0 t_b0_p46_15 t_b0_p46_20

private theorem ok_b0_p46_21 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨22719, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_21 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨22719, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ }) (rBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨22719, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p46_9_eq pc_b0_p46_10_eq ok_b0_p46_15 ok_b0_p46_20

private def t_b0_p46_22 : SlimCountTreeJ := .split 3 t_b0_p46_8 t_b0_p46_21

private theorem ok_b0_p46_22 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨22719, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨22719, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨22719, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_8 ok_b0_p46_21

private def t_b0_p46_23 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)))))

private theorem ok_b0_p46_23 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨22719, 500000⟩, lamU := ⟨45438, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_24 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 22462394], [0, 0, 0, 20437239], [0, 0, 0, 18412084], [0, 0, 0, 16386930], [0, 0, 0, 14361775]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 22279349], [0, 0, 0, 20278969], [0, 0, 0, 18278590], [0, 0, 0, 16278210], [0, 0, 0, 14277830]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p46_24 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨22719, 500000⟩, lamU := ⟨45438, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_25 : SlimCountTreeJ := .split 2 t_b0_p46_23 t_b0_p46_24

private theorem ok_b0_p46_25 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨22719, 500000⟩, lamU := ⟨45438, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨22719, 500000⟩, lamU := ⟨45438, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨22719, 500000⟩, lamU := ⟨45438, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_23 ok_b0_p46_24

private def t_b0_p46_26 : SlimCountTreeJ := .split 1 t_b0_p46_22 t_b0_p46_25

private theorem ok_b0_p46_26 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨22719, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨22719, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨22719, 500000⟩, lamU := ⟨45438, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_22 ok_b0_p46_25

private def t_b0_p46_27 : SlimCountTreeJ := .split 3 t_b0_p46_7 t_b0_p46_26

private theorem ok_b0_p46_27 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨22719, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨22719, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨22719, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_7 ok_b0_p46_26

private def t_b0_p46_28 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.ownSingle 10)⟩, [], [4], 1, true⟩))) .leafJointInward) (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1942756], [0, 0, 0, 3982084], [0, 0, 0, 6021412]⟩) (.active ⟨[0, 0, 0, 5233882], [0, 0, 0, 3194554], [0, 0, 0, 1155226], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward))

private theorem ok_b0_p46_28 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨22719, 250000⟩, lamU := ⟨45438, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_29 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 11851937257465551⟩), (false, ⟨false, 10582727994780829⟩), (false, ⟨false, 9948123363438468⟩), (false, ⟨false, 9868797784520672⟩), (false, ⟨false, 9858882087155947⟩), (false, ⟨false, 9857642624985356⟩), (true, ⟨false, 22604592678009362⟩), (true, ⟨false, 21335383415324640⟩), (true, ⟨false, 20700778783982279⟩), (true, ⟨false, 20621453205064483⟩), (true, ⟨false, 20581790415605585⟩), (true, ⟨false, 20561959020876136⟩), (true, ⟨false, 20552043323511412⟩), (true, ⟨false, 20547085474829050⟩)], [(false, ⟨false, 9789627138374199⟩), (false, ⟨false, 9772623266721410⟩), (false, ⟨false, 9764121330895015⟩), (false, ⟨false, 9759870362981818⟩), (false, ⟨false, 9757744879025219⟩), (false, ⟨false, 9756682137046920⟩), (false, ⟨false, 9756150766057770⟩), (false, ⟨false, 9755885080563195⟩), (false, ⟨false, 9755752237815908⟩), (true, ⟨false, 20517028517192229⟩), (true, ⟨false, 20502000038373818⟩), (true, ⟨false, 20498242918669215⟩), (true, ⟨false, 20497773278706139⟩), (true, ⟨false, 20497538458724601⟩), (true, ⟨false, 20497421048733832⟩), (false, ⟨false, 9741932440762164⟩), (false, ⟨false, 9738477491498728⟩), (false, ⟨false, 9736750016867010⟩), (false, ⟨false, 9736318148209080⟩), (false, ⟨false, 9736102213880115⟩), (false, ⟨false, 9735994246715633⟩), (true, ⟨false, 20494051932358098⟩), (true, ⟨false, 20492367374170231⟩), (true, ⟨false, 20491946234623264⟩), (true, ⟨false, 20491840949736522⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 12807736879959775⟩), (false, ⟨false, 12370959611476816⟩), (false, ⟨false, 12152570977235337⟩), (false, ⟨false, 12097973818674967⟩), (false, ⟨false, 12070675239394782⟩), (false, ⟨false, 12068969078189770⟩), (true, ⟨false, 23560392300503586⟩), (true, ⟨false, 22686837763537669⟩), (true, ⟨false, 22632240604977299⟩), (true, ⟨false, 22618591315337206⟩), (true, ⟨false, 22611766670517160⟩), (true, ⟨false, 22608354348107137⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 12894165267743209⟩), (false, ⟨false, 11147363115490200⟩), (false, ⟨false, 11038187980974386⟩), (false, ⟨false, 11024541089159909⟩), (false, ⟨false, 11021129366206289⟩), (false, ⟨false, 11019423504729479⟩), (true, ⟨false, 23346308519351894⟩), (true, ⟨false, 21599506367098885⟩), (true, ⟨false, 21381156098067258⟩), (true, ⟨false, 21326568530809351⟩), (true, ⟨false, 21324862669332541⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 4, true⟩))) .leafJointInward))

private theorem ok_b0_p46_29 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨22719, 250000⟩, lamU := ⟨45438, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_30 : SlimCountTreeJ := .split 2 t_b0_p46_28 t_b0_p46_29

private theorem ok_b0_p46_30 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨22719, 250000⟩, lamU := ⟨45438, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨22719, 250000⟩, lamU := ⟨45438, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨22719, 250000⟩, lamU := ⟨45438, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_28 ok_b0_p46_29

private def t_b0_p46_31 : SlimCountTreeJ := .split 1 t_b0_p46_27 t_b0_p46_30

private theorem ok_b0_p46_31 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨22719, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨22719, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨22719, 250000⟩, lamU := ⟨45438, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_27 ok_b0_p46_30

private def t_b0_p46_32 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2363397], [0, 0, 0, 3196115], [0, 0, 0, 4028834], [0, 0, 0, 4861552], [0, 0, 0, 5694271]⟩) (.active ⟨[0, 0, 0, 804253], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2338623], [0, 0, 0, 3177852], [0, 0, 0, 4017083], [0, 0, 0, 4856313], [0, 0, 0, 5695543]⟩) (.active ⟨[0, 0, 0, 823000], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_b0_p46_32 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨22719, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_32 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_33 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p46_33 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨22719, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_34 : SlimCountTreeJ := .split 3 t_b0_p46_32 t_b0_p46_33

private theorem ok_b0_p46_34 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨22719, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨22719, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨22719, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_32 ok_b0_p46_33

private def t_b0_p46_35 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p46_35 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨22719, 250000⟩, lamU := ⟨45438, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_36 : SlimCountTreeJ := .split 1 t_b0_p46_34 t_b0_p46_35

private theorem ok_b0_p46_36 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨22719, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ } t_b0_p46_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨22719, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨22719, 250000⟩, lamU := ⟨45438, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_34 ok_b0_p46_35

private def t_b0_p46_37 : SlimCountTreeJ := .split 3 t_b0_p46_31 t_b0_p46_36

private theorem ok_b0_p46_37 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      spec_b0_p46.rootBoxShift t_b0_p46_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨22719, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨22719, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨63089, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_31 ok_b0_p46_36

private def t_b0_p46_38 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p46_38 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 7
      spec_b0_p46.rootBoxShift t_b0_p46_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_39 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_39 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 8
      spec_b0_p46.rootBoxShift t_b0_p46_39 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_40 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_40 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 9
      spec_b0_p46.rootBoxShift t_b0_p46_40 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_41 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_41 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 10
      spec_b0_p46.rootBoxShift t_b0_p46_41 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_42 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_42 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 11
      spec_b0_p46.rootBoxShift t_b0_p46_42 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_43 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_43 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 12
      spec_b0_p46.rootBoxShift t_b0_p46_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_44 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_44 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 13
      spec_b0_p46.rootBoxShift t_b0_p46_44 = true := by
  prawitz_kernel_rfl

private def roots_b0_p46 : List SlimCountTreeJ :=
  [t_b0_p46_1, t_b0_p46_2, t_b0_p46_3, t_b0_p46_4, t_b0_p46_5, t_b0_p46_6, t_b0_p46_37, t_b0_p46_38, t_b0_p46_39, t_b0_p46_40, t_b0_p46_41, t_b0_p46_42, t_b0_p46_43, t_b0_p46_44]

private theorem roots_b0_p46_ok :
    checkJointCountForestFast spec_b0_p46 roots_b0_p46 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p46_eq rc0_b0_p46_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p46_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p46_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p46_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p46_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p46_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p46_6
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p46_37
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p46_38
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p46_39
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p46_40
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p46_41
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p46_42
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p46_43
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p46_44
    (by decide)))))))))))))))

theorem b0_p46_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p46 P H) :
    Real.sqrt (spec_b0_p46.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p46.n H - gaussianCDF (H / Real.sqrt (spec_b0_p46.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p46_ok

end BerryEsseen.Data.Finite12To14.N13

end
