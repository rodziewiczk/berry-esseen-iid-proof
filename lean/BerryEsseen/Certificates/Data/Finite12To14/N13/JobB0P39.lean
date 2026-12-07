module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p39 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨39, 100⟩, pU := ⟨40, 100⟩,
    lamMax := ⟨167679, 500000⟩, d0 := ⟨29921, 250000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨418587, 1000000⟩, outer1 := ⟨511807, 1000000⟩,
    hMinus := ⟨823733, 500000⟩, hPlus := ⟨392017, 250000⟩,
    dCap := ⟨202271, 200000⟩,
    bCharge := ⟨1019, 125000⟩, gCharge := ⟨4191059, 500000⟩, hCharge := ⟨1495719, 500000⟩,
    gapA := ⟨537247, 1000000⟩, gapB := ⟨237347, 250000⟩,
    quads := [
    { a := ⟨false, 407823, 500000⟩, fPlus := ⟨false, 64237, 200000⟩, fMinus := ⟨false, 312129, 500000⟩, qBudget := ⟨454213, 1000000⟩ },
    { a := ⟨false, 425053, 500000⟩, fPlus := ⟨false, 64237, 200000⟩, fMinus := ⟨false, 312129, 500000⟩, qBudget := ⟨250443, 500000⟩ },
    { a := ⟨false, 407979, 500000⟩, fPlus := ⟨false, 160549, 500000⟩, fMinus := ⟨false, 312243, 500000⟩, qBudget := ⟨113617, 250000⟩ },
    { a := ⟨false, 850439, 1000000⟩, fPlus := ⟨false, 160549, 500000⟩, fMinus := ⟨false, 312243, 500000⟩, qBudget := ⟨10023, 20000⟩ },
    { a := ⟨false, 702721, 1000000⟩, fPlus := ⟨false, 317797, 1000000⟩, fMinus := ⟨false, 79137, 125000⟩, qBudget := ⟨116021, 250000⟩ },
    { a := ⟨false, 36671, 50000⟩, fPlus := ⟨false, 317797, 1000000⟩, fMinus := ⟨false, 79137, 125000⟩, qBudget := ⟨127779, 250000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 63831, 500000⟩, ⟨false, 253257, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p39 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_b0_p39_eq :
    sqN_b0_p39 = sqrtCheckedF (DInterval.ofNat spec_b0_p39.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p39 : ProbSlabCache :=
  { n := 13, pL := ⟨39, 100⟩, pU := ⟨40, 100⟩,
    massTbl := [(⟨false, 1505795499613635⟩, ⟨false, 1866756168051278⟩), (⟨false, 13050227663318170⟩, ⟨false, 15515497986917994⟩), (⟨false, 52200910653272706⟩, ⟨false, 59518467687521544⟩), (⟨false, 127602226041333186⟩, ⟨false, 139526899660911048⟩), (⟨false, 212670376735555310⟩, ⟨false, 223014306835063315⟩), (⟨false, 255204452082665943⟩, ⟨false, 256649251472482869⟩), (⟨false, 218782968468344280⟩, ⟨false, 226848401851259760⟩), (⟨false, 139877635578121584⟩, ⟨false, 151232267900840412⟩), (⟨false, 67072472797705947⟩, ⟨false, 75616133950421064⟩), (⟨false, 23823555911753455⟩, ⟨false, 28005975537193225⟩), (⟨false, 6092581511857984⟩, ⟨false, 7468260143251622⟩), (⟨false, 1062342826955904⟩, ⟨false, 1357865480591178⟩), (⟨false, 113200465167426⟩, ⟨false, 150873942287926⟩), (⟨false, 5567235991840⟩, ⟨false, 7737125245535⟩)],
    cumHiTbl := [⟨false, 1866756168051278⟩, ⟨false, 17382254154969272⟩, ⟨false, 76900721842490816⟩, ⟨false, 216427621503401864⟩, ⟨false, 439441928338465179⟩, ⟨false, 696091179810948048⟩, ⟨false, 914874148279294044⟩, ⟨false, 1054751783857417344⟩, ⟨false, 1121824256655124578⟩, ⟨false, 1145647812566878748⟩, ⟨false, 1151740394078737304⟩, ⟨false, 1152802736905693286⟩, ⟨false, 1152915937370860725⟩, ⟨false, 1152921504606852567⟩],
    cdfMidTbl := [⟨⟨false, 1677334231695126⟩, ⟨false, 1677334231695127⟩⟩, ⟨⟨false, 15913881801537217⟩, ⟨false, 15913881801537244⟩⟩, ⟨⟨false, 71683497901579789⟩, ⟨false, 71683497901579894⟩⟩, ⟨⟨false, 205192578868348439⟩, ⟨false, 205192578868348830⟩⟩, ⟨⟨false, 423110293669479069⟩, ⟨false, 423110293669480175⟩⟩, ⟨⟨false, 679208632882047207⟩, ⟨false, 679208632882049600⟩⟩, ⟨⟨false, 902148233959654335⟩, ⟨false, 902148233959658444⟩⟩, ⟨⟨false, 1047703841274786063⟩, ⟨false, 1047703841274791888⟩⟩, ⟨⟨false, 1118977971303063525⟩, ⟨false, 1118977971303070637⟩⟩, ⟨⟨false, 1144830387612676990⟩, ⟨false, 1144830387612684817⟩⟩, ⟨⟨false, 1151581927739815654⟩, ⟨false, 1151581927739823767⟩⟩, ⟨⟨false, 1152784117830072472⟩, ⟨false, 1152784117830080741⟩⟩, ⟨⟨false, 1152914934658075619⟩, ⟨false, 1152914934658083901⟩⟩, ⟨⟨false, 1152921504606843736⟩, ⟨false, 1152921504606852020⟩⟩] }

private theorem rc0_b0_p39_eq :
    rc0_b0_p39 = buildProbSlabCache spec_b0_p39.n
      spec_b0_p39.rootBoxShift.pL spec_b0_p39.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p39_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_1 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 0
      spec_b0_p39.rootBoxShift t_b0_p39_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_2 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 1
      spec_b0_p39.rootBoxShift t_b0_p39_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_3 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 2
      spec_b0_p39.rootBoxShift t_b0_p39_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_4 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 3
      spec_b0_p39.rootBoxShift t_b0_p39_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_5 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 4 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) .leafJointInward))))

private theorem ok_b0_p39_5 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨167679, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_6 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p39_6 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 1000000⟩, lamU := ⟨335358, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_7 : SlimCountTreeJ := .split 1 t_b0_p39_5 t_b0_p39_6

private theorem ok_b0_p39_7 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 4
      spec_b0_p39.rootBoxShift t_b0_p39_7 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨167679, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 1000000⟩, lamU := ⟨335358, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_5 ok_b0_p39_6

private def t_b0_p39_8 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_b0_p39_8 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨167679, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_9 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 120737685053209687⟩), (false, ⟨false, 112113564692266138⟩), (false, ⟨false, 107801504511794363⟩), (false, ⟨false, 107262496989235391⟩), (false, ⟨false, 107127745108595648⟩), (false, ⟨false, 107094057138435712⟩), (true, ⟨false, 120737685053209687⟩), (true, ⟨false, 112113564692266138⟩), (true, ⟨false, 107801504511794363⟩), (true, ⟨false, 107262496989235391⟩), (true, ⟨false, 107127745108595648⟩), (true, ⟨false, 107094057138435712⟩)], [], .fast⟩, [], [8], 3, true⟩))

private theorem ok_b0_p39_9 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨167679, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_9 = true := by
  prawitz_kernel_rfl

private def pc_b0_p39_10 : ProbSlabCache :=
  { n := 13, pL := ⟨78, 200⟩, pU := ⟨79, 200⟩,
    massTbl := [(⟨false, 1677334231695126⟩, ⟨false, 1866756168051278⟩), (⟨false, 14236547569842091⟩, ⟨false, 15515497986917994⟩), (⟨false, 55769616100042572⟩, ⟨false, 59518467687521544⟩), (⟨false, 133509080966768650⟩, ⟨false, 139526899660911048⟩), (⟨false, 217917714801130630⟩, ⟨false, 223014306835063315⟩), (⟨false, 256098339212568138⟩, ⟨false, 256649251472482869⟩), (⟨false, 218782968468344280⟩, ⟨false, 222939601077608844⟩), (⟨false, 139877635578121584⟩, ⟨false, 145555607315133444⟩), (⟨false, 67072472797705947⟩, ⟨false, 71274130028278749⟩), (⟨false, 23823555911753455⟩, ⟨false, 25852416309614180⟩), (⟨false, 6092581511857984⟩, ⟨false, 6751540127138950⟩), (⟨false, 1062342826955904⟩, ⟨false, 1202190090256974⟩), (⟨false, 113200465167426⟩, ⟨false, 130816828003160⟩), (⟨false, 5567235991840⟩, ⟨false, 6569948768119⟩)],
    cumHiTbl := [⟨false, 1866756168051278⟩, ⟨false, 17382254154969272⟩, ⟨false, 76900721842490816⟩, ⟨false, 216427621503401864⟩, ⟨false, 439441928338465179⟩, ⟨false, 696091179810948048⟩, ⟨false, 914874148279294044⟩, ⟨false, 1054751783857417344⟩, ⟨false, 1121824256655124578⟩, ⟨false, 1145647812566878748⟩, ⟨false, 1151740394078737304⟩, ⟨false, 1152802736905693286⟩, ⟨false, 1152915937370860725⟩, ⟨false, 1152921504606852567⟩],
    cdfMidTbl := [⟨⟨false, 1769707165555281⟩, ⟨false, 1769707165555283⟩⟩, ⟨⟨false, 16633790807112184⟩, ⟨false, 16633790807112212⟩⟩, ⟨⟨false, 74255053318826566⟩, ⟨false, 74255053318826750⟩⟩, ⟨⟨false, 210759745167565494⟩, ⟨false, 210759745167566250⟩⟩, ⟨⟨false, 431245718626948554⟩, ⟨false, 431245718626950025⟩⟩, ⟨⟨false, 687662739613045668⟩, ⟨false, 687662739613048426⟩⟩, ⟨⟨false, 908554219968695772⟩, ⟨false, 908554219968700246⟩⟩, ⟨⟨false, 1051270114684073184⟩, ⟨false, 1051270114684081090⟩⟩, ⟨⟨false, 1120425656259117537⟩, ⟨false, 1120425656259126730⟩⟩, ⟨⟨false, 1145248290066346652⟩, ⟨false, 1145248290066356560⟩⟩, ⟨⟨false, 1151663357568790824⟩, ⟨false, 1151663357568801018⟩⟩, ⟨⟨false, 1152793734221858928⟩, ⟨false, 1152793734221869278⟩⟩, ⟨⟨false, 1152915455164610427⟩, ⟨false, 1152915455164620803⟩⟩, ⟨⟨false, 1152921504606842775⟩, ⟨false, 1152921504606853152⟩⟩] }

private theorem pc_b0_p39_10_eq :
    pc_b0_p39_10 = buildProbSlabCache spec_b0_p39.n ⟨78, 200⟩ ⟨79, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p39_11 : ProbSlabCache :=
  { n := 13, pL := ⟨79, 200⟩, pU := ⟨80, 200⟩,
    massTbl := [(⟨false, 1505795499613635⟩, ⟨false, 1677334231695127⟩), (⟨false, 13050227663318170⟩, ⟨false, 14236547569842117⟩), (⟨false, 52200910653272706⟩, ⟨false, 55769616100042650⟩), (⟨false, 127602226041333186⟩, ⟨false, 133509080966768936⟩), (⟨false, 212670376735555310⟩, ⟨false, 217917714801131345⟩), (⟨false, 255204452082665943⟩, ⟨false, 256098339212569425⟩), (⟨false, 222939601077607128⟩, ⟨false, 226848401851259760⟩), (⟨false, 145555607315131728⟩, ⟨false, 151232267900840412⟩), (⟨false, 71274130028277462⟩, ⟨false, 75616133950421064⟩), (⟨false, 25852416309613465⟩, ⟨false, 28005975537193225⟩), (⟨false, 6751540127138664⟩, ⟨false, 7468260143251622⟩), (⟨false, 1202190090256818⟩, ⟨false, 1357865480591178⟩), (⟨false, 130816828003147⟩, ⟨false, 150873942287926⟩), (⟨false, 6569948768117⟩, ⟨false, 7737125245535⟩)],
    cumHiTbl := [⟨false, 1677334231695127⟩, ⟨false, 15913881801537244⟩, ⟨false, 71683497901579894⟩, ⟨false, 205192578868348830⟩, ⟨false, 423110293669480175⟩, ⟨false, 679208632882049600⟩, ⟨false, 902148233959658444⟩, ⟨false, 1047703841274791888⟩, ⟨false, 1118977971303070637⟩, ⟨false, 1144830387612684817⟩, ⟨false, 1151581927739823767⟩, ⟨false, 1152784117830080741⟩, ⟨false, 1152914934658083901⟩, ⟨false, 1152921504606852020⟩],
    cdfMidTbl := [⟨⟨false, 1589430000425624⟩, ⟨false, 1589430000425625⟩⟩, ⟨⟨false, 15221595190798080⟩, ⟨false, 15221595190798107⟩⟩, ⟨⟨false, 69184605944388642⟩, ⟨false, 69184605944388747⟩⟩, ⟨⟨false, 199725831128385698⟩, ⟨false, 199725831128386089⟩⟩, ⟨⟨false, 415037602956762493⟩, ⟨false, 415037602956763599⟩⟩, ⟨⟨false, 670731499625979499⟩, ⟨false, 670731499625981892⟩⟩, ⟨⟨false, 895657251052842271⟩, ⟨false, 895657251052846380⟩⟩, ⟨⟨false, 1044052248882183391⟩, ⟨false, 1044052248882189216⟩⟩, ⟨⟨false, 1117480064198153077⟩, ⟨false, 1117480064198161476⟩⟩, ⟨⟨false, 1144393440489621887⟩, ⟨false, 1144393440489631001⟩⟩, ⟨⟨false, 1151495891660316481⟩, ⟨false, 1151495891660325881⟩⟩, ⟨⟨false, 1152773850622376521⟩, ⟨false, 1152773850622386077⟩⟩, ⟨⟨false, 1152914373080860305⟩, ⟨false, 1152914373080869887⟩⟩, ⟨⟨false, 1152921504606841448⟩, ⟨false, 1152921504606851031⟩⟩] }

private theorem pc_b0_p39_11_eq :
    pc_b0_p39_11 = buildProbSlabCache spec_b0_p39.n ⟨79, 200⟩ ⟨80, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p39_12 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p39_12 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_10 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_12 = true := by
  prawitz_kernel_rfl

private def pc_b0_p39_13 : ProbSlabCache :=
  { n := 13, pL := ⟨156, 400⟩, pU := ⟨157, 400⟩,
    massTbl := [(⟨false, 1769707165555281⟩, ⟨false, 1866756168051278⟩), (⟨false, 14864083641556903⟩, ⟨false, 15515497986917994⟩), (⟨false, 57621262511714382⟩, ⟨false, 59518467687521544⟩), (⟨false, 136504691848738928⟩, ⟨false, 139526899660911048⟩), (⟨false, 220485973459383060⟩, ⟨false, 223014306835063315⟩), (⟨false, 256417020986097114⟩, ⟨false, 256649251472482869⟩), (⟨false, 218782968468344280⟩, ⟨false, 220891480355651820⟩), (⟨false, 139877635578121584⟩, ⟨false, 142715894715380844⟩), (⟨false, 67072472797705947⟩, ⟨false, 69155541575045640⟩), (⟨false, 23823555911753455⟩, ⟨false, 24822633807229830⟩), (⟨false, 6092581511857984⟩, ⟨false, 6415067502444458⟩), (⟨false, 1062342826955904⟩, ⟨false, 1130376653068260⟩), (⟨false, 113200465167426⟩, ⟨false, 121720942751525⟩), (⟨false, 5567235991840⟩, ⟨false, 6049442232349⟩)],
    cumHiTbl := [⟨false, 1866756168051278⟩, ⟨false, 17382254154969272⟩, ⟨false, 76900721842490816⟩, ⟨false, 216427621503401864⟩, ⟨false, 439441928338465179⟩, ⟨false, 696091179810948048⟩, ⟨false, 914874148279294044⟩, ⟨false, 1054751783857417344⟩, ⟨false, 1121824256655124578⟩, ⟨false, 1145647812566878748⟩, ⟨false, 1151740394078737304⟩, ⟨false, 1152802736905693286⟩, ⟨false, 1152915937370860725⟩, ⟨false, 1152921504606852567⟩],
    cdfMidTbl := [⟨⟨false, 1817633861352682⟩, ⟨false, 1817633861352684⟩⟩, ⟨⟨false, 17004393988342549⟩, ⟨false, 17004393988342564⟩⟩, ⟨⟨false, 75568532629999561⟩, ⟨false, 75568532629999654⟩⟩, ⟨⟨false, 213581078381693603⟩, ⟨false, 213581078381693982⟩⟩, ⟨⟨false, 435336349533029668⟩, ⟨false, 435336349533030762⟩⟩, ⟨⟨false, 691880332626792604⟩, ⟨false, 691880332626794985⟩⟩, ⟨⟨false, 911725005339585160⟩, ⟨false, 911725005339589257⟩⟩, ⟨⟨false, 1053021478766903512⟩, ⟨false, 1053021478766909325⟩⟩, ⟨⟨false, 1121131021142802679⟩, ⟨false, 1121131021142809779⟩⟩, ⟨⟨false, 1145450307891212904⟩, ⟨false, 1145450307891220719⟩⟩, ⟨⟨false, 1151702411999838994⟩, ⟨false, 1151702411999847095⟩⟩, ⟨⟨false, 1152798310031946496⟩, ⟨false, 1152798310031954675⟩⟩, ⟨⟨false, 1152915700888910773⟩, ⟨false, 1152915700888918978⟩⟩, ⟨⟨false, 1152921504606843141⟩, ⟨false, 1152921504606851347⟩⟩] }

private theorem pc_b0_p39_13_eq :
    pc_b0_p39_13 = buildProbSlabCache spec_b0_p39.n ⟨156, 400⟩ ⟨157, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p39_14 : ProbSlabCache :=
  { n := 13, pL := ⟨157, 400⟩, pU := ⟨158, 400⟩,
    massTbl := [(⟨false, 1677334231695126⟩, ⟨false, 1769707165555283⟩), (⟨false, 14236547569842091⟩, ⟨false, 14864083641556916⟩), (⟨false, 55769616100042572⟩, ⟨false, 57621262511714538⟩), (⟨false, 133509080966768650⟩, ⟨false, 136504691848739214⟩), (⟨false, 217917714801130630⟩, ⟨false, 220485973459383775⟩), (⟨false, 256098339212568138⟩, ⟨false, 256417020986098401⟩), (⟨false, 220891480355650104⟩, ⟨false, 222939601077608844⟩), (⟨false, 142715894715377412⟩, ⟨false, 145555607315133444⟩), (⟨false, 69155541575044353⟩, ⟨false, 71274130028278749⟩), (⟨false, 24822633807229115⟩, ⟨false, 25852416309614180⟩), (⟨false, 6415067502444172⟩, ⟨false, 6751540127138950⟩), (⟨false, 1130376653068104⟩, ⟨false, 1202190090256974⟩), (⟨false, 121720942751499⟩, ⟨false, 130816828003160⟩), (⟨false, 6049442232348⟩, ⟨false, 6569948768119⟩)],
    cumHiTbl := [⟨false, 1769707165555283⟩, ⟨false, 16633790807112199⟩, ⟨false, 74255053318826737⟩, ⟨false, 210759745167565951⟩, ⟨false, 431245718626949726⟩, ⟨false, 687662739613048127⟩, ⟨false, 908554219968699947⟩, ⟨false, 1051270114684080791⟩, ⟨false, 1120425656259126431⟩, ⟨false, 1145248290066356261⟩, ⟨false, 1151663357568800719⟩, ⟨false, 1152793734221868979⟩, ⟨false, 1152915455164620504⟩, ⟨false, 1152921504606852853⟩],
    cdfMidTbl := [⟨⟨false, 1722949350823871⟩, ⟨false, 1722949350823873⟩⟩, ⟨⟨false, 16270325828398604⟩, ⟨false, 16270325828398632⟩⟩, ⟨⟨false, 72960102204926990⟩, ⟨false, 72960102204927096⟩⟩, ⟨⟨false, 207963590276865762⟩, ⟨false, 207963590276866154⟩⟩, ⟨⟨false, 427170284826663002⟩, ⟨false, 427170284826664109⟩⟩, ⟨⟨false, 683438729795188277⟩, ⟨false, 683438729795190671⟩⟩, ⟨⟨false, 905361919252468445⟩, ⟨false, 905361919252472555⟩⟩, ⟨⟨false, 1049497599003072701⟩, ⟨false, 1049497599003078527⟩⟩, ⟨⟨false, 1119708020324887475⟩, ⟨false, 1119708020324894588⟩⟩, ⟨⟨false, 1145041677502861620⟩, ⟨false, 1145041677502869448⟩⟩, ⟨⟨false, 1151623204934665230⟩, ⟨false, 1151623204934673344⟩⟩, ⟨⟨false, 1152789005013963084⟩, ⟨false, 1152789005013971354⟩⟩, ⟨⟨false, 1152915199867907698⟩, ⟨false, 1152915199867915994⟩⟩, ⟨⟨false, 1152921504606843868⟩, ⟨false, 1152921504606852165⟩⟩] }

private theorem pc_b0_p39_14_eq :
    pc_b0_p39_14 = buildProbSlabCache spec_b0_p39.n ⟨157, 400⟩ ⟨158, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p39_15 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [10], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13861310], [0, 0, 0, 13333701], [0, 0, 0, 12806093], [0, 0, 0, 12278484], [0, 0, 0, 11750876]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 116964633655971103⟩), (false, ⟨false, 108610016966258881⟩), (false, ⟨false, 104432708621402770⟩), (false, ⟨false, 103910545078295756⟩), (false, ⟨false, 103780004192519002⟩), (true, ⟨false, 116964633655971103⟩), (true, ⟨false, 108610016966258881⟩), (true, ⟨false, 104432708621402770⟩), (true, ⟨false, 103910545078295756⟩), (true, ⟨false, 103780004192519002⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 21320231], [0, 0, 0, 19206426], [0, 0, 0, 17092621], [0, 0, 0, 14978815], [0, 0, 0, 12865010]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p39_15 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_13 spec_b0_p39 5
      { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_16 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9474424], [0, 0, 0, 9115415], [0, 0, 0, 8756405], [0, 0, 0, 8397395], [0, 0, 0, 8038385]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16067622], [0, 0, 0, 15020397], [0, 0, 0, 13973173], [0, 0, 0, 12925948], [0, 0, 0, 11878723]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p39_16 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_14 spec_b0_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_17 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 116964633655971103⟩), (false, ⟨false, 108610016966258881⟩), (false, ⟨false, 104432708621402770⟩), (false, ⟨false, 103910545078295756⟩), (true, ⟨false, 116964633655971103⟩), (true, ⟨false, 108610016966258881⟩), (true, ⟨false, 104432708621402770⟩), (true, ⟨false, 103910545078295756⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 21264665], [0, 0, 0, 20213413], [0, 0, 0, 19162161], [0, 0, 0, 18110908], [0, 0, 0, 17059656]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16216625], [0, 0, 0, 15167738], [0, 0, 0, 14118851], [0, 0, 0, 13069964], [0, 0, 0, 12021077]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p39_17 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_14 spec_b0_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨167679, 16000000⟩, lamU := ⟨335358, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_18 : SlimCountTreeJ := .split 1 t_b0_p39_16 t_b0_p39_17

private theorem ok_b0_p39_18 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_14 spec_b0_p39 5
      { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨167679, 16000000⟩, lamU := ⟨335358, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_16 ok_b0_p39_17

private def t_b0_p39_19 : SlimCountTreeJ := .split 0 t_b0_p39_15 t_b0_p39_18

private theorem ok_b0_p39_19 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_10 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_19 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨156, 400⟩, pU := ⟨157, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨157, 400⟩, pU := ⟨158, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_13_eq pc_b0_p39_14_eq ok_b0_p39_15 ok_b0_p39_18

private def t_b0_p39_20 : SlimCountTreeJ := .split 3 t_b0_p39_12 t_b0_p39_19

private theorem ok_b0_p39_20 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_10 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_12 ok_b0_p39_19

private def t_b0_p39_21 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 113191582258732520⟩), (false, ⟨false, 105106469240251625⟩), (false, ⟨false, 104601149676596569⟩), (false, ⟨false, 104474819785682805⟩), (false, ⟨false, 104411654840225923⟩), (false, ⟨false, 104380072367497482⟩), (true, ⟨false, 113191582258732520⟩), (true, ⟨false, 105106469240251625⟩), (true, ⟨false, 104601149676596569⟩), (true, ⟨false, 104474819785682805⟩), (true, ⟨false, 104411654840225923⟩), (true, ⟨false, 104380072367497482⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 29819011], [0, 0, 0, 27705205], [0, 0, 0, 25591400], [0, 0, 0, 23477595], [0, 0, 0, 21363789]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109418530861493937⟩), (false, ⟨false, 105510726187869153⟩), (false, ⟨false, 105022250603666055⟩), (false, ⟨false, 104961191155640667⟩), (true, ⟨false, 109418530861493937⟩), (true, ⟨false, 105510726187869153⟩), (true, ⟨false, 105022250603666055⟩), (true, ⟨false, 104961191155640667⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 29863022], [0, 0, 0, 27749217], [0, 0, 0, 25635411], [0, 0, 0, 23521606], [0, 0, 0, 21407801]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20630951], [0, 0, 0, 18517146], [0, 0, 0, 16403341], [0, 0, 0, 14289535], [0, 0, 0, 12175730]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20598338], [0, 0, 0, 18500564], [0, 0, 0, 16402790], [0, 0, 0, 14305016], [0, 0, 0, 12207242]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20784401], [0, 0, 0, 18686627], [0, 0, 0, 16588853], [0, 0, 0, 14491079], [0, 0, 0, 12393305]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p39_21 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_10 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨167679, 8000000⟩, lamU := ⟨335358, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_22 : SlimCountTreeJ := .split 1 t_b0_p39_20 t_b0_p39_21

private theorem ok_b0_p39_22 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_10 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨167679, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨167679, 8000000⟩, lamU := ⟨335358, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_20 ok_b0_p39_21

private def t_b0_p39_23 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p39_23 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_23 = true := by
  prawitz_kernel_rfl

private def pc_b0_p39_24 : ProbSlabCache :=
  { n := 13, pL := ⟨158, 400⟩, pU := ⟨159, 400⟩,
    massTbl := [(⟨false, 1589430000425624⟩, ⟨false, 1677334231695127⟩), (⟨false, 13632165190372456⟩, ⟨false, 14236547569842117⟩), (⟨false, 53963010753590562⟩, ⟨false, 55769616100042650⟩), (⟨false, 130541225183997056⟩, ⟨false, 133509080966768936⟩), (⟨false, 215311771828376795⟩, ⟨false, 217917714801131345⟩), (⟨false, 255693896669217006⟩, ⟨false, 256098339212569425⟩), (⟨false, 222939601077607128⟩, ⟨false, 224925751426864488⟩), (⟨false, 145555607315131728⟩, ⟨false, 148394997829342836⟩), (⟨false, 71274130028277462⟩, ⟨false, 73427815315972260⟩), (⟨false, 25852416309613465⟩, ⟨false, 26913376291469525⟩), (⟨false, 6751540127138664⟩, ⟨false, 7102451170694880⟩), (⟨false, 1202190090256818⟩, ⟨false, 1277958962060196⟩), (⟨false, 130816828003147⟩, ⟨false, 140522458483810⟩), (⟨false, 6569948768117⟩, ⟨false, 7131525981144⟩)],
    cumHiTbl := [⟨false, 1677334231695127⟩, ⟨false, 15913881801537244⟩, ⟨false, 71683497901579894⟩, ⟨false, 205192578868348830⟩, ⟨false, 423110293669480175⟩, ⟨false, 679208632882049600⟩, ⟨false, 902148233959658444⟩, ⟨false, 1047703841274791888⟩, ⟨false, 1118977971303070637⟩, ⟨false, 1144830387612684817⟩, ⟨false, 1151581927739823767⟩, ⟨false, 1152784117830080741⟩, ⟨false, 1152914934658083901⟩, ⟨false, 1152921504606852020⟩],
    cdfMidTbl := [⟨⟨false, 1632836157079321⟩, ⟨false, 1632836157079323⟩⟩, ⟨⟨false, 15564342996259199⟩, ⟨false, 15564342996259214⟩⟩, ⟨⟨false, 70425059369178695⟩, ⟨false, 70425059369178788⟩⟩, ⟨⟨false, 202446672890483345⟩, ⟨false, 202446672890483724⟩⟩, ⟨⟨false, 419065987001526045⟩, ⟨false, 419065987001527854⟩⟩, ⟨⟨false, 674972779199789394⟩, ⟨false, 674972779199792490⟩⟩, ⟨⟨false, 898913298528566502⟩, ⟨false, 898913298528571314⟩⟩, ⟨⟨false, 1045888753243312302⟩, ⟨false, 1045888753243318830⟩⟩, ⟨⟨false, 1118235366821843880⟩, ⟨false, 1118235366821851695⟩⟩, ⟨⟨false, 1144614336806194435⟩, ⟨false, 1144614336806202965⟩⟩, ⟨⟨false, 1151539499112644823⟩, ⟨false, 1151539499112653925⟩⟩, ⟨⟨false, 1152779067972692679⟩, ⟨false, 1152779067972701859⟩⟩, ⟨⟨false, 1152914659183401841⟩, ⟨false, 1152914659183411047⟩⟩, ⟨⟨false, 1152921504606844237⟩, ⟨false, 1152921504606853444⟩⟩] }

private theorem pc_b0_p39_24_eq :
    pc_b0_p39_24 = buildProbSlabCache spec_b0_p39.n ⟨158, 400⟩ ⟨159, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p39_25 : ProbSlabCache :=
  { n := 13, pL := ⟨159, 400⟩, pU := ⟨160, 400⟩,
    massTbl := [(⟨false, 1505795499613635⟩, ⟨false, 1589430000425625⟩), (⟨false, 13050227663318170⟩, ⟨false, 13632165190372482⟩), (⟨false, 52200910653272706⟩, ⟨false, 53963010753590640⟩), (⟨false, 127602226041333186⟩, ⟨false, 130541225183997342⟩), (⟨false, 212670376735555310⟩, ⟨false, 215311771828377510⟩), (⟨false, 255204452082665943⟩, ⟨false, 255693896669218293⟩), (⟨false, 224925751426862772⟩, ⟨false, 226848401851259760⟩), (⟨false, 148394997829341120⟩, ⟨false, 151232267900840412⟩), (⟨false, 73427815315969686⟩, ⟨false, 75616133950421064⟩), (⟨false, 26913376291468810⟩, ⟨false, 28005975537193225⟩), (⟨false, 7102451170694594⟩, ⟨false, 7468260143251622⟩), (⟨false, 1277958962060040⟩, ⟨false, 1357865480591178⟩), (⟨false, 140522458483784⟩, ⟨false, 150873942287926⟩), (⟨false, 7131525981143⟩, ⟨false, 7737125245535⟩)],
    cumHiTbl := [⟨false, 1589430000425625⟩, ⟨false, 15221595190798107⟩, ⟨false, 69184605944388747⟩, ⟨false, 199725831128386089⟩, ⟨false, 415037602956763599⟩, ⟨false, 670731499625981892⟩, ⟨false, 895657251052846380⟩, ⟨false, 1044052248882189216⟩, ⟨false, 1117480064198161476⟩, ⟨false, 1144393440489631001⟩, ⟨false, 1151495891660325881⟩, ⟨false, 1152773850622386077⟩, ⟨false, 1152914373080869887⟩, ⟨false, 1152921504606851031⟩],
    cdfMidTbl := [⟨⟨false, 1547091150048602⟩, ⟨false, 1547091150048603⟩⟩, ⟨⟨false, 14885525659927080⟩, ⟨false, 14885525659927107⟩⟩, ⟨⟨false, 67961957368674306⟩, ⟨false, 67961957368674411⟩⟩, ⟨⟨false, 197030009250860008⟩, ⟨false, 197030009250860399⟩⟩, ⟨⟨false, 411025375937020353⟩, ⟨false, 411025375937021459⟩⟩, ⟨⟨false, 666485125523699991⟩, ⟨false, 666485125523702384⟩⟩, ⟨⟨false, 892380233266320879⟩, ⟨false, 892380233266324988⟩⟩, ⟨⟨false, 1042194244430346087⟩, ⟨false, 1042194244430351912⟩⟩, ⟨⟨false, 1116711920461517031⟩, ⟨false, 1116711920461524143⟩⟩, ⟨⟨false, 1144167613062513691⟩, ⟨false, 1144167613062522233⟩⟩, ⟨⟨false, 1151451077461447557⟩, ⟨false, 1151451077461456385⟩⟩, ⟨⟨false, 1152768460835059239⟩, ⟨false, 1152768460835068223⟩⟩, ⟨⟨false, 1152914075975801479⟩, ⟨false, 1152914075975810489⟩⟩, ⟨⟨false, 1152921504606842064⟩, ⟨false, 1152921504606851075⟩⟩] }

private theorem pc_b0_p39_25_eq :
    pc_b0_p39_25 = buildProbSlabCache spec_b0_p39.n ⟨159, 400⟩ ⟨160, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p39_26 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p39_26 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_24 spec_b0_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_27 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16066162], [0, 0, 0, 15023027], [0, 0, 0, 13979892], [0, 0, 0, 12936757], [0, 0, 0, 11893622]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [12], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13866837], [0, 0, 0, 13347753], [0, 0, 0, 12828669], [0, 0, 0, 12309586], [0, 0, 0, 11790502]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16063036], [0, 0, 0, 15024051], [0, 0, 0, 13985066], [0, 0, 0, 12946082], [0, 0, 0, 11907097]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p39_27 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_24 spec_b0_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_27 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_28 : SlimCountTreeJ := .split 3 t_b0_p39_26 t_b0_p39_27

private theorem ok_b0_p39_28 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_24 spec_b0_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_26 ok_b0_p39_27

private def t_b0_p39_29 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 5, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11072217], [0, 0, 0, 10361457], [0, 0, 0, 9650697], [0, 0, 0, 8939938], [0, 0, 0, 8229178]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p39_29 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_24 spec_b0_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨167679, 16000000⟩, lamU := ⟨335358, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_30 : SlimCountTreeJ := .split 1 t_b0_p39_28 t_b0_p39_29

private theorem ok_b0_p39_30 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_24 spec_b0_p39 5
      { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨167679, 16000000⟩, lamU := ⟨335358, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_28 ok_b0_p39_29

private def t_b0_p39_31 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p39_31 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_25 spec_b0_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_31 = true := by
  prawitz_kernel_rfl

private def pc_b0_p39_32 : ProbSlabCache :=
  { n := 13, pL := ⟨318, 800⟩, pU := ⟨319, 800⟩,
    massTbl := [(⟨false, 1547091150048602⟩, ⟨false, 1589430000425625⟩), (⟨false, 13338434509878478⟩, ⟨false, 13632165190372482⟩), (⟨false, 53076431708747226⟩, ⟨false, 53963010753590640⟩), (⟨false, 129068051882185702⟩, ⟨false, 130541225183997342⟩), (⟨false, 213995366686160345⟩, ⟨false, 215311771828377510⟩), (⟨false, 255459749586679638⟩, ⟨false, 255693896669218293⟩), (⟨false, 224925751426862772⟩, ⟨false, 225895107742622604⟩), (⟨false, 148394997829341120⟩, ⟨false, 149814011164026924⟩), (⟨false, 73427815315969686⟩, ⟨false, 74517676031172231⟩), (⟨false, 26913376291468810⟩, ⟨false, 27455692600998090⟩), (⟨false, 7102451170694594⟩, ⟨false, 7283464398934152⟩), (⟨false, 1277958962060040⟩, ⟨false, 1317383373611838⟩), (⟨false, 140522458483784⟩, ⟨false, 145615140742266⟩), (⟨false, 7131525981143⟩, ⟨false, 7428631040586⟩)],
    cumHiTbl := [⟨false, 1589430000425625⟩, ⟨false, 15221595190798107⟩, ⟨false, 69184605944388747⟩, ⟨false, 199725831128386089⟩, ⟨false, 415037602956763599⟩, ⟨false, 670731499625981892⟩, ⟨false, 895657251052846380⟩, ⟨false, 1044052248882189216⟩, ⟨false, 1117480064198161476⟩, ⟨false, 1144393440489631001⟩, ⟨false, 1151495891660325881⟩, ⟨false, 1152773850622386077⟩, ⟨false, 1152914373080869887⟩, ⟨false, 1152921504606851031⟩],
    cdfMidTbl := [⟨⟨false, 1568128680332178⟩, ⟨false, 1568128680332180⟩⟩, ⟨⟨false, 15052732628235370⟩, ⟨false, 15052732628235385⟩⟩, ⟨⟨false, 68571067299975724⟩, ⟨false, 68571067299975817⟩⟩, ⟨⟨false, 198374795595193558⟩, ⟨false, 198374795595193937⟩⟩, ⟨⟨false, 413029455314959538⟩, ⟨false, 413029455314960632⟩⟩, ⟨⟨false, 668608928663540777⟩, ⟨false, 668608928663543158⟩⟩, ⟨⟨false, 894021354448305281⟩, ⟨false, 894021354448309378⟩⟩, ⟨⟨false, 1043125939313201513⟩, ⟨false, 1043125939313207326⟩⟩, ⟨⟨false, 1117097606415178586⟩, ⟨false, 1117097606415185686⟩⟩, ⟨⟨false, 1144281148554303386⟩, ⟨false, 1144281148554311201⟩⟩, ⟨⟨false, 1151473637170138194⟩, ⟨false, 1151473637170146295⟩⟩, ⟨⟨false, 1152771177597293868⟩, ⟨false, 1152771177597302125⟩⟩, ⟨⟨false, 1152914225927528925⟩, ⟨false, 1152914225927537195⟩⟩, ⟨⟨false, 1152921504606845142⟩, ⟨false, 1152921504606853414⟩⟩] }

private theorem pc_b0_p39_32_eq :
    pc_b0_p39_32 = buildProbSlabCache spec_b0_p39.n ⟨318, 800⟩ ⟨319, 800⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p39_33 : ProbSlabCache :=
  { n := 13, pL := ⟨319, 800⟩, pU := ⟨320, 800⟩,
    massTbl := [(⟨false, 1505795499613635⟩, ⟨false, 1547091150048603⟩), (⟨false, 13050227663318170⟩, ⟨false, 13338434509878504⟩), (⟨false, 52200910653272706⟩, ⟨false, 53076431708747304⟩), (⟨false, 127602226041333186⟩, ⟨false, 129068051882185988⟩), (⟨false, 212670376735555310⟩, ⟨false, 213995366686161060⟩), (⟨false, 255204452082665943⟩, ⟨false, 255459749586680925⟩), (⟨false, 225895107742620888⟩, ⟨false, 226848401851259760⟩), (⟨false, 149814011164025208⟩, ⟨false, 151232267900840412⟩), (⟨false, 74517676031170944⟩, ⟨false, 75616133950421064⟩), (⟨false, 27455692600996660⟩, ⟨false, 28005975537193225⟩), (⟨false, 7283464398933866⟩, ⟨false, 7468260143251622⟩), (⟨false, 1317383373611682⟩, ⟨false, 1357865480591178⟩), (⟨false, 145615140742240⟩, ⟨false, 150873942287926⟩), (⟨false, 7428631040585⟩, ⟨false, 7737125245535⟩)],
    cumHiTbl := [⟨false, 1547091150048603⟩, ⟨false, 14885525659927107⟩, ⟨false, 67961957368674411⟩, ⟨false, 197030009250860399⟩, ⟨false, 411025375937021459⟩, ⟨false, 666485125523702384⟩, ⟨false, 892380233266324988⟩, ⟨false, 1042194244430351912⟩, ⟨false, 1116711920461524143⟩, ⟨false, 1144167613062522233⟩, ⟨false, 1151451077461456385⟩, ⟨false, 1152768460835068223⟩, ⟨false, 1152914075975810489⟩, ⟨false, 1152921504606851075⟩],
    cdfMidTbl := [⟨⟨false, 1526314412000952⟩, ⟨false, 1526314412000953⟩⟩, ⟨⟨false, 14719960427080976⟩, ⟨false, 14719960427081003⟩⟩, ⟨⟨false, 67357253685995444⟩, ⟨false, 67357253685995549⟩⟩, ⟨⟨false, 195691466074795290⟩, ⟨false, 195691466074795681⟩⟩, ⟨⟨false, 409025393536925765⟩, ⟨false, 409025393536926871⟩⟩, ⟨⟨false, 664360131691912970⟩, ⟨false, 664360131691915363⟩⟩, ⟨⟨false, 890733905789778650⟩, ⟨false, 890733905789782759⟩⟩, ⟨⟨false, 1041257154123321878⟩, ⟨false, 1041257154123327703⟩⟩, ⟨⟨false, 1116322988424935033⟩, ⟨false, 1116322988424942145⟩⟩, ⟨⟨false, 1144052823156540468⟩, ⟨false, 1144052823156548295⟩⟩, ⟨⟨false, 1151428208960284712⟩, ⟨false, 1151428208960292825⟩⟩, ⟨⟨false, 1152765699697753052⟩, ⟨false, 1152765699697761243⟩⟩, ⟨⟨false, 1152913923176983411⟩, ⟨false, 1152913923176991615⟩⟩, ⟨⟨false, 1152921504606842387⟩, ⟨false, 1152921504606850593⟩⟩] }

private theorem pc_b0_p39_33_eq :
    pc_b0_p39_33 = buildProbSlabCache spec_b0_p39.n ⟨319, 800⟩ ⟨320, 800⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p39_34 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13869090], [0, 0, 0, 13351054], [0, 0, 0, 12833018], [0, 0, 0, 12314982], [0, 0, 0, 11796946]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13870961], [0, 0, 0, 13353980], [0, 0, 0, 12836999], [0, 0, 0, 12320017], [0, 0, 0, 11803036]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [12], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16058249], [0, 0, 0, 15023475], [0, 0, 0, 13988701], [0, 0, 0, 12953927], [0, 0, 0, 11919153]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p39_34 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_32 spec_b0_p39 5
      { pL := ⟨318, 800⟩, pU := ⟨319, 800⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_34 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_35 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [10], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [10], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))) (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16042664], [0, 0, 0, 15526745], [0, 0, 0, 15010826], [0, 0, 0, 14494907], [0, 0, 0, 13978988]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16039261], [0, 0, 0, 15524412], [0, 0, 0, 15009562], [0, 0, 0, 14494713], [0, 0, 0, 13979863]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13990802], [0, 0, 0, 13475550], [0, 0, 0, 12960298], [0, 0, 0, 12445046], [0, 0, 0, 11929793]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p39_35 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_33 spec_b0_p39 5
      { pL := ⟨319, 800⟩, pU := ⟨320, 800⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_36 : SlimCountTreeJ := .split 0 t_b0_p39_34 t_b0_p39_35

private theorem ok_b0_p39_36 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_25 spec_b0_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_36 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨318, 800⟩, pU := ⟨319, 800⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨319, 800⟩, pU := ⟨320, 800⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_32_eq pc_b0_p39_33_eq ok_b0_p39_34 ok_b0_p39_35

private def t_b0_p39_37 : SlimCountTreeJ := .split 3 t_b0_p39_31 t_b0_p39_36

private theorem ok_b0_p39_37 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_25 spec_b0_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_31 ok_b0_p39_36

private def t_b0_p39_38 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20289190], [0, 0, 0, 19254416], [0, 0, 0, 18219642], [0, 0, 0, 17184868], [0, 0, 0, 16150094]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20265279], [0, 0, 0, 19234774], [0, 0, 0, 18204270], [0, 0, 0, 17173766], [0, 0, 0, 16143261]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩))) (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11051151], [0, 0, 0, 10344387], [0, 0, 0, 9637622], [0, 0, 0, 8930857], [0, 0, 0, 8224093]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16143261], [0, 0, 0, 15112757], [0, 0, 0, 14082252], [0, 0, 0, 13051748], [0, 0, 0, 12021243]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))))

private theorem ok_b0_p39_38 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_25 spec_b0_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨167679, 16000000⟩, lamU := ⟨335358, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_39 : SlimCountTreeJ := .split 1 t_b0_p39_37 t_b0_p39_38

private theorem ok_b0_p39_39 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_25 spec_b0_p39 5
      { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨167679, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨167679, 16000000⟩, lamU := ⟨335358, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_37 ok_b0_p39_38

private def t_b0_p39_40 : SlimCountTreeJ := .split 0 t_b0_p39_30 t_b0_p39_39

private theorem ok_b0_p39_40 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_40 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨158, 400⟩, pU := ⟨159, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨159, 400⟩, pU := ⟨160, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_24_eq pc_b0_p39_25_eq ok_b0_p39_30 ok_b0_p39_39

private def t_b0_p39_41 : SlimCountTreeJ := .split 3 t_b0_p39_23 t_b0_p39_40

private theorem ok_b0_p39_41 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_23 ok_b0_p39_40

private def t_b0_p39_42 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20557959], [0, 0, 0, 18476713], [0, 0, 0, 16395466], [0, 0, 0, 14314219], [0, 0, 0, 12232972]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20742493], [0, 0, 0, 18661246], [0, 0, 0, 16579999], [0, 0, 0, 14498752], [0, 0, 0, 12417505]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20509909], [0, 0, 0, 18445670], [0, 0, 0, 16381430], [0, 0, 0, 14317191], [0, 0, 0, 12252952]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20692872], [0, 0, 0, 18628633], [0, 0, 0, 16564394], [0, 0, 0, 14500154], [0, 0, 0, 12435915]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p39_42 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨167679, 8000000⟩, lamU := ⟨335358, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_42 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_43 : SlimCountTreeJ := .split 1 t_b0_p39_41 t_b0_p39_42

private theorem ok_b0_p39_43 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨167679, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨167679, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨167679, 8000000⟩, lamU := ⟨335358, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_41 ok_b0_p39_42

private def t_b0_p39_44 : SlimCountTreeJ := .split 0 t_b0_p39_22 t_b0_p39_43

private theorem ok_b0_p39_44 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨167679, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_44 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨167679, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨167679, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_10_eq pc_b0_p39_11_eq ok_b0_p39_22 ok_b0_p39_43

private def t_b0_p39_45 : SlimCountTreeJ := .split 3 t_b0_p39_9 t_b0_p39_44

private theorem ok_b0_p39_45 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨167679, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨167679, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨167679, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_9 ok_b0_p39_44

private def t_b0_p39_46 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 .leafJointInward (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 26039329], [0, 0, 0, 24606521], [0, 0, 0, 23173713], [0, 0, 0, 21740906], [0, 0, 0, 20308098]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) .leafJointInward)))))

private theorem ok_b0_p39_46 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_10 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_46 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_47 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 37673102], [0, 0, 0, 35608862], [0, 0, 0, 33544623], [0, 0, 0, 31480383], [0, 0, 0, 29416144]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 26135326], [0, 0, 0, 24720990], [0, 0, 0, 23306653], [0, 0, 0, 21892316], [0, 0, 0, 20477979]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 25917268], [0, 0, 0, 24495748], [0, 0, 0, 23074229], [0, 0, 0, 21652709], [0, 0, 0, 20231190]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 25787233], [0, 0, 0, 24377330], [0, 0, 0, 22967427], [0, 0, 0, 21557524], [0, 0, 0, 20147620]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18295554], [0, 0, 0, 17300068], [0, 0, 0, 16304583], [0, 0, 0, 15309097], [0, 0, 0, 14313611]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))))

private theorem ok_b0_p39_47 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_47 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_48 : SlimCountTreeJ := .split 0 t_b0_p39_46 t_b0_p39_47

private theorem ok_b0_p39_48 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_48 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_10_eq pc_b0_p39_11_eq ok_b0_p39_46 ok_b0_p39_47

private def t_b0_p39_49 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20163945], [0, 0, 0, 18720187], [0, 0, 0, 17276430], [0, 0, 0, 15832672], [0, 0, 0, 14388915]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83220083779674230⟩), (false, ⟨false, 83003364811497995⟩), (false, ⟨false, 82949185069453936⟩), (false, ⟨false, 82922095198431906⟩), (true, ⟨false, 106867676853012794⟩), (true, ⟨false, 99932669871373275⟩), (true, ⟨false, 96465166380553515⟩), (true, ⟨false, 96031728444201045⟩), (true, ⟨false, 95815009476024810⟩), (true, ⟨false, 95706649991936692⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 20593200], [0, 0, 0, 19160392], [0, 0, 0, 17727584], [0, 0, 0, 16294776], [0, 0, 0, 14861968]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20640424], [0, 0, 0, 17765682], [0, 0, 0, 14890940], [0, 0, 0, 12016198], [0, 0, 0, 9141456]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14413628], [0, 0, 0, 12383868], [0, 0, 0, 10354108], [0, 0, 0, 8324349], [0, 0, 0, 6294589]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p39_49 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_10 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_49 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_50 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20934976], [0, 0, 0, 18870737], [0, 0, 0, 16806497], [0, 0, 0, 14742258], [0, 0, 0, 12678019]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20477979], [0, 0, 0, 17649305], [0, 0, 0, 14820631], [0, 0, 0, 11991957], [0, 0, 0, 9163284]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85706337275054129⟩), (false, ⟨false, 79584456041121691⟩), (false, ⟨false, 76523515424155472⟩), (false, ⟨false, 74993045115672362⟩), (false, ⟨false, 74610427538551584⟩), (false, ⟨false, 74514773144271389⟩), (false, ⟨false, 74490859545701340⟩), (true, ⟨false, 99869810869024480⟩), (true, ⟨false, 93747929635092042⟩), (true, ⟨false, 92982694480850487⟩), (true, ⟨false, 92791385692290098⟩), (true, ⟨false, 92695731298009903⟩), (true, ⟨false, 92671817699439854⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14568299], [0, 0, 0, 12571066], [0, 0, 0, 10573834], [0, 0, 0, 8576601], [0, 0, 0, 6579368]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_b0_p39_50 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_50 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_51 : SlimCountTreeJ := .split 0 t_b0_p39_49 t_b0_p39_50

private theorem ok_b0_p39_51 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_51 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_10_eq pc_b0_p39_11_eq ok_b0_p39_49 ok_b0_p39_50

private def t_b0_p39_52 : SlimCountTreeJ := .split 3 t_b0_p39_48 t_b0_p39_51

private theorem ok_b0_p39_52 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_48 ok_b0_p39_51

private def t_b0_p39_53 : SlimCountTreeJ := .split 1 t_b0_p39_45 t_b0_p39_52

private theorem ok_b0_p39_53 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨167679, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_53 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨167679, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_45 ok_b0_p39_52

private def t_b0_p39_54 : SlimCountTreeJ := .split 3 t_b0_p39_8 t_b0_p39_53

private theorem ok_b0_p39_54 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨167679, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_54 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨167679, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨167679, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_8 ok_b0_p39_53

private def t_b0_p39_55 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward))

private theorem ok_b0_p39_55 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_55 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_56 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_b0_p39_56 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_10 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_56 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_57 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_b0_p39_57 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_57 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_58 : SlimCountTreeJ := .split 0 t_b0_p39_56 t_b0_p39_57

private theorem ok_b0_p39_58 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_58 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_10_eq pc_b0_p39_11_eq ok_b0_p39_56 ok_b0_p39_57

private def t_b0_p39_59 : SlimCountTreeJ := .split 3 t_b0_p39_55 t_b0_p39_58

private theorem ok_b0_p39_59 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_55 ok_b0_p39_58

private def t_b0_p39_60 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p39_60 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨503037, 4000000⟩, lamU := ⟨670716, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_60 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_61 : SlimCountTreeJ := .split 1 t_b0_p39_59 t_b0_p39_60

private theorem ok_b0_p39_61 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 2000000⟩, lamU := ⟨335358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨503037, 4000000⟩, lamU := ⟨670716, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_59 ok_b0_p39_60

private def t_b0_p39_62 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18864466], [0, 0, 0, 17849586], [0, 0, 0, 16834707], [0, 0, 0, 15819827], [0, 0, 0, 14804947]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 3 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_b0_p39_62 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_10 spec_b0_p39 5
      { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_63 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 26511556], [0, 0, 0, 25090036], [0, 0, 0, 23668517], [0, 0, 0, 22246997], [0, 0, 0, 20825478]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18625374], [0, 0, 0, 17629888], [0, 0, 0, 16634403], [0, 0, 0, 15638917], [0, 0, 0, 14643431]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_b0_p39_63 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨670716, 8000000⟩, lamU := ⟨838395, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_63 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_64 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) .leafJointInward)))

private theorem ok_b0_p39_64 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨838395, 8000000⟩, lamU := ⟨1006074, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_64 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_65 : SlimCountTreeJ := .split 1 t_b0_p39_63 t_b0_p39_64

private theorem ok_b0_p39_65 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_65 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨670716, 8000000⟩, lamU := ⟨838395, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨838395, 8000000⟩, lamU := ⟨1006074, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_63 ok_b0_p39_64

private def t_b0_p39_66 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p39_66 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_66 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_67 : SlimCountTreeJ := .split 2 t_b0_p39_65 t_b0_p39_66

private theorem ok_b0_p39_67 :
    checkJointSubtreeFast sqN_b0_p39 pc_b0_p39_11 spec_b0_p39 5
      { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_67 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_65 ok_b0_p39_66

private def t_b0_p39_68 : SlimCountTreeJ := .split 0 t_b0_p39_62 t_b0_p39_67

private theorem ok_b0_p39_68 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_68 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨78, 200⟩, pU := ⟨79, 200⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨79, 200⟩, pU := ⟨80, 200⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p39_10_eq pc_b0_p39_11_eq ok_b0_p39_62 ok_b0_p39_67

private def t_b0_p39_69 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 30699537], [0, 0, 0, 28595083], [0, 0, 0, 26490628], [0, 0, 0, 24386173], [0, 0, 0, 22281718]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15035532], [0, 0, 0, 13005772], [0, 0, 0, 10976012], [0, 0, 0, 8946253], [0, 0, 0, 6916493]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20801530], [0, 0, 0, 19387193], [0, 0, 0, 17972856], [0, 0, 0, 16558519], [0, 0, 0, 15144182]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 15144182], [0, 0, 0, 13729845], [0, 0, 0, 12315508], [0, 0, 0, 10901171], [0, 0, 0, 9486834]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14914871], [0, 0, 0, 12917639], [0, 0, 0, 10920406], [0, 0, 0, 8923174], [0, 0, 0, 6925941]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward))

private theorem ok_b0_p39_69 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_69 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_70 : SlimCountTreeJ := .split 3 t_b0_p39_68 t_b0_p39_69

private theorem ok_b0_p39_70 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_70 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_68 ok_b0_p39_69

private def t_b0_p39_71 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p39_71 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨503037, 4000000⟩, lamU := ⟨670716, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_71 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_72 : SlimCountTreeJ := .split 1 t_b0_p39_70 t_b0_p39_71

private theorem ok_b0_p39_72 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 2000000⟩, lamU := ⟨335358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨503037, 4000000⟩, lamU := ⟨670716, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_70 ok_b0_p39_71

private def t_b0_p39_73 : SlimCountTreeJ := .split 3 t_b0_p39_61 t_b0_p39_72

private theorem ok_b0_p39_73 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 2000000⟩, lamU := ⟨335358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_73 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 2000000⟩, lamU := ⟨335358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 2000000⟩, lamU := ⟨335358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_61 ok_b0_p39_72

private def t_b0_p39_74 : SlimCountTreeJ := .split 1 t_b0_p39_54 t_b0_p39_73

private theorem ok_b0_p39_74 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨167679, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨167679, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 2000000⟩, lamU := ⟨335358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_54 ok_b0_p39_73

private def t_b0_p39_75 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8405737], [0, 0, 0, 9752498], [0, 0, 0, 12724247], [0, 0, 0, 15695997], [0, 0, 0, 18667746]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5956359], [0, 0, 0, 6862566], [0, 0, 0, 8970848], [0, 0, 0, 11079130], [0, 0, 0, 13187412]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p39_75 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨167679, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_75 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_76 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8660508], [0, 0, 0, 9992538], [0, 0, 0, 12964288], [0, 0, 0, 15936037], [0, 0, 0, 18907787]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2578264], [0, 0, 0, 2959253], [0, 0, 0, 3818698], [0, 0, 0, 4678143], [0, 0, 0, 5537587]⟩) (.active ⟨[0, 0, 0, 791690], [0, 0, 0, 410701], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8686488], [0, 0, 0, 9960486], [0, 0, 0, 12946439], [0, 0, 0, 15932392], [0, 0, 0, 18918345]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4697302], [0, 0, 0, 5229431], [0, 0, 0, 6760097], [0, 0, 0, 8290762], [0, 0, 0, 9821428]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))

private theorem ok_b0_p39_76 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_76 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_77 : SlimCountTreeJ := .split 1 t_b0_p39_75 t_b0_p39_76

private theorem ok_b0_p39_77 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨167679, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_77 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨167679, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 4000000⟩, lamU := ⟨335358, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_75 ok_b0_p39_76

private def t_b0_p39_78 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))))

private theorem ok_b0_p39_78 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨167679, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_78 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_79 : SlimCountTreeJ := .split 3 t_b0_p39_77 t_b0_p39_78

private theorem ok_b0_p39_79 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨167679, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨167679, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨167679, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_77 ok_b0_p39_78

private def t_b0_p39_80 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3733351], [0, 0, 0, 4082313], [0, 0, 0, 5214898], [0, 0, 0, 6347483], [0, 0, 0, 7480068]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6698338], [0, 0, 0, 7372739], [0, 0, 0, 9481021], [0, 0, 0, 11589303], [0, 0, 0, 13697585]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3738451], [0, 0, 0, 4071260], [0, 0, 0, 5209258], [0, 0, 0, 6347256], [0, 0, 0, 7485254]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩))) .leafJointInward)) (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 3442889], [0, 0, 0, 3966318], [0, 0, 0, 4489748], [0, 0, 0, 5013177], [0, 0, 0, 5536606]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) .leafJointInward)))

private theorem ok_b0_p39_80 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_80 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_81 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p39_81 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨503037, 4000000⟩, lamU := ⟨670716, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_81 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_82 : SlimCountTreeJ := .split 1 t_b0_p39_80 t_b0_p39_81

private theorem ok_b0_p39_82 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 2000000⟩, lamU := ⟨335358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_82 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨335358, 4000000⟩, lamU := ⟨503037, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨503037, 4000000⟩, lamU := ⟨670716, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_80 ok_b0_p39_81

private def t_b0_p39_83 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)

private theorem ok_b0_p39_83 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 2000000⟩, lamU := ⟨335358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_83 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_84 : SlimCountTreeJ := .split 3 t_b0_p39_82 t_b0_p39_83

private theorem ok_b0_p39_84 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 2000000⟩, lamU := ⟨335358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_84 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 2000000⟩, lamU := ⟨335358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 2000000⟩, lamU := ⟨335358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_82 ok_b0_p39_83

private def t_b0_p39_85 : SlimCountTreeJ := .split 1 t_b0_p39_79 t_b0_p39_84

private theorem ok_b0_p39_85 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨167679, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_85 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨167679, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 2000000⟩, lamU := ⟨335358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_79 ok_b0_p39_84

private def t_b0_p39_86 : SlimCountTreeJ := .split 3 t_b0_p39_74 t_b0_p39_85

private theorem ok_b0_p39_86 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨167679, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_86 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨167679, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨167679, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_74 ok_b0_p39_85

private def t_b0_p39_87 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p39_87 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 1000000⟩, lamU := ⟨335358, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_87 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_88 : SlimCountTreeJ := .split 1 t_b0_p39_86 t_b0_p39_87

private theorem ok_b0_p39_88 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 5
      spec_b0_p39.rootBoxShift t_b0_p39_88 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨167679, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 1000000⟩, lamU := ⟨335358, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_86 ok_b0_p39_87

private def t_b0_p39_89 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16835675], [0, 0, 0, 13833357], [0, 0, 0, 10831038], [0, 0, 0, 7828720], [0, 0, 0, 4826402]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17308274], [0, 0, 0, 15788215], [0, 0, 0, 14268157], [0, 0, 0, 12748098], [0, 0, 0, 11228039]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p39_89 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨167679, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_89 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_90 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 3 (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) .leafJointInward))) .leafJointInward) (.split 1 (.split 3 (.split 0 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13037769], [0, 0, 0, 11914599], [0, 0, 0, 10791429], [0, 0, 0, 9668259], [0, 0, 0, 8545089]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩))) .leafJointInward))

private theorem ok_b0_p39_90 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 2000000⟩, lamU := ⟨335358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_90 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_91 : SlimCountTreeJ := .split 1 t_b0_p39_89 t_b0_p39_90

private theorem ok_b0_p39_91 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨167679, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_91 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨167679, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 2000000⟩, lamU := ⟨335358, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_89 ok_b0_p39_90

private def t_b0_p39_92 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_92 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨167679, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_92 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_93 : SlimCountTreeJ := .split 3 t_b0_p39_91 t_b0_p39_92

private theorem ok_b0_p39_93 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨167679, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_93 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨167679, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨167679, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_91 ok_b0_p39_92

private def t_b0_p39_94 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p39_94 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 1000000⟩, lamU := ⟨335358, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ } t_b0_p39_94 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_95 : SlimCountTreeJ := .split 1 t_b0_p39_93 t_b0_p39_94

private theorem ok_b0_p39_95 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 6
      spec_b0_p39.rootBoxShift t_b0_p39_95 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨167679, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ }) (rBox := { pL := ⟨39, 100⟩, pU := ⟨40, 100⟩, lamL := ⟨167679, 1000000⟩, lamU := ⟨335358, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨29921, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p39_93 ok_b0_p39_94

private def t_b0_p39_96 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_96 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 7
      spec_b0_p39.rootBoxShift t_b0_p39_96 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_97 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_97 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 8
      spec_b0_p39.rootBoxShift t_b0_p39_97 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_98 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_98 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 9
      spec_b0_p39.rootBoxShift t_b0_p39_98 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_99 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_99 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 10
      spec_b0_p39.rootBoxShift t_b0_p39_99 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_100 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_100 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 11
      spec_b0_p39.rootBoxShift t_b0_p39_100 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_101 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_101 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 12
      spec_b0_p39.rootBoxShift t_b0_p39_101 = true := by
  prawitz_kernel_rfl

private def t_b0_p39_102 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p39_102 :
    checkJointSubtreeFast sqN_b0_p39 rc0_b0_p39 spec_b0_p39 13
      spec_b0_p39.rootBoxShift t_b0_p39_102 = true := by
  prawitz_kernel_rfl

private def roots_b0_p39 : List SlimCountTreeJ :=
  [t_b0_p39_1, t_b0_p39_2, t_b0_p39_3, t_b0_p39_4, t_b0_p39_7, t_b0_p39_88, t_b0_p39_95, t_b0_p39_96, t_b0_p39_97, t_b0_p39_98, t_b0_p39_99, t_b0_p39_100, t_b0_p39_101, t_b0_p39_102]

private theorem roots_b0_p39_ok :
    checkJointCountForestFast spec_b0_p39 roots_b0_p39 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p39_eq rc0_b0_p39_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p39_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p39_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p39_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p39_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p39_7
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p39_88
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p39_95
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p39_96
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p39_97
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p39_98
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p39_99
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p39_100
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p39_101
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p39_102
    (by decide)))))))))))))))

theorem b0_p39_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p39 P H) :
    Real.sqrt (spec_b0_p39.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p39.n H - gaussianCDF (H / Real.sqrt (spec_b0_p39.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p39_ok

end BerryEsseen.Data.Finite12To14.N13

end
