module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p46 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨46, 100⟩, pU := ⟨47, 100⟩,
    lamMax := ⟨163249, 1000000⟩, d0 := ⟨26263, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨16647, 15625⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨19, 10⟩,
    outer0 := ⟨79717, 200000⟩, outer1 := ⟨85919, 200000⟩,
    hMinus := ⟨327793, 250000⟩, hPlus := ⟨1206769, 1000000⟩,
    dCap := ⟨579911, 1000000⟩,
    bCharge := ⟨40331, 1000000⟩, gCharge := ⟨2568183, 250000⟩, hCharge := ⟨3305253, 1000000⟩,
    gapA := ⟨12624, 15625⟩, gapB := ⟨472627, 500000⟩,
    quads := [
    { a := ⟨false, 461107, 1000000⟩, fPlus := ⟨false, 110001, 500000⟩, fMinus := ⟨false, 151259, 500000⟩, qBudget := ⟨498937, 1000000⟩ },
    { a := ⟨false, 499519, 1000000⟩, fPlus := ⟨false, 110001, 500000⟩, fMinus := ⟨false, 151259, 500000⟩, qBudget := ⟨572473, 1000000⟩ },
    { a := ⟨false, 461223, 1000000⟩, fPlus := ⟨false, 219979, 1000000⟩, fMinus := ⟨false, 151299, 500000⟩, qBudget := ⟨249589, 500000⟩ },
    { a := ⟨false, 249829, 500000⟩, fPlus := ⟨false, 219979, 1000000⟩, fMinus := ⟨false, 151299, 500000⟩, qBudget := ⟨71591, 125000⟩ },
    { a := ⟨false, 338071, 1000000⟩, fPlus := ⟨false, 54779, 250000⟩, fMinus := ⟨false, 152813, 500000⟩, qBudget := ⟨508287, 1000000⟩ },
    { a := ⟨false, 184873, 500000⟩, fPlus := ⟨false, 54779, 250000⟩, fMinus := ⟨false, 152813, 500000⟩, qBudget := ⟨582381, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 1099, 31250⟩, ⟨false, 6347, 62500⟩)),
    useAlloc := false }

private def sqN_b0_p46 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_b0_p46_eq :
    sqN_b0_p46 = sqrtCheckedF (DInterval.ofNat spec_b0_p46.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p46 : ProbSlabCache :=
  { n := 14, pL := ⟨46, 100⟩, pU := ⟨47, 100⟩,
    massTbl := [(⟨false, 159096972072751⟩, ⟨false, 206686626745653⟩), (⟨false, 1975203917431500⟩, ⟨false, 2464929400448172⟩), (⟨false, 11385373524062720⟩, ⟨false, 13648405383962986⟩), (⟨false, 40385853255165964⟩, ⟨false, 46505677604614592⟩), (⟨false, 98488142136419035⟩, ⟨false, 108943855870069220⟩), (⟨false, 174677082279685986⟩, ⟨false, 185608050741599486⟩), (⟨false, 232353477372035019⟩, ⟨false, 237165842614265565⟩), (⟨false, 230891613973675512⟩, ⟨false, 235484925854140248⟩), (⟨false, 172099767822969987⟩, ⟨false, 182722973127387693⟩), (⟨false, 97735670615512930⟩, ⟨false, 108024902352040674⟩), (⟨false, 41628156002903470⟩, ⟨false, 47897834061754677⟩), (⟨false, 12894917011000388⟩, ⟨false, 15445613728318592⟩), (⟨false, 2746139733824123⟩, ⟨false, 3424263420900868⟩), (⟨false, 359892956569552⟩, ⟨false, 467170916639602⟩), (⟨false, 21898248680157⟩, ⟨false, 29591688789840⟩)],
    cumHiTbl := [⟨false, 206686626745653⟩, ⟨false, 2671616027193825⟩, ⟨false, 16320021411156811⟩, ⟨false, 62825699015771403⟩, ⟨false, 171769554885840623⟩, ⟨false, 357377605627440109⟩, ⟨false, 594543448241705674⟩, ⟨false, 825435062215384618⟩, ⟨false, 997534830038357608⟩, ⟨false, 1095270500653874542⟩, ⟨false, 1136898656656780014⟩, ⟨false, 1149793573667781130⟩, ⟨false, 1152539713401605435⟩, ⟨false, 1152899606358175015⟩, ⟨false, 1152921504606855174⟩],
    cdfMidTbl := [⟨⟨false, 181448209968881⟩, ⟨false, 181448209968883⟩⟩, ⟨⟨false, 2389350727534143⟩, ⟨false, 2389350727534159⟩⟩, ⟨⟨false, 14862968221629446⟩, ⟨false, 14862968221629644⟩⟩, ⟨⟨false, 58229189789885942⟩, ⟨false, 58229189789886868⟩⟩, ⟨⟨false, 161882565173826324⟩, ⟨false, 161882565173828251⟩⟩, ⟨⟨false, 342065068177685680⟩, ⟨false, 342065068177689609⟩⟩, ⟨⟨false, 576975901533184981⟩, ⟨false, 576975901533191913⟩⟩, ⟨⟨false, 810318571782171565⟩, ⟨false, 810318571782181929⟩⟩, ⟨⟨false, 987778943665454053⟩, ⟨false, 987778943665467420⟩⟩, ⟨⟨false, 1090606448868851027⟩, ⟨false, 1090606448868866396⟩⟩, ⟨⟨false, 1135293168419859562⟩, ⟨false, 1135293168419876933⟩⟩, ⟨⟨false, 1149416753528589750⟩, ⟨false, 1149416753528607485⟩⟩, ⟨⟨false, 1152485663376982047⟩, ⟨false, 1152485663376999873⟩⟩, ⟨⟨false, 1152896028029606743⟩, ⟨false, 1152896028029624597⟩⟩, ⟨⟨false, 1152921504606839118⟩, ⟨false, 1152921504606856973⟩⟩] }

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
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_6 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      spec_b0_p46.rootBoxShift t_b0_p46_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_7 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_8 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))

private theorem ok_b0_p46_8 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨163249, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_8 = true := by
  prawitz_kernel_rfl

private def pc_b0_p46_9 : ProbSlabCache :=
  { n := 14, pL := ⟨92, 200⟩, pU := ⟨93, 200⟩,
    massTbl := [(⟨false, 181448209968881⟩, ⟨false, 206686626745653⟩), (⟨false, 2207902517565262⟩, ⟨false, 2464929400448172⟩), (⟨false, 12473617494095303⟩, ⟨false, 13648405383962986⟩), (⟨false, 43366221568256496⟩, ⟨false, 46505677604614592⟩), (⟨false, 103653375383940382⟩, ⟨false, 108943855870069220⟩), (⟨false, 180182503003859356⟩, ⟨false, 185608050741599486⟩), (⟨false, 234910833355499301⟩, ⟨false, 237165842614265565⟩), (⟨false, 230891613973675512⟩, ⟨false, 233342670248990016⟩), (⟨false, 172099767822969987⟩, ⟨false, 177460371883285491⟩), (⟨false, 97735670615512930⟩, ⟨false, 102827505203398976⟩), (⟨false, 41628156002903470⟩, ⟨false, 44686719551010537⟩), (⟨false, 12894917011000388⟩, ⟨false, 14123585108730552⟩), (⟨false, 2746139733824123⟩, ⟨false, 3068909848392388⟩), (⟨false, 359892956569552⟩, ⟨false, 410364652624724⟩), (⟨false, 21898248680157⟩, ⟨false, 25476577232376⟩)],
    cumHiTbl := [⟨false, 206686626745653⟩, ⟨false, 2671616027193825⟩, ⟨false, 16320021411156811⟩, ⟨false, 62825699015771403⟩, ⟨false, 171769554885840623⟩, ⟨false, 357377605627440109⟩, ⟨false, 594543448241705674⟩, ⟨false, 825435062215384618⟩, ⟨false, 997534830038357608⟩, ⟨false, 1095270500653874542⟩, ⟨false, 1136898656656780014⟩, ⟨false, 1149793573667781130⟩, ⟨false, 1152539713401605435⟩, ⟨false, 1152899606358175015⟩, ⟨false, 1152921504606855174⟩],
    cdfMidTbl := [⟨⟨false, 193686031156218⟩, ⟨false, 193686031156219⟩⟩, ⟨⟨false, 2526927057642742⟩, ⟨false, 2526927057642771⟩⟩, ⟨⟨false, 15576798380201085⟩, ⟨false, 15576798380201296⟩⟩, ⟨⟨false, 60492634560169293⟩, ⟨false, 60492634560170232⟩⟩, ⟨⟨false, 166776037613931227⟩, ⟨false, 166776037613933167⟩⟩, ⟨⟨false, 349682359148311671⟩, ⟨false, 349682359148317615⟩⟩, ⟨⟨false, 585759122989200642⟩, ⟨false, 585759122989209589⟩⟩, ⟨⟨false, 817914345902498898⟩, ⟨false, 817914345902511277⟩⟩, ⟨⟨false, 992705632921523574⟩, ⟨false, 992705632921538956⟩⟩, ⟨⟨false, 1092973502994452132⟩, ⟨false, 1092973502994469516⟩⟩, ⟨⟨false, 1136112005235129976⟩, ⟨false, 1136112005235148361⟩⟩, ⟨⟨false, 1149609887542995568⟩, ⟨false, 1149609887543014317⟩⟩, ⟨⟨false, 1152513501760385181⟩, ⟨false, 1152513501760404112⟩⟩, ⟨⟨false, 1152897880028876825⟩, ⟨false, 1152897880028895784⟩⟩, ⟨⟨false, 1152921504606840598⟩, ⟨false, 1152921504606859558⟩⟩] }

private theorem pc_b0_p46_9_eq :
    pc_b0_p46_9 = buildProbSlabCache spec_b0_p46.n ⟨92, 200⟩ ⟨93, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p46_10 : ProbSlabCache :=
  { n := 14, pL := ⟨93, 200⟩, pU := ⟨94, 200⟩,
    massTbl := [(⟨false, 159096972072751⟩, ⟨false, 181448209968883⟩), (⟨false, 1975203917431500⟩, ⟨false, 2207902517565276⟩), (⟨false, 11385373524062720⟩, ⟨false, 12473617494095485⟩), (⟨false, 40385853255165964⟩, ⟨false, 43366221568257224⟩), (⟨false, 98488142136419035⟩, ⟨false, 103653375383941383⟩), (⟨false, 174677082279685986⟩, ⟨false, 180182503003861358⟩), (⟨false, 232353477372035019⟩, ⟨false, 234910833355502304⟩), (⟨false, 233342670248986584⟩, ⟨false, 235484925854140248⟩), (⟨false, 177460371883282488⟩, ⟨false, 182722973127387693⟩), (⟨false, 102827505203396974⟩, ⟨false, 108024902352040674⟩), (⟨false, 44686719551008535⟩, ⟨false, 47897834061754677⟩), (⟨false, 14123585108730188⟩, ⟨false, 15445613728318592⟩), (⟨false, 3068909848392297⟩, ⟨false, 3424263420900868⟩), (⟨false, 410364652624696⟩, ⟨false, 467170916639602⟩), (⟨false, 25476577232375⟩, ⟨false, 29591688789840⟩)],
    cumHiTbl := [⟨false, 181448209968883⟩, ⟨false, 2389350727534159⟩, ⟨false, 14862968221629644⟩, ⟨false, 58229189789886868⟩, ⟨false, 161882565173828251⟩, ⟨false, 342065068177689609⟩, ⟨false, 576975901533191913⟩, ⟨false, 810318571782181929⟩, ⟨false, 987778943665467420⟩, ⟨false, 1090606448868866396⟩, ⟨false, 1135293168419876933⟩, ⟨false, 1149416753528607485⟩, ⟨false, 1152485663376999873⟩, ⟨false, 1152896028029624597⟩, ⟨false, 1152921504606856973⟩],
    cdfMidTbl := [⟨⟨false, 169931663715007⟩, ⟨false, 169931663715008⟩⟩, ⟨⟨false, 2258575305057195⟩, ⟨false, 2258575305057224⟩⟩, ⟨⟨false, 14177572234876174⟩, ⟨false, 14177572234876294⟩⟩, ⟨⟨false, 56033955819404778⟩, ⟨false, 56033955819405262⟩⟩, ⟨⟨false, 157088628393788306⟩, ⟨false, 157088628393790792⟩⟩, ⟨⟨false, 334527349252097216⟩, ⟨false, 334527349252101704⟩⟩, ⟨⟨false, 568196650664093666⟩, ⟨false, 568196650664101157⟩⟩, ⟨⟨false, 802649551343066642⟩, ⟨false, 802649551343077565⟩⟩, ⟨⟨false, 982754508496103558⟩, ⟨false, 982754508496117484⟩⟩, ⟨⟨false, 1088168051493342034⟩, ⟨false, 1088168051493357962⟩⟩, ⟨⟨false, 1134441132574289755⟩, ⟨false, 1134441132574306684⟩⟩, ⟨⟨false, 1149213759398254219⟩, ⟨false, 1149213759398271512⟩⟩, ⟨⟨false, 1152456108243420104⟩, ⟨false, 1152456108243437488⟩⟩, ⟨⟨false, 1152894041962485478⟩, ⟨false, 1152894041962502890⟩⟩, ⟨⟨false, 1152921504606840014⟩, ⟨false, 1152921504606857427⟩⟩] }

private theorem pc_b0_p46_10_eq :
    pc_b0_p46_10 = buildProbSlabCache spec_b0_p46.n ⟨93, 200⟩ ⟨94, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p46_11 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p46_11 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_9 spec_b0_p46 6
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_11 = true := by
  prawitz_kernel_rfl

private def pc_b0_p46_12 : ProbSlabCache :=
  { n := 14, pL := ⟨184, 400⟩, pU := ⟨185, 400⟩,
    massTbl := [(⟨false, 193686031156218⟩, ⟨false, 206686626745653⟩), (⟨false, 2333241026486524⟩, ⟨false, 2464929400448172⟩), (⟨false, 13049871322558343⟩, ⟨false, 13648405383962986⟩), (⟨false, 44915836179968208⟩, ⟨false, 46505677604614592⟩), (⟨false, 106283403053761934⟩, ⟨false, 108943855870069220⟩), (⟨false, 182906321534380444⟩, ⟨false, 185608050741599486⟩), (⟨false, 236076763840888971⟩, ⟨false, 237165842614265565⟩), (⟨false, 230891613973675512⟩, ⟨false, 232155222913301688⟩), (⟨false, 172099767822969987⟩, ⟨false, 174791287019027679⟩), (⟨false, 97735670615512930⟩, ⟨false, 100267870072930560⟩), (⟨false, 41628156002903470⟩, ⟨false, 43138502240678845⟩), (⟨false, 12894917011000388⟩, ⟨false, 13497882307865956⟩), (⟨false, 2746139733824123⟩, ⟨false, 2903614217389795⟩), (⟨false, 359892956569552⟩, ⟨false, 384378268491672⟩), (⟨false, 21898248680157⟩, ⟨false, 23624577963774⟩)],
    cumHiTbl := [⟨false, 206686626745653⟩, ⟨false, 2671616027193825⟩, ⟨false, 16320021411156811⟩, ⟨false, 62825699015771403⟩, ⟨false, 171769554885840623⟩, ⟨false, 357377605627440109⟩, ⟨false, 594543448241705674⟩, ⟨false, 825435062215384618⟩, ⟨false, 997534830038357608⟩, ⟨false, 1095270500653874542⟩, ⟨false, 1136898656656780014⟩, ⟨false, 1149793573667781130⟩, ⟨false, 1152539713401605435⟩, ⟨false, 1152899606358175015⟩, ⟨false, 1152921504606855174⟩],
    cdfMidTbl := [⟨⟨false, 200088304532814⟩, ⟨false, 200088304532815⟩⟩, ⟨⟨false, 2598362506891310⟩, ⟨false, 2598362506891339⟩⟩, ⟨⟨false, 15944674976396780⟩, ⟨false, 15944674976396900⟩⟩, ⟨⟨false, 61650376148067684⟩, ⟨false, 61650376148068168⟩⟩, ⟨⟨false, 169260260751206602⟩, ⟨false, 169260260751208087⟩⟩, ⟨⟨false, 353520341579782354⟩, ⟨false, 353520341579785841⟩⟩, ⟨⟨false, 590151327052211902⟩, ⟨false, 590151327052218392⟩⟩, ⟨⟨false, 821684197159806958⟩, ⟨false, 821684197159816880⟩⟩, ⟨⟨false, 995132400027532744⟩, ⟨false, 995132400027545669⟩⟩, ⟨⟨false, 1094130678230456844⟩, ⟨false, 1094130678230471771⟩⟩, ⟨⟨false, 1136509291521499873⟩, ⟨false, 1136509291521515801⟩⟩, ⟨⟨false, 1149702886378614181⟩, ⟨false, 1149702886378630473⟩⟩, ⟨⟨false, 1152526805463460495⟩, ⟨false, 1152526805463476969⟩⟩, ⟨⟨false, 1152898758396642115⟩, ⟨false, 1152898758396658617⟩⟩, ⟨⟨false, 1152921504606841654⟩, ⟨false, 1152921504606858157⟩⟩] }

private theorem pc_b0_p46_12_eq :
    pc_b0_p46_12 = buildProbSlabCache spec_b0_p46.n ⟨184, 400⟩ ⟨185, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p46_13 : ProbSlabCache :=
  { n := 14, pL := ⟨185, 400⟩, pU := ⟨186, 400⟩,
    massTbl := [(⟨false, 181448209968881⟩, ⟨false, 193686031156219⟩), (⟨false, 2207902517565262⟩, ⟨false, 2333241026486552⟩), (⟨false, 12473617494095303⟩, ⟨false, 13049871322558525⟩), (⟨false, 43366221568256496⟩, ⟨false, 44915836179968936⟩), (⟨false, 103653375383940382⟩, ⟨false, 106283403053762935⟩), (⟨false, 180182503003859356⟩, ⟨false, 182906321534384448⟩), (⟨false, 234910833355499301⟩, ⟨false, 236076763840891974⟩), (⟨false, 232155222913298256⟩, ⟨false, 233342670248990016⟩), (⟨false, 174791287019024676⟩, ⟨false, 177460371883285491⟩), (⟨false, 100267870072928558⟩, ⟨false, 102827505203398976⟩), (⟨false, 43138502240677844⟩, ⟨false, 44686719551010537⟩), (⟨false, 13497882307865592⟩, ⟨false, 14123585108730552⟩), (⟨false, 2903614217389613⟩, ⟨false, 3068909848392388⟩), (⟨false, 384378268491644⟩, ⟨false, 410364652624724⟩), (⟨false, 23624577963773⟩, ⟨false, 25476577232376⟩)],
    cumHiTbl := [⟨false, 193686031156219⟩, ⟨false, 2526927057642771⟩, ⟨false, 15576798380201296⟩, ⟨false, 60492634560170232⟩, ⟨false, 166776037613933167⟩, ⟨false, 349682359148317615⟩, ⟨false, 585759122989209589⟩, ⟨false, 817914345902511277⟩, ⟨false, 992705632921538956⟩, ⟨false, 1092973502994469516⟩, ⟨false, 1136112005235148361⟩, ⟨false, 1149609887543014317⟩, ⟨false, 1152513501760404112⟩, ⟨false, 1152897880028895784⟩, ⟨false, 1152921504606859558⟩],
    cdfMidTbl := [⟨⟨false, 187474417351472⟩, ⟨false, 187474417351473⟩⟩, ⟨⟨false, 2457269577546216⟩, ⟨false, 2457269577546231⟩⟩, ⟨⟨false, 15216269644701467⟩, ⟨false, 15216269644701573⟩⟩, ⟨⟨false, 59352297849033531⟩, ⟨false, 59352297849034001⟩⟩, ⟨⟨false, 164316826463181734⟩, ⟨false, 164316826463183205⟩⟩, ⟨⟨false, 345863866630310370⟩, ⟨false, 345863866630313843⟩⟩, ⟨⟨false, 581367194958998790⟩, ⟨false, 581367194959005266⟩⟩, ⟨⟨false, 814125729251221014⟩, ⟨false, 814125729251230922⟩⟩, ⟨⟨false, 990254491942624536⟩, ⟨false, 990254491942637447⟩⟩, ⟨⟨false, 1091798813556471648⟩, ⟨false, 1091798813556486561⟩⟩, ⟨⟨false, 1135706672902319145⟩, ⟨false, 1135706672902335059⟩⟩, ⟨⟨false, 1149514526953863425⟩, ⟨false, 1149514526953880067⟩⟩, ⟨⟨false, 1152499791437035305⟩, ⟨false, 1152499791437052038⟩⟩, ⟨⟨false, 1152896970251185115⟩, ⟨false, 1152896970251201876⟩⟩, ⟨⟨false, 1152921504606837726⟩, ⟨false, 1152921504606854488⟩⟩] }

private theorem pc_b0_p46_13_eq :
    pc_b0_p46_13 = buildProbSlabCache spec_b0_p46.n ⟨185, 400⟩ ⟨186, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p46_14 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9920637], [0, 0, 0, 9568315], [0, 0, 0, 9215993], [0, 0, 0, 8863672], [0, 0, 0, 9151811]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14569955], [0, 0, 0, 14056721], [0, 0, 0, 13543488], [0, 0, 0, 13030254], [0, 0, 0, 13439624]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20857578], [0, 0, 0, 18801863], [0, 0, 0, 16746148], [0, 0, 0, 14690433], [0, 0, 0, 13577741]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p46_14 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_12 spec_b0_p46 6
      { pL := ⟨184, 400⟩, pU := ⟨185, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_15 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [10], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16697848], [0, 0, 0, 15681950], [0, 0, 0, 14666051], [0, 0, 0, 13650153], [0, 0, 0, 13530898]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20880016], [0, 0, 0, 18845481], [0, 0, 0, 16810946], [0, 0, 0, 14776410], [0, 0, 0, 13658295]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))

private theorem ok_b0_p46_15 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_13 spec_b0_p46 6
      { pL := ⟨185, 400⟩, pU := ⟨186, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_16 : SlimCountTreeJ := .split 0 t_b0_p46_14 t_b0_p46_15

private theorem ok_b0_p46_16 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_9 spec_b0_p46 6
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_16 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨184, 400⟩, pU := ⟨185, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨185, 400⟩, pU := ⟨186, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p46_12_eq pc_b0_p46_13_eq ok_b0_p46_14 ok_b0_p46_15

private def t_b0_p46_17 : SlimCountTreeJ := .split 3 t_b0_p46_11 t_b0_p46_16

private theorem ok_b0_p46_17 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_9 spec_b0_p46 6
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_11 ok_b0_p46_16

private def t_b0_p46_18 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 29546681], [0, 0, 0, 27490966], [0, 0, 0, 25435251], [0, 0, 0, 23379536], [0, 0, 0, 21323820]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20983060], [0, 0, 0, 18943026], [0, 0, 0, 16902992], [0, 0, 0, 14862959], [0, 0, 0, 13903076]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p46_18 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_9 spec_b0_p46 6
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨163249, 8000000⟩, lamU := ⟨326498, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_19 : SlimCountTreeJ := .split 1 t_b0_p46_17 t_b0_p46_18

private theorem ok_b0_p46_19 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_9 spec_b0_p46 6
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨163249, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨163249, 8000000⟩, lamU := ⟨326498, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_17 ok_b0_p46_18

private def t_b0_p46_20 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p46_20 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_10 spec_b0_p46 6
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_21 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 5, true⟩))))

private theorem ok_b0_p46_21 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_10 spec_b0_p46 6
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_22 : SlimCountTreeJ := .split 3 t_b0_p46_20 t_b0_p46_21

private theorem ok_b0_p46_22 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_10 spec_b0_p46 6
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_20 ok_b0_p46_21

private def t_b0_p46_23 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 19803878], [0, 0, 0, 17076955], [0, 0, 0, 14350031], [0, 0, 0, 11623108], [0, 0, 0, 9603064]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩)))

private theorem ok_b0_p46_23 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_10 spec_b0_p46 6
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨163249, 8000000⟩, lamU := ⟨326498, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_24 : SlimCountTreeJ := .split 1 t_b0_p46_22 t_b0_p46_23

private theorem ok_b0_p46_24 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_10 spec_b0_p46 6
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨163249, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨163249, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨163249, 8000000⟩, lamU := ⟨326498, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_22 ok_b0_p46_23

private def t_b0_p46_25 : SlimCountTreeJ := .split 0 t_b0_p46_19 t_b0_p46_24

private theorem ok_b0_p46_25 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨163249, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_25 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨163249, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨163249, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p46_9_eq pc_b0_p46_10_eq ok_b0_p46_19 ok_b0_p46_24

private def t_b0_p46_26 : SlimCountTreeJ := .split 3 t_b0_p46_8 t_b0_p46_25

private theorem ok_b0_p46_26 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨163249, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨163249, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨163249, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_8 ok_b0_p46_25

private def t_b0_p46_27 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p46_27 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨163249, 4000000⟩, lamU := ⟨326498, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_27 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_28 : SlimCountTreeJ := .split 1 t_b0_p46_26 t_b0_p46_27

private theorem ok_b0_p46_28 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨163249, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨163249, 4000000⟩, lamU := ⟨326498, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_26 ok_b0_p46_27

private def t_b0_p46_29 : SlimCountTreeJ := .split 3 t_b0_p46_7 t_b0_p46_28

private theorem ok_b0_p46_29 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_7 ok_b0_p46_28

private def t_b0_p46_30 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_30 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨163249, 2000000⟩, lamU := ⟨326498, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_31 : SlimCountTreeJ := .split 1 t_b0_p46_29 t_b0_p46_30

private theorem ok_b0_p46_31 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨163249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨163249, 2000000⟩, lamU := ⟨326498, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_29 ok_b0_p46_30

private def t_b0_p46_32 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p46_32 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨163249, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_32 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_33 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3633428], [0, 0, 0, 4851933], [0, 0, 0, 6070437], [0, 0, 0, 7288942], [0, 0, 0, 8507447]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p46_33 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨163249, 4000000⟩, lamU := ⟨326498, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_34 : SlimCountTreeJ := .split 1 t_b0_p46_32 t_b0_p46_33

private theorem ok_b0_p46_34 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨163249, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨163249, 4000000⟩, lamU := ⟨326498, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_32 ok_b0_p46_33

private def t_b0_p46_35 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p46_35 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_36 : SlimCountTreeJ := .split 3 t_b0_p46_34 t_b0_p46_35

private theorem ok_b0_p46_36 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_34 ok_b0_p46_35

private def t_b0_p46_37 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p46_37 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨163249, 2000000⟩, lamU := ⟨326498, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_38 : SlimCountTreeJ := .split 1 t_b0_p46_36 t_b0_p46_37

private theorem ok_b0_p46_38 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨163249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨163249, 2000000⟩, lamU := ⟨326498, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_36 ok_b0_p46_37

private def t_b0_p46_39 : SlimCountTreeJ := .split 3 t_b0_p46_31 t_b0_p46_38

private theorem ok_b0_p46_39 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      spec_b0_p46.rootBoxShift t_b0_p46_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨163249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨163249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_31 ok_b0_p46_38

private def t_b0_p46_40 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_b0_p46_40 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 7
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_40 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_41 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))))

private theorem ok_b0_p46_41 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 7
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨163249, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_41 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_42 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p46_42 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 7
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨163249, 4000000⟩, lamU := ⟨326498, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_42 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_43 : SlimCountTreeJ := .split 1 t_b0_p46_41 t_b0_p46_42

private theorem ok_b0_p46_43 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 7
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨163249, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨163249, 4000000⟩, lamU := ⟨326498, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_41 ok_b0_p46_42

private def t_b0_p46_44 : SlimCountTreeJ := .split 3 t_b0_p46_40 t_b0_p46_43

private theorem ok_b0_p46_44 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 7
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_40 ok_b0_p46_43

private def t_b0_p46_45 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) .leafJointInward)) (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_b0_p46_45 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 7
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨163249, 2000000⟩, lamU := ⟨326498, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_46 : SlimCountTreeJ := .split 1 t_b0_p46_44 t_b0_p46_45

private theorem ok_b0_p46_46 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 7
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨163249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨163249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨163249, 2000000⟩, lamU := ⟨326498, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_44 ok_b0_p46_45

private def t_b0_p46_47 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)))

private theorem ok_b0_p46_47 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 7
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨163249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ } t_b0_p46_47 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_48 : SlimCountTreeJ := .split 3 t_b0_p46_46 t_b0_p46_47

private theorem ok_b0_p46_48 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 7
      spec_b0_p46.rootBoxShift t_b0_p46_48 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨163249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨163249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨26263, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_46 ok_b0_p46_47

private def t_b0_p46_49 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_49 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 8
      spec_b0_p46.rootBoxShift t_b0_p46_49 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_50 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_50 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 9
      spec_b0_p46.rootBoxShift t_b0_p46_50 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_51 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_51 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 10
      spec_b0_p46.rootBoxShift t_b0_p46_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_52 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_52 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 11
      spec_b0_p46.rootBoxShift t_b0_p46_52 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_53 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_53 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 12
      spec_b0_p46.rootBoxShift t_b0_p46_53 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_54 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_54 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 13
      spec_b0_p46.rootBoxShift t_b0_p46_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_55 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_55 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 14
      spec_b0_p46.rootBoxShift t_b0_p46_55 = true := by
  prawitz_kernel_rfl

private def roots_b0_p46 : List SlimCountTreeJ :=
  [t_b0_p46_1, t_b0_p46_2, t_b0_p46_3, t_b0_p46_4, t_b0_p46_5, t_b0_p46_6, t_b0_p46_39, t_b0_p46_48, t_b0_p46_49, t_b0_p46_50, t_b0_p46_51, t_b0_p46_52, t_b0_p46_53, t_b0_p46_54, t_b0_p46_55]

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
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p46_39
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p46_48
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p46_49
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p46_50
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p46_51
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p46_52
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p46_53
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p46_54
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_b0_p46_55
    (by decide))))))))))))))))

theorem b0_p46_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p46 P H) :
    Real.sqrt (spec_b0_p46.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p46.n H - gaussianCDF (H / Real.sqrt (spec_b0_p46.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p46_ok

end BerryEsseen.Data.Finite12To14.N14

end
