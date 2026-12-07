module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p45 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨45, 100⟩, pU := ⟨46, 100⟩,
    lamMax := ⟨27627, 100000⟩, d0 := ⟨107537, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨2, 1⟩,
    outer0 := ⟨209403, 500000⟩, outer1 := ⟨3857, 8000⟩,
    hMinus := ⟨153719, 100000⟩, hPlus := ⟨153719, 100000⟩,
    dCap := ⟨95321, 100000⟩,
    bCharge := ⟨11119, 500000⟩, gCharge := ⟨1731459, 200000⟩, hCharge := ⟨842449, 250000⟩,
    gapA := ⟨671319, 1000000⟩, gapB := ⟨13216, 15625⟩,
    quads := [
    { a := ⟨false, 592203, 1000000⟩, fPlus := ⟨false, 352463, 1000000⟩, fMinus := ⟨false, 451769, 1000000⟩, qBudget := ⟨101559, 250000⟩ },
    { a := ⟨false, 2066, 3125⟩, fPlus := ⟨false, 352463, 1000000⟩, fMinus := ⟨false, 451769, 1000000⟩, qBudget := ⟨515721, 1000000⟩ },
    { a := ⟨false, 9256, 15625⟩, fPlus := ⟨false, 5507, 15625⟩, fMinus := ⟨false, 451889, 1000000⟩, qBudget := ⟨203239, 500000⟩ },
    { a := ⟨false, 330671, 500000⟩, fPlus := ⟨false, 5507, 15625⟩, fMinus := ⟨false, 451889, 1000000⟩, qBudget := ⟨103197, 200000⟩ },
    { a := ⟨false, 48947, 100000⟩, fPlus := ⟨false, 351889, 1000000⟩, fMinus := ⟨false, 456427, 1000000⟩, qBudget := ⟨133, 320⟩ },
    { a := ⟨false, 550129, 1000000⟩, fPlus := ⟨false, 351889, 1000000⟩, fMinus := ⟨false, 456427, 1000000⟩, qBudget := ⟨525951, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 424, 15625⟩, ⟨false, 72027, 500000⟩)),
    useAlloc := false }

private def sqN_b0_p45 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_b0_p45_eq :
    sqN_b0_p45 = sqrtCheckedF (DInterval.ofNat spec_b0_p45.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p45 : ProbSlabCache :=
  { n := 12, pL := ⟨45, 100⟩, pU := ⟨46, 100⟩,
    massTbl := [(⟨false, 708801874985091⟩, ⟨false, 883389054245606⟩), (⟨false, 7245530277625368⟩, ⟨false, 8673274350775044⟩), (⟨false, 33946651115541120⟩, ⟨false, 39029734578487686⟩), (⟨false, 96391725389807980⟩, ⟨false, 106444730668602920⟩), (⟨false, 184750806997132200⟩, ⟨false, 195955072367200740⟩), (⟨false, 251808507314609256⟩, ⟨false, 256523003826153768⟩), (⟨false, 244862867288600484⟩, ⟨false, 250254133812668832⟩), (⟨false, 171722010825771912⟩, ⟨false, 182725240561631064⟩), (⟨false, 87812391899542365⟩, ⟨false, 97284271595312835⟩), (⟨false, 31931778872560820⟩, ⟨false, 36831905295344940⟩), (⟨false, 7837800268719432⟩, ⟨false, 9412598019921492⟩), (⟨false, 1165953758983056⟩, ⟨false, 1457843464364952⟩), (⟨false, 79496847203390⟩, ⟨false, 103488887902450⟩)],
    cumHiTbl := [⟨false, 883389054245606⟩, ⟨false, 9556663405020650⟩, ⟨false, 48586397983508336⟩, ⟨false, 155031128652111256⟩, ⟨false, 350986201019311996⟩, ⟨false, 607509204845465764⟩, ⟨false, 852372072134067172⟩, ⟨false, 1024094082959839876⟩, ⟨false, 1111906474859382736⟩, ⟨false, 1143838253731943776⟩, ⟨false, 1151676054000663340⟩, ⟨false, 1152842007759646420⟩, ⟨false, 1152921504606849811⟩],
    cdfMidTbl := [⟨⟨false, 791694753947222⟩, ⟨false, 791694753947223⟩⟩, ⟨⟨false, 8723168802666170⟩, ⟨false, 8723168802666195⟩⟩, ⟨⟨false, 45142460191508708⟩, ⟨false, 45142460191508799⟩⟩, ⟨⟨false, 146492781793486508⟩, ⟨false, 146492781793486819⟩⟩, ⟨⟨false, 336873317096284238⟩, ⟨false, 336873317096285044⟩⟩, ⟨⟨false, 591179793610846358⟩, ⟨false, 591179793610848748⟩⟩, ⟨⟨false, 838875857127324242⟩, ⟨false, 838875857127327556⟩⟩, ⟨⟨false, 1016126251203335234⟩, ⟨false, 1016126251203340132⟩⟩, ⟨⟨false, 1108613555451712679⟩, ⟨false, 1108613555451718072⟩⟩, ⟨⟨false, 1142930964979143159⟩, ⟨false, 1142930964979148772⟩⟩, ⟨⟨false, 1151526059291976693⟩, ⟨false, 1151526059291982372⟩⟩, ⟨⟨false, 1152830735826535233⟩, ⟨false, 1152830735826540936⟩⟩, ⟨⟨false, 1152921504606844734⟩, ⟨false, 1152921504606850438⟩⟩] }

private theorem rc0_b0_p45_eq :
    rc0_b0_p45 = buildProbSlabCache spec_b0_p45.n
      spec_b0_p45.rootBoxShift.pL spec_b0_p45.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p45_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_1 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 0
      spec_b0_p45.rootBoxShift t_b0_p45_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_2 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 1
      spec_b0_p45.rootBoxShift t_b0_p45_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_3 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 2
      spec_b0_p45.rootBoxShift t_b0_p45_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_4 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 3
      spec_b0_p45.rootBoxShift t_b0_p45_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_5 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 4
      spec_b0_p45.rootBoxShift t_b0_p45_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_6 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 21799525008307689⟩), (false, ⟨false, 21668773210326308⟩), (false, ⟨false, 21636085260830963⟩), (true, ⟨false, 6276086303106253⟩), (true, ⟨false, 6014582707143492⟩), (true, ⟨false, 5883830909162112⟩), (true, ⟨false, 5818455010171422⟩), (true, ⟨false, 5785767060676077⟩), (true, ⟨false, 5777595073302240⟩)], [(false, ⟨false, 21622103501183540⟩), (false, ⟨false, 21615112621359828⟩), (false, ⟨false, 21611617181447972⟩), (false, ⟨false, 21609869461492044⟩), (false, ⟨false, 21608128141877751⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], (.ownSingle 10)⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], (.ownSingle 10)⟩, [], [4], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.ownSingle 7)⟩, [], [4], 2, true⟩))))))

private theorem ok_b0_p45_6 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p45_7 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_8 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 57564611456072322⟩), (false, ⟨false, 55508732475498310⟩), (false, ⟨false, 54480792985211304⟩), (false, ⟨false, 53966823240067801⟩), (false, ⟨false, 53902577021924863⟩), (false, ⟨false, 53870453912853394⟩), (true, ⟨false, 69391287474202681⟩), (true, ⟨false, 68363347983915675⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 21946273], [0, 0, 0, 20756786], [0, 0, 0, 19567300], [0, 0, 0, 18377813], [0, 0, 0, 17188326]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 21593956], [0, 0, 0, 20429026], [0, 0, 0, 19264095], [0, 0, 0, 18099165], [0, 0, 0, 16934234]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))))

private theorem ok_b0_p45_8 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 800000⟩, lamU := ⟨55254, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_9 : SlimCountTreeJ := .split 1 t_b0_p45_7 t_b0_p45_8

private theorem ok_b0_p45_9 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_9 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 800000⟩, lamU := ⟨55254, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_7 ok_b0_p45_8

private def pc_b0_p45_10 : ProbSlabCache :=
  { n := 12, pL := ⟨90, 200⟩, pU := ⟨91, 200⟩,
    massTbl := [(⟨false, 791694753947222⟩, ⟨false, 883389054245606⟩), (⟨false, 7931474048718948⟩, ⟨false, 8673274350775044⟩), (⟨false, 36419291388842538⟩, ⟨false, 39029734578487686⟩), (⟨false, 101350321601977800⟩, ⟨false, 106444730668602920⟩), (⟨false, 190380535302797730⟩, ⟨false, 195955072367200740⟩), (⟨false, 254306476514562912⟩, ⟨false, 256523003826153768⟩), (⟨false, 244862867288600484⟩, ⟨false, 247696063516478808⟩), (⟨false, 171722010825771912⟩, ⟨false, 177250394076012576⟩), (⟨false, 87812391899542365⟩, ⟨false, 92487304248377940⟩), (⟨false, 31931778872560820⟩, ⟨false, 34317409527430700⟩), (⟨false, 7837800268719432⟩, ⟨false, 8595094312833600⟩), (⟨false, 1165953758983056⟩, ⟨false, 1304676534558564⟩), (⟨false, 79496847203390⟩, ⟨false, 90768780309502⟩)],
    cumHiTbl := [⟨false, 883389054245606⟩, ⟨false, 9556663405020650⟩, ⟨false, 48586397983508336⟩, ⟨false, 155031128652111256⟩, ⟨false, 350986201019311996⟩, ⟨false, 607509204845465764⟩, ⟨false, 852372072134067172⟩, ⟨false, 1024094082959839876⟩, ⟨false, 1111906474859382736⟩, ⟨false, 1143838253731943776⟩, ⟨false, 1151676054000663340⟩, ⟨false, 1152842007759646420⟩, ⟨false, 1152921504606849811⟩],
    cdfMidTbl := [⟨⟨false, 836390751655084⟩, ⟨false, 836390751655086⟩⟩, ⟨⟨false, 9131553822864412⟩, ⟨false, 9131553822864438⟩⟩, ⟨⟨false, 46838562212767990⟩, ⟨false, 46838562212768082⟩⟩, ⟨⟨false, 150719361582213110⟩, ⟨false, 150719361582213422⟩⟩, ⟨⟨false, 343894957669914095⟩, ⟨false, 343894957669914902⟩⟩, ⟨⟨false, 599345426286344567⟩, ⟨false, 599345426286346166⟩⟩, ⟨⟨false, 845658777684379103⟩, ⟨false, 845658777684381626⟩⟩, ⟨⟨false, 1020150819183573863⟩, ⟨false, 1020150819183577178⟩⟩, ⟨⟨false, 1110285121442004953⟩, ⟨false, 1110285121442008763⟩⟩, ⟨⟨false, 1143393814914914073⟩, ⟨false, 1143393814914918103⟩⟩, ⟨⟨false, 1151602956721210713⟩, ⟨false, 1151602956721214809⟩⟩, ⟨⟨false, 1152836542995133245⟩, ⟨false, 1152836542995137353⟩⟩, ⟨⟨false, 1152921504606845565⟩, ⟨false, 1152921504606849675⟩⟩] }

private theorem pc_b0_p45_10_eq :
    pc_b0_p45_10 = buildProbSlabCache spec_b0_p45.n ⟨90, 200⟩ ⟨91, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p45_11 : ProbSlabCache :=
  { n := 12, pL := ⟨91, 200⟩, pU := ⟨92, 200⟩,
    massTbl := [(⟨false, 708801874985091⟩, ⟨false, 791694753947223⟩), (⟨false, 7245530277625368⟩, ⟨false, 7931474048718972⟩), (⟨false, 33946651115541120⟩, ⟨false, 36419291388842604⟩), (⟨false, 96391725389807980⟩, ⟨false, 101350321601978020⟩), (⟨false, 184750806997132200⟩, ⟨false, 190380535302798225⟩), (⟨false, 251808507314609256⟩, ⟨false, 254306476514563704⟩), (⟨false, 247696063516477884⟩, ⟨false, 250254133812668832⟩), (⟨false, 177250394076010992⟩, ⟨false, 182725240561631064⟩), (⟨false, 92487304248377445⟩, ⟨false, 97284271595312835⟩), (⟨false, 34317409527430480⟩, ⟨false, 36831905295344940⟩), (⟨false, 8595094312833534⟩, ⟨false, 9412598019921492⟩), (⟨false, 1304676534558540⟩, ⟨false, 1457843464364952⟩), (⟨false, 90768780309501⟩, ⟨false, 103488887902450⟩)],
    cumHiTbl := [⟨false, 791694753947223⟩, ⟨false, 8723168802666195⟩, ⟨false, 45142460191508799⟩, ⟨false, 146492781793486819⟩, ⟨false, 336873317096285044⟩, ⟨false, 591179793610848748⟩, ⟨false, 838875857127327556⟩, ⟨false, 1016126251203340132⟩, ⟨false, 1108613555451718072⟩, ⟨false, 1142930964979148772⟩, ⟨false, 1151526059291982372⟩, ⟨false, 1152830735826540936⟩, ⟨false, 1152921504606850438⟩],
    cdfMidTbl := [⟨⟨false, 749198070279030⟩, ⟨false, 749198070279031⟩⟩, ⟨⟨false, 8330944440476034⟩, ⟨false, 8330944440476047⟩⟩, ⟨⟨false, 43496970807311442⟩, ⟨false, 43496970807311521⟩⟩, ⟨⟨false, 142350777644959282⟩, ⟨false, 142350777644959581⟩⟩, ⟨⟨false, 329922459513169042⟩, ⟨false, 329922459513169836⟩⟩, ⟨⟨false, 583014572190643090⟩, ⟨false, 583014572190644676⟩⟩, ⟨⟨false, 832024554018480166⟩, ⟨false, 832024554018482676⟩⟩, ⟨⟨false, 1012019919421353934⟩, ⟨false, 1012019919421357236⟩⟩, ⟨⟨false, 1106890748536347679⟩, ⟨false, 1106890748536351476⟩⟩, ⟨⟨false, 1142449093089432879⟩, ⟨false, 1142449093089436896⟩⟩, ⟨⟨false, 1151445190398024459⟩, ⟨false, 1151445190398028608⟩⟩, ⟨⟨false, 1152824566860087519⟩, ⟨false, 1152824566860091692⟩⟩, ⟨⟨false, 1152921504606845407⟩, ⟨false, 1152921504606849581⟩⟩] }

private theorem pc_b0_p45_11_eq :
    pc_b0_p45_11 = buildProbSlabCache spec_b0_p45.n ⟨91, 200⟩ ⟨92, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p45_12 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 24426620], [0, 0, 0, 22672413], [0, 0, 0, 20918206], [0, 0, 0, 19163998], [0, 0, 0, 17409791]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))))

private theorem ok_b0_p45_12 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_10 spec_b0_p45 5
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_12 = true := by
  prawitz_kernel_rfl

private def pc_b0_p45_13 : ProbSlabCache :=
  { n := 12, pL := ⟨180, 400⟩, pU := ⟨181, 400⟩,
    massTbl := [(⟨false, 836390751655084⟩, ⟨false, 883389054245606⟩), (⟨false, 8295163071209328⟩, ⟨false, 8673274350775044⟩), (⟨false, 37707008389903578⟩, ⟨false, 39029734578487686⟩), (⟨false, 103880799369445120⟩, ⟨false, 106444730668602920⟩), (⟨false, 193175596087700985⟩, ⟨false, 195955072367200740⟩), (⟨false, 255450468616430472⟩, ⟨false, 256523003826153768⟩), (⟨false, 244862867288600484⟩, ⟨false, 246313351398035460⟩), (⟨false, 171722010825771912⟩, ⟨false, 174492041499195552⟩), (⟨false, 87812391899542365⟩, ⟨false, 90134302258431585⟩), (⟨false, 31931778872560820⟩, ⟨false, 33108693472909340⟩), (⟨false, 7837800268719432⟩, ⟨false, 8209141806296706⟩), (⟨false, 1165953758983056⟩, ⟨false, 1233586273922544⟩), (⟨false, 79496847203390⟩, ⟨false, 84961611712322⟩)],
    cumHiTbl := [⟨false, 883389054245606⟩, ⟨false, 9556663405020650⟩, ⟨false, 48586397983508336⟩, ⟨false, 155031128652111256⟩, ⟨false, 350986201019311996⟩, ⟨false, 607509204845465764⟩, ⟨false, 852372072134067172⟩, ⟨false, 1024094082959839876⟩, ⟨false, 1111906474859382736⟩, ⟨false, 1143838253731943776⟩, ⟨false, 1151676054000663340⟩, ⟨false, 1152842007759646420⟩, ⟨false, 1152921504606849811⟩],
    cdfMidTbl := [⟨⟨false, 859595510997205⟩, ⟨false, 859595510997207⟩⟩, ⟨⟨false, 9341982193548205⟩, ⟨false, 9341982193548231⟩⟩, ⟨⟨false, 47705942918388835⟩, ⟨false, 47705942918388927⟩⟩, ⟨⟨false, 152864559635681655⟩, ⟨false, 152864559635681967⟩⟩, ⟨⟨false, 347431954689487935⟩, ⟨false, 347431954689488742⟩⟩, ⟨⟨false, 603427689047297799⟩, ⟨false, 603427689047299398⟩⟩, ⟨⟨false, 849024204127853823⟩, ⟨false, 849024204127856346⟩⟩, ⟨⟨false, 1022132584103279751⟩, ⟨false, 1022132584103283858⟩⟩, ⟨⟨false, 1111102010599761711⟩, ⟨false, 1111102010599766313⟩⟩, ⟨⟨false, 1143618298086706731⟩, ⟨false, 1143618298086711553⟩⟩, ⟨⟨false, 1151639969920046445⟩, ⟨false, 1151639969920051333⟩⟩, ⟨⟨false, 1152839317003018341⟩, ⟨false, 1152839317003023241⟩⟩, ⟨⟨false, 1152921504606843864⟩, ⟨false, 1152921504606848765⟩⟩] }

private theorem pc_b0_p45_13_eq :
    pc_b0_p45_13 = buildProbSlabCache spec_b0_p45.n ⟨180, 400⟩ ⟨181, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p45_14 : ProbSlabCache :=
  { n := 12, pL := ⟨181, 400⟩, pU := ⟨182, 400⟩,
    massTbl := [(⟨false, 791694753947222⟩, ⟨false, 836390751655086⟩), (⟨false, 7931474048718948⟩, ⟨false, 8295163071209352⟩), (⟨false, 36419291388842538⟩, ⟨false, 37707008389903644⟩), (⟨false, 101350321601977800⟩, ⟨false, 103880799369445340⟩), (⟨false, 190380535302797730⟩, ⟨false, 193175596087701480⟩), (⟨false, 254306476514562912⟩, ⟨false, 255450468616431264⟩), (⟨false, 246313351398034536⟩, ⟨false, 247696063516478808⟩), (⟨false, 174492041499194760⟩, ⟨false, 177250394076012576⟩), (⟨false, 90134302258431090⟩, ⟨false, 92487304248377940⟩), (⟨false, 33108693472909120⟩, ⟨false, 34317409527430700⟩), (⟨false, 8209141806296640⟩, ⟨false, 8595094312833600⟩), (⟨false, 1233586273922532⟩, ⟨false, 1304676534558564⟩), (⟨false, 84961611712320⟩, ⟨false, 90768780309502⟩)],
    cumHiTbl := [⟨false, 836390751655086⟩, ⟨false, 9131553822864438⟩, ⟨false, 46838562212768082⟩, ⟨false, 150719361582213422⟩, ⟨false, 343894957669914902⟩, ⟨false, 599345426286346166⟩, ⟨false, 845658777684381626⟩, ⟨false, 1020150819183577178⟩, ⟨false, 1110285121442008763⟩, ⟨false, 1143393814914918103⟩, ⟨false, 1151602956721214809⟩, ⟨false, 1152836542995137353⟩, ⟨false, 1152921504606849675⟩],
    cdfMidTbl := [⟨⟨false, 813761501035713⟩, ⟨false, 813761501035714⟩⟩, ⟨⟨false, 8925306348888261⟩, ⟨false, 8925306348888286⟩⟩, ⟨⟨false, 45984114789935445⟩, ⟨false, 45984114789935536⟩⟩, ⟨⟨false, 148595460816633525⟩, ⟨false, 148595460816633836⟩⟩, ⟨⟨false, 340375362114815865⟩, ⟨false, 340375362114816671⟩⟩, ⟨⟨false, 595262700041553513⟩, ⟨false, 595262700041555111⟩⟩, ⟨⟨false, 842275944004879353⟩, ⟨false, 842275944004881875⟩⟩, ⟨⟨false, 1018148727709398441⟩, ⟨false, 1018148727709401755⟩⟩, ⟨⟨false, 1109455679203592151⟩, ⟨false, 1109455679203595960⟩⟩, ⟨⟨false, 1143164729183141931⟩, ⟨false, 1143164729183145960⟩⟩, ⟨⟨false, 1151564993583080067⟩, ⟨false, 1151564993583084162⟩⟩, ⟨⟨false, 1152833683400919687⟩, ⟨false, 1152833683400923806⟩⟩, ⟨⟨false, 1152921504606845656⟩, ⟨false, 1152921504606849777⟩⟩] }

private theorem pc_b0_p45_14_eq :
    pc_b0_p45_14 = buildProbSlabCache spec_b0_p45.n ⟨181, 400⟩ ⟨182, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p45_15 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17084604], [0, 0, 0, 16208713], [0, 0, 0, 15332822], [0, 0, 0, 14456932], [0, 0, 0, 13581041]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩))))

private theorem ok_b0_p45_15 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_13 spec_b0_p45 5
      { pL := ⟨180, 400⟩, pU := ⟨181, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_15 = true := by
  prawitz_kernel_rfl

private def pc_b0_p45_16 : ProbSlabCache :=
  { n := 12, pL := ⟨360, 800⟩, pU := ⟨361, 800⟩,
    massTbl := [(⟨false, 859595510997205⟩, ⟨false, 883389054245606⟩), (⟨false, 8482386682551000⟩, ⟨false, 8673274350775044⟩), (⟨false, 38363960724840630⟩, ⟨false, 39029734578487686⟩), (⟨false, 105158616717292820⟩, ⟨false, 106444730668602920⟩), (⟨false, 194567395053806280⟩, ⟨false, 195955072367200740⟩), (⟨false, 255995734357809864⟩, ⟨false, 256523003826153768⟩), (⟨false, 244862867288600484⟩, ⟨false, 245596515080556948⟩), (⟨false, 171722010825771912⟩, ⟨false, 173108379975427512⟩), (⟨false, 87812391899542365⟩, ⟨false, 88969426496482455⟩), (⟨false, 31931778872560820⟩, ⟨false, 32516287486945240⟩), (⟨false, 7837800268719432⟩, ⟨false, 8021671833339780⟩), (⟨false, 1165953758983056⟩, ⟨false, 1199347082971908⟩), (⟨false, 79496847203390⟩, ⟨false, 82187603825524⟩)],
    cumHiTbl := [⟨false, 883389054245606⟩, ⟨false, 9556663405020650⟩, ⟨false, 48586397983508336⟩, ⟨false, 155031128652111256⟩, ⟨false, 350986201019311996⟩, ⟨false, 607509204845465764⟩, ⟨false, 852372072134067172⟩, ⟨false, 1024094082959839876⟩, ⟨false, 1111906474859382736⟩, ⟨false, 1143838253731943776⟩, ⟨false, 1151676054000663340⟩, ⟨false, 1152842007759646420⟩, ⟨false, 1152921504606849811⟩],
    cdfMidTbl := [⟨⟨false, 871417844252222⟩, ⟨false, 871417844252223⟩⟩, ⟨⟨false, 9448786659349178⟩, ⟨false, 9448786659349191⟩⟩, ⟨⟨false, 48144527314942958⟩, ⟨false, 48144527314943103⟩⟩, ⟨⟨false, 153945168242827498⟩, ⟨false, 153945168242827863⟩⟩, ⟨⟨false, 349206931320484543⟩, ⟨false, 349206931320485403⟩⟩, ⟨⟨false, 605468558039921431⟩, ⟨false, 605468558039923083⟩⟩, ⟨⟨false, 850700342274468079⟩, ⟨false, 850700342274470655⟩⟩, ⟨⟨false, 1023115862930838367⟩, ⟨false, 1023115862930841735⟩⟩, ⟨⟨false, 1111505787840709732⟩, ⟨false, 1111505787840713595⟩⟩, ⟨⟨false, 1143728837194782232⟩, ⟨false, 1143728837194786535⟩⟩, ⟨⟨false, 1151658126813992554⟩, ⟨false, 1151658126813996989⟩⟩, ⟨⟨false, 1152840672644057842⟩, ⟨false, 1152840672644062301⟩⟩, ⟨⟨false, 1152921504606844823⟩, ⟨false, 1152921504606849283⟩⟩] }

private theorem pc_b0_p45_16_eq :
    pc_b0_p45_16 = buildProbSlabCache spec_b0_p45.n ⟨360, 800⟩ ⟨361, 800⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p45_17 : ProbSlabCache :=
  { n := 12, pL := ⟨361, 800⟩, pU := ⟨362, 800⟩,
    massTbl := [(⟨false, 836390751655084⟩, ⟨false, 859595510997207⟩), (⟨false, 8295163071209328⟩, ⟨false, 8482386682551024⟩), (⟨false, 37707008389903578⟩, ⟨false, 38363960724840696⟩), (⟨false, 103880799369445120⟩, ⟨false, 105158616717293040⟩), (⟨false, 193175596087700985⟩, ⟨false, 194567395053806775⟩), (⟨false, 255450468616430472⟩, ⟨false, 255995734357810656⟩), (⟨false, 245596515080556024⟩, ⟨false, 246313351398035460⟩), (⟨false, 173108379975425928⟩, ⟨false, 174492041499195552⟩), (⟨false, 88969426496481960⟩, ⟨false, 90134302258431585⟩), (⟨false, 32516287486945020⟩, ⟨false, 33108693472909340⟩), (⟨false, 8021671833339714⟩, ⟨false, 8209141806296706⟩), (⟨false, 1199347082971896⟩, ⟨false, 1233586273922544⟩), (⟨false, 82187603825523⟩, ⟨false, 84961611712322⟩)],
    cumHiTbl := [⟨false, 859595510997207⟩, ⟨false, 9341982193548231⟩, ⟨false, 47705942918388927⟩, ⟨false, 152864559635681967⟩, ⟨false, 347431954689488742⟩, ⟨false, 603427689047299398⟩, ⟨false, 849024204127856346⟩, ⟨false, 1022132584103283858⟩, ⟨false, 1111102010599766313⟩, ⟨false, 1143618298086711553⟩, ⟨false, 1151639969920051333⟩, ⟨false, 1152839317003023241⟩, ⟨false, 1152921504606848765⟩],
    cdfMidTbl := [⟨⟨false, 847920369422625⟩, ⟨false, 847920369422626⟩⟩, ⟨⟨false, 9236240922570513⟩, ⟨false, 9236240922570526⟩⟩, ⟨⟨false, 47270627102265561⟩, ⟨false, 47270627102265640⟩⟩, ⟨⟨false, 151789293799032961⟩, ⟨false, 151789293799033260⟩⟩, ⟨⟨false, 345661290434114506⟩, ⟨false, 345661290434115300⟩⟩, ⟨⟨false, 601386633316055746⟩, ⟨false, 601386633316057332⟩⟩, ⟨⟨false, 847343676327363682⟩, ⟨false, 847343676327366192⟩⟩, ⟨⟨false, 1021144238728903690⟩, ⟨false, 1021144238728906992⟩⟩, ⟨⟨false, 1110695127138477160⟩, ⟨false, 1110695127138480957⟩⟩, ⟨⟨false, 1143506627110665900⟩, ⟨false, 1143506627110669917⟩⟩, ⟨⟨false, 1151621580752590326⟩, ⟨false, 1151621580752594475⟩⟩, ⟨⟨false, 1152837940550063394⟩, ⟨false, 1152837940550067567⟩⟩, ⟨⟨false, 1152921504606845324⟩, ⟨false, 1152921504606849498⟩⟩] }

private theorem pc_b0_p45_17_eq :
    pc_b0_p45_17 = buildProbSlabCache spec_b0_p45.n ⟨361, 800⟩ ⟨362, 800⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p45_18 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13456575], [0, 0, 0, 13016478], [0, 0, 0, 12576380], [0, 0, 0, 12136283], [0, 0, 0, 11696185]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7321267], [0, 0, 0, 7170710], [0, 0, 0, 7020153], [0, 0, 0, 6869597], [0, 0, 0, 6719040]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [12], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩))))

private theorem ok_b0_p45_18 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_16 spec_b0_p45 5
      { pL := ⟨360, 800⟩, pU := ⟨361, 800⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨27627, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_19 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13461480], [0, 0, 0, 13023535], [0, 0, 0, 12585590], [0, 0, 0, 12147645], [0, 0, 0, 11709699]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [12], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [10], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p45_19 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_17 spec_b0_p45 5
      { pL := ⟨361, 800⟩, pU := ⟨362, 800⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨27627, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_20 : SlimCountTreeJ := .split 0 t_b0_p45_18 t_b0_p45_19

private theorem ok_b0_p45_20 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_13 spec_b0_p45 5
      { pL := ⟨180, 400⟩, pU := ⟨181, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨27627, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_20 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨360, 800⟩, pU := ⟨361, 800⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨27627, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨361, 800⟩, pU := ⟨362, 800⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨27627, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p45_16_eq pc_b0_p45_17_eq ok_b0_p45_18 ok_b0_p45_19

private def t_b0_p45_21 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13510520], [0, 0, 0, 12633416], [0, 0, 0, 11756313], [0, 0, 0, 10879209], [0, 0, 0, 10002105]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩))

private theorem ok_b0_p45_21 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_13 spec_b0_p45 5
      { pL := ⟨180, 400⟩, pU := ⟨181, 400⟩, lamL := ⟨27627, 3200000⟩, lamU := ⟨55254, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_22 : SlimCountTreeJ := .split 1 t_b0_p45_20 t_b0_p45_21

private theorem ok_b0_p45_22 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_13 spec_b0_p45 5
      { pL := ⟨180, 400⟩, pU := ⟨181, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨180, 400⟩, pU := ⟨181, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨27627, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨180, 400⟩, pU := ⟨181, 400⟩, lamL := ⟨27627, 3200000⟩, lamU := ⟨55254, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_20 ok_b0_p45_21

private def t_b0_p45_23 : SlimCountTreeJ := .split 3 t_b0_p45_15 t_b0_p45_22

private theorem ok_b0_p45_23 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_13 spec_b0_p45 5
      { pL := ⟨180, 400⟩, pU := ⟨181, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨180, 400⟩, pU := ⟨181, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨180, 400⟩, pU := ⟨181, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_15 ok_b0_p45_22

private def t_b0_p45_24 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17075903], [0, 0, 0, 16204355], [0, 0, 0, 15332806], [0, 0, 0, 14461257], [0, 0, 0, 13589708]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17068448], [0, 0, 0, 16201278], [0, 0, 0, 15334108], [0, 0, 0, 14466937], [0, 0, 0, 13599767]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p45_24 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_14 spec_b0_p45 5
      { pL := ⟨181, 400⟩, pU := ⟨182, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_25 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [12], 4, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [12], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [10], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11640342], [0, 0, 0, 11205959], [0, 0, 0, 10771576], [0, 0, 0, 10337193], [0, 0, 0, 9902810]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11648286], [0, 0, 0, 11214999], [0, 0, 0, 10781712], [0, 0, 0, 10348424], [0, 0, 0, 9915137]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))))

private theorem ok_b0_p45_25 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_14 spec_b0_p45 5
      { pL := ⟨181, 400⟩, pU := ⟨182, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨27627, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_26 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13512018], [0, 0, 0, 12643653], [0, 0, 0, 11775288], [0, 0, 0, 10906923], [0, 0, 0, 10038559]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))

private theorem ok_b0_p45_26 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_14 spec_b0_p45 5
      { pL := ⟨181, 400⟩, pU := ⟨182, 400⟩, lamL := ⟨27627, 3200000⟩, lamU := ⟨55254, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_27 : SlimCountTreeJ := .split 1 t_b0_p45_25 t_b0_p45_26

private theorem ok_b0_p45_27 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_14 spec_b0_p45 5
      { pL := ⟨181, 400⟩, pU := ⟨182, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨181, 400⟩, pU := ⟨182, 400⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨27627, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨181, 400⟩, pU := ⟨182, 400⟩, lamL := ⟨27627, 3200000⟩, lamU := ⟨55254, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_25 ok_b0_p45_26

private def t_b0_p45_28 : SlimCountTreeJ := .split 3 t_b0_p45_24 t_b0_p45_27

private theorem ok_b0_p45_28 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_14 spec_b0_p45 5
      { pL := ⟨181, 400⟩, pU := ⟨182, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨181, 400⟩, pU := ⟨182, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨181, 400⟩, pU := ⟨182, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_24 ok_b0_p45_27

private def t_b0_p45_29 : SlimCountTreeJ := .split 0 t_b0_p45_23 t_b0_p45_28

private theorem ok_b0_p45_29 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_10 spec_b0_p45 5
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_29 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨180, 400⟩, pU := ⟨181, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨181, 400⟩, pU := ⟨182, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p45_13_eq pc_b0_p45_14_eq ok_b0_p45_23 ok_b0_p45_28

private def t_b0_p45_30 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17192184], [0, 0, 0, 15437977], [0, 0, 0, 13683769], [0, 0, 0, 11929562], [0, 0, 0, 10175354]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17156346], [0, 0, 0, 15419616], [0, 0, 0, 13682886], [0, 0, 0, 11946157], [0, 0, 0, 10209427]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p45_30 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_10 spec_b0_p45 5
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨27627, 1600000⟩, lamU := ⟨55254, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_31 : SlimCountTreeJ := .split 1 t_b0_p45_29 t_b0_p45_30

private theorem ok_b0_p45_31 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_10 spec_b0_p45 5
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨27627, 1600000⟩, lamU := ⟨55254, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_29 ok_b0_p45_30

private def t_b0_p45_32 : SlimCountTreeJ := .split 3 t_b0_p45_12 t_b0_p45_31

private theorem ok_b0_p45_32 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_10 spec_b0_p45 5
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_12 ok_b0_p45_31

private def t_b0_p45_33 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))))

private theorem ok_b0_p45_33 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_11 spec_b0_p45 5
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_33 = true := by
  prawitz_kernel_rfl

private def pc_b0_p45_34 : ProbSlabCache :=
  { n := 12, pL := ⟨182, 400⟩, pU := ⟨183, 400⟩,
    massTbl := [(⟨false, 749198070279030⟩, ⟨false, 791694753947223⟩), (⟨false, 7581746370197004⟩, ⟨false, 7931474048718972⟩), (⟨false, 35166026366835408⟩, ⟨false, 36419291388842604⟩), (⟨false, 98853806837647840⟩, ⟨false, 101350321601978020⟩), (⟨false, 187571681868209760⟩, ⟨false, 190380535302798225⟩), (⟨false, 253092112677474048⟩, ⟨false, 254306476514563704⟩), (⟨false, 247696063516477884⟩, ⟨false, 249009981827838000⟩), (⟨false, 177250394076010992⟩, ⟨false, 179995365402874560⟩), (⟨false, 92487304248377445⟩, ⟨false, 94870829114994240⟩), (⟨false, 34317409527430480⟩, ⟨false, 35558344553085420⟩), (⟨false, 8595094312833534⟩, ⟨false, 8996097308591712⟩), (⟨false, 1304676534558540⟩, ⟨false, 1379376462063084⟩), (⟨false, 90768780309501⟩, ⟨false, 96937746757889⟩)],
    cumHiTbl := [⟨false, 791694753947223⟩, ⟨false, 8723168802666195⟩, ⟨false, 45142460191508799⟩, ⟨false, 146492781793486819⟩, ⟨false, 336873317096285044⟩, ⟨false, 591179793610848748⟩, ⟨false, 838875857127327556⟩, ⟨false, 1016126251203340132⟩, ⟨false, 1108613555451718072⟩, ⟨false, 1142930964979148772⟩, ⟨false, 1151526059291982372⟩, ⟨false, 1152830735826540936⟩, ⟨false, 1152921504606850438⟩],
    cdfMidTbl := [⟨⟨false, 770177770297334⟩, ⟨false, 770177770297335⟩⟩, ⟨⟨false, 8525071181567030⟩, ⟨false, 8525071181567055⟩⟩, ⟨⟨false, 44313458591047340⟩, ⟨false, 44313458591047431⟩⟩, ⟨⟨false, 144411247130973000⟩, ⟨false, 144411247130973531⟩⟩, ⟨⟨false, 333388968598591215⟩, ⟨false, 333388968598592241⟩⟩, ⟨⟨false, 587096990063163879⟩, ⟨false, 587096990063165697⟩⟩, ⟨⟨false, 835458673910666643⟩, ⟨false, 835458673910669385⟩⟩, ⟨⟨false, 1014083333229560211⟩, ⟨false, 1014083333229563745⟩⟩, ⟨⟨false, 1107758621521796301⟩, ⟨false, 1107758621521800330⟩⟩, ⟨⟨false, 1142692445508172781⟩, ⟨false, 1142692445508177250⟩⟩, ⟨⟨false, 1151486132235777923⟩, ⟨false, 1151486132235782458⟩⟩, ⟨⟨false, 1152827697818045783⟩, ⟨false, 1152827697818050342⟩⟩, ⟨⟨false, 1152921504606844207⟩, ⟨false, 1152921504606848767⟩⟩] }

private theorem pc_b0_p45_34_eq :
    pc_b0_p45_34 = buildProbSlabCache spec_b0_p45.n ⟨182, 400⟩ ⟨183, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p45_35 : ProbSlabCache :=
  { n := 12, pL := ⟨183, 400⟩, pU := ⟨184, 400⟩,
    massTbl := [(⟨false, 708801874985091⟩, ⟨false, 749198070279031⟩), (⟨false, 7245530277625368⟩, ⟨false, 7581746370197016⟩), (⟨false, 33946651115541120⟩, ⟨false, 35166026366835474⟩), (⟨false, 96391725389807980⟩, ⟨false, 98853806837648060⟩), (⟨false, 184750806997132200⟩, ⟨false, 187571681868210255⟩), (⟨false, 251808507314609256⟩, ⟨false, 253092112677474840⟩), (⟨false, 249009981827837076⟩, ⟨false, 250254133812668832⟩), (⟨false, 179995365402873768⟩, ⟨false, 182725240561631064⟩), (⟨false, 94870829114993745⟩, ⟨false, 97284271595312835⟩), (⟨false, 35558344553085200⟩, ⟨false, 36831905295344940⟩), (⟨false, 8996097308591580⟩, ⟨false, 9412598019921492⟩), (⟨false, 1379376462063060⟩, ⟨false, 1457843464364952⟩), (⟨false, 96937746757888⟩, ⟨false, 103488887902450⟩)],
    cumHiTbl := [⟨false, 749198070279031⟩, ⟨false, 8330944440476047⟩, ⟨false, 43496970807311521⟩, ⟨false, 142350777644959581⟩, ⟨false, 329922459513169836⟩, ⟨false, 583014572190644676⟩, ⟨false, 832024554018482676⟩, ⟨false, 1012019919421357236⟩, ⟨false, 1106890748536351476⟩, ⟨false, 1142449093089436896⟩, ⟨false, 1151445190398028608⟩, ⟨false, 1152824566860091692⟩, ⟨false, 1152921504606849581⟩],
    cdfMidTbl := [⟨⟨false, 728743429632896⟩, ⟨false, 728743429632897⟩⟩, ⟨⟨false, 8140720482989180⟩, ⟨false, 8140720482989205⟩⟩, ⟨⟨false, 42692858317168508⟩, ⟨false, 42692858317168665⟩⟩, ⟨⟨false, 140311292382940688⟩, ⟨false, 140311292382941285⟩⟩, ⟨⟨false, 326473929634237163⟩, ⟨false, 326473929634238255⟩⟩, ⟨⟨false, 578932822460937635⟩, ⟨false, 578932822460939519⟩⟩, ⟨⟨false, 828573659901966515⟩, ⟨false, 828573659901969323⟩⟩, ⟨⟨false, 1009935957508414979⟩, ⟨false, 1009935957508418579⟩⟩, ⟨⟨false, 1106009807424071009⟩, ⟨false, 1106009807424075104⟩⟩, ⟨⟨false, 1142200829152627209⟩, ⟨false, 1142200829152631524⟩⟩, ⟨⟨false, 1151403211351966725⟩, ⟨false, 1151403211351971172⟩⟩, ⟨⟨false, 1152821340374497737⟩, ⟨false, 1152821340374502208⟩⟩, ⟨⟨false, 1152921504606843557⟩, ⟨false, 1152921504606848029⟩⟩] }

private theorem pc_b0_p45_35_eq :
    pc_b0_p45_35 = buildProbSlabCache spec_b0_p45.n ⟨183, 400⟩ ⟨184, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p45_36 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17037485], [0, 0, 0, 16178002], [0, 0, 0, 15318519], [0, 0, 0, 14459037], [0, 0, 0, 13599554]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11654969], [0, 0, 0, 11223591], [0, 0, 0, 10792212], [0, 0, 0, 10360834], [0, 0, 0, 9929456]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [12], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13519334], [0, 0, 0, 12659851], [0, 0, 0, 11800369], [0, 0, 0, 10940886], [0, 0, 0, 10081403]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p45_36 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_34 spec_b0_p45 5
      { pL := ⟨182, 400⟩, pU := ⟨183, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_36 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_37 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17025291], [0, 0, 0, 16174828], [0, 0, 0, 15324364], [0, 0, 0, 14473900], [0, 0, 0, 13623437]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5656331], [0, 0, 0, 5451540], [0, 0, 0, 5246750], [0, 0, 0, 5041959], [0, 0, 0, 4837169]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13532147], [0, 0, 0, 12681684], [0, 0, 0, 11831220], [0, 0, 0, 10980756], [0, 0, 0, 10130293]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p45_37 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_35 spec_b0_p45 5
      { pL := ⟨183, 400⟩, pU := ⟨184, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_38 : SlimCountTreeJ := .split 0 t_b0_p45_36 t_b0_p45_37

private theorem ok_b0_p45_38 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_11 spec_b0_p45 5
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_38 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨182, 400⟩, pU := ⟨183, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨183, 400⟩, pU := ⟨184, 400⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p45_34_eq pc_b0_p45_35_eq ok_b0_p45_36 ok_b0_p45_37

private def t_b0_p45_39 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17125675], [0, 0, 0, 15406710], [0, 0, 0, 13687744], [0, 0, 0, 11968779], [0, 0, 0, 10249813]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17099880], [0, 0, 0, 15398952], [0, 0, 0, 13698025], [0, 0, 0, 11997098], [0, 0, 0, 10296170]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p45_39 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_11 spec_b0_p45 5
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨27627, 1600000⟩, lamU := ⟨55254, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_39 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_40 : SlimCountTreeJ := .split 1 t_b0_p45_38 t_b0_p45_39

private theorem ok_b0_p45_40 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_11 spec_b0_p45 5
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_40 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨27627, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨27627, 1600000⟩, lamU := ⟨55254, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_38 ok_b0_p45_39

private def t_b0_p45_41 : SlimCountTreeJ := .split 3 t_b0_p45_33 t_b0_p45_40

private theorem ok_b0_p45_41 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_11 spec_b0_p45 5
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_33 ok_b0_p45_40

private def t_b0_p45_42 : SlimCountTreeJ := .split 0 t_b0_p45_32 t_b0_p45_41

private theorem ok_b0_p45_42 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_42 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p45_10_eq pc_b0_p45_11_eq ok_b0_p45_32 ok_b0_p45_41

private def t_b0_p45_43 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 24505234], [0, 0, 0, 22763707], [0, 0, 0, 21022179], [0, 0, 0, 19280652], [0, 0, 0, 17539125]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 24769103], [0, 0, 0, 23027575], [0, 0, 0, 21286048], [0, 0, 0, 19544521], [0, 0, 0, 17802993]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p45_43 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_10 spec_b0_p45 5
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨27627, 800000⟩, lamU := ⟨55254, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_44 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8479990], [0, 0, 0, 7657472], [0, 0, 0, 6834953], [0, 0, 0, 6012434], [0, 0, 0, 5189916]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 24320485], [0, 0, 0, 22614910], [0, 0, 0, 20909335], [0, 0, 0, 19203761], [0, 0, 0, 17498186]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p45_44 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_11 spec_b0_p45 5
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨27627, 800000⟩, lamU := ⟨55254, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_45 : SlimCountTreeJ := .split 0 t_b0_p45_43 t_b0_p45_44

private theorem ok_b0_p45_45 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 800000⟩, lamU := ⟨55254, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_45 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨27627, 800000⟩, lamU := ⟨55254, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨27627, 800000⟩, lamU := ⟨55254, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p45_10_eq pc_b0_p45_11_eq ok_b0_p45_43 ok_b0_p45_44

private def t_b0_p45_46 : SlimCountTreeJ := .split 1 t_b0_p45_42 t_b0_p45_45

private theorem ok_b0_p45_46 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 800000⟩, lamU := ⟨55254, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_42 ok_b0_p45_45

private def t_b0_p45_47 : SlimCountTreeJ := .split 3 t_b0_p45_9 t_b0_p45_46

private theorem ok_b0_p45_47 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_9 ok_b0_p45_46

private def t_b0_p45_48 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 32668361556441548⟩), (false, ⟨false, 27210752641516381⟩), (false, ⟨false, 24481948184053797⟩), (false, ⟨false, 23799747069688151⟩), (false, ⟨false, 23458646512505328⟩), (false, ⟨false, 23288096233913916⟩), (false, ⟨false, 23245458664266063⟩), (false, ⟨false, 23224139879442136⟩), (false, ⟨false, 23218810183236154⟩), (true, ⟨false, 22458274866873764⟩), (true, ⟨false, 17000665951948597⟩), (true, ⟨false, 14271861494486013⟩), (true, ⟨false, 12907459265754721⟩), (true, ⟨false, 12822184126459015⟩), (true, ⟨false, 12800865341635088⟩), (true, ⟨false, 12790205949223125⟩)], [(false, ⟨false, 22852393569074919⟩), (false, ⟨false, 22669185261994301⟩), (false, ⟨false, 22577581108453992⟩), (false, ⟨false, 22531779031683838⟩), (false, ⟨false, 22508877993298761⟩), (false, ⟨false, 22497427474106222⟩), (false, ⟨false, 22491702214509953⟩), (false, ⟨false, 22488839584711818⟩), (false, ⟨false, 22487408269812751⟩), (false, ⟨false, 22486692612363217⟩), (false, ⟨false, 22486334783638450⟩), (true, ⟨false, 12166631493123277⟩), (true, ⟨false, 12088684686110796⟩), (true, ⟨false, 12049711282604555⟩), (true, ⟨false, 12030224580851435⟩), (true, ⟨false, 12020481229974875⟩), (true, ⟨false, 12015609554536595⟩), (true, ⟨false, 12013173716817455⟩), (true, ⟨false, 12011955797957885⟩), (true, ⟨false, 12011346838528100⟩), (true, ⟨false, 12011042358813207⟩), (false, ⟨false, 22303037019376641⟩), (false, ⟨false, 22211388137245736⟩), (false, ⟨false, 22165563696180284⟩), (false, ⟨false, 22142651475647558⟩), (false, ⟨false, 22131195365381195⟩), (false, ⟨false, 22125467310248013⟩), (false, ⟨false, 22122603282681422⟩), (false, ⟨false, 22121171268898127⟩), (false, ⟨false, 22120455262006479⟩), (false, ⟨false, 22120097258560655⟩), (false, ⟨false, 22119918256837743⟩), (true, ⟨false, 11952544193589484⟩), (true, ⟨false, 11923295110977623⟩), (true, ⟨false, 11908670569671692⟩), (true, ⟨false, 11901358299018727⟩), (true, ⟨false, 11897702163692244⟩), (true, ⟨false, 11895874096029003⟩), (true, ⟨false, 11894960062197382⟩), (true, ⟨false, 11894503045281572⟩), (true, ⟨false, 11894274536823667⟩), (true, ⟨false, 11894160282594714⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p45_48 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_48 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_49 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8861494], [0, 0, 0, 8021637], [0, 0, 0, 7181780], [0, 0, 0, 6341923], [0, 0, 0, 5502066]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8813364], [0, 0, 0, 7990845], [0, 0, 0, 7168326], [0, 0, 0, 6345808], [0, 0, 0, 5523289]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9208830], [0, 0, 0, 7989315], [0, 0, 0, 6769801], [0, 0, 0, 5550287], [0, 0, 0, 4330773]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12557131], [0, 0, 0, 10877417], [0, 0, 0, 9197703], [0, 0, 0, 7517989], [0, 0, 0, 5838276]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47775903440873537⟩), (false, ⟨false, 40524101885618245⟩), (false, ⟨false, 38711151496804422⟩), (false, ⟨false, 37804676302397510⟩), (false, ⟨false, 37578057503795782⟩), (false, ⟨false, 37521402804145350⟩), (true, ⟨false, 14503603110510583⟩), (true, ⟨false, 7251801555255291⟩), (true, ⟨false, 3625900777627645⟩), (true, ⟨false, 3172663180424189⟩), (true, ⟨false, 3144335830598973⟩), (true, ⟨false, 3130172155686365⟩), (true, ⟨false, 3123090318230061⟩)], [(false, ⟨false, 36990264994922550⟩), (false, ⟨false, 36724696090311150⟩), (false, ⟨false, 36591911638005450⟩), (false, ⟨false, 36525519411852600⟩), (false, ⟨false, 36492323298776175⟩), (false, ⟨false, 36475725242237963⟩), (false, ⟨false, 36467426213968857⟩), (false, ⟨false, 36463276699834304⟩), (false, ⟨false, 36461201942767027⟩), (false, ⟨false, 36460164564233389⟩), (true, ⟨false, 2927897173340682⟩), (true, ⟨false, 2879098887118337⟩), (true, ⟨false, 2854699744007164⟩), (true, ⟨false, 2842500172451578⟩), (true, ⟨false, 2839450279562681⟩), (true, ⟨false, 2838687806340457⟩), (false, ⟨false, 36260923049616486⟩), (false, ⟨false, 36161302292308035⟩), (false, ⟨false, 36136397102980922⟩), (false, ⟨false, 36123944508317365⟩), (false, ⟨false, 36117718210985587⟩), (false, ⟨false, 36114605062319698⟩), (false, ⟨false, 36113048487986753⟩), (false, ⟨false, 36112270200820281⟩), (true, ⟨false, 2749978812392317⟩), (true, ⟨false, 2747206656331437⟩), (true, ⟨false, 2745820578300997⟩), (true, ⟨false, 2745127539285777⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12434514], [0, 0, 0, 10789477], [0, 0, 0, 9144439], [0, 0, 0, 7499402], [0, 0, 0, 5854364]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 162153, 0], [0, 0, 628774, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p45_49 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_49 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_50 : SlimCountTreeJ := .split 3 t_b0_p45_48 t_b0_p45_49

private theorem ok_b0_p45_50 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_48 ok_b0_p45_49

private def t_b0_p45_51 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15514094], [0, 0, 0, 14674237], [0, 0, 0, 13834380], [0, 0, 0, 12994523], [0, 0, 0, 12154666]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15714624], [0, 0, 0, 14868652], [0, 0, 0, 14022680], [0, 0, 0, 13176708], [0, 0, 0, 12330736]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15644986], [0, 0, 0, 14807443], [0, 0, 0, 13969900], [0, 0, 0, 13132357], [0, 0, 0, 12294813]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15369681], [0, 0, 0, 14547163], [0, 0, 0, 13724644], [0, 0, 0, 12902125], [0, 0, 0, 12079607]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15492525], [0, 0, 0, 14670006], [0, 0, 0, 13847487], [0, 0, 0, 13024969], [0, 0, 0, 12202450]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 21458547106282024⟩), (false, ⟨false, 16167559484788814⟩), (false, ⟨false, 16002216121617151⟩), (false, ⟨false, 15960880280824235⟩), (false, ⟨false, 15950546320626006⟩), (true, ⟨false, 33668089317033287⟩), (true, ⟨false, 28377101695540077⟩), (true, ⟨false, 28046414969196751⟩), (true, ⟨false, 27881071606025088⟩), (true, ⟨false, 27870737645826859⟩), (true, ⟨false, 27865570665727744⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10248732656122503⟩), (false, ⟨false, 8967641074107190⟩), (false, ⟨false, 8327095283099533⟩), (false, ⟨false, 8166958835347619⟩), (false, ⟨false, 8086890611471662⟩), (false, ⟨false, 8046856499533683⟩), (false, ⟨false, 8026839443564694⟩), (false, ⟨false, 8016830915580199⟩), (true, ⟨false, 44877903767192808⟩), (true, ⟨false, 44237357976185151⟩), (true, ⟨false, 44157289752309194⟩), (true, ⟨false, 44117255640371215⟩), (true, ⟨false, 44097238584402226⟩), (true, ⟨false, 44087230056417731⟩)], [(true, ⟨false, 43791665714375623⟩), (true, ⟨false, 43643883543354569⟩), (true, ⟨false, 43606938000599305⟩), (true, ⟨false, 43597701614910489⟩)], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6416905977277427⟩), (false, ⟨false, 3208452988638713⟩), (false, ⟨false, 1604226494319356⟩), (false, ⟨false, 1403698182529436⟩), (false, ⟨false, 1303434026634476⟩), (false, ⟨false, 1253301948686996⟩), (false, ⟨false, 1247035438943561⟩), (false, ⟨false, 1243902184071843⟩), (true, ⟨false, 40253039562614947⟩), (true, ⟨false, 37044586573976233⟩), (true, ⟨false, 35440360079656876⟩), (true, ⟨false, 35390228001709396⟩), (true, ⟨false, 35365161962735656⟩), (true, ⟨false, 35358895452992221⟩), (true, ⟨false, 35355762198120503⟩)], [(false, ⟨false, 1088414411062862⟩), (false, ⟨false, 1068978439436739⟩), (false, ⟨false, 1064119446530208⟩), (false, ⟨false, 1061689950076943⟩), (false, ⟨false, 1061082575963626⟩), (true, ⟨false, 34975855044924757⟩), (true, ⟨false, 34880878256625820⟩), (true, ⟨false, 34857134059551086⟩), (true, ⟨false, 34845261961013719⟩), (true, ⟨false, 34839325911745035⟩), (true, ⟨false, 34836357887110693⟩), (true, ⟨false, 34834873874793522⟩), (true, ⟨false, 34834131868634937⟩), (true, ⟨false, 34833760865555644⟩), (false, ⟨false, 994764914965899⟩), (false, ⟨false, 978185499716467⟩), (false, ⟨false, 969895792091751⟩), (false, ⟨false, 967823365185572⟩), (false, ⟨false, 966787151732482⟩), (false, ⟨false, 966269045005937⟩), (false, ⟨false, 966009991642665⟩), (true, ⟨false, 34832786620164805⟩), (true, ⟨false, 34832299497469386⟩), (true, ⟨false, 34832055936121676⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p45_51 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_52 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 17277720], [0, 0, 0, 16088233], [0, 0, 0, 14898747], [0, 0, 0, 13709260], [0, 0, 0, 12519773]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12308309], [0, 0, 0, 11118822], [0, 0, 0, 9929335], [0, 0, 0, 8739849], [0, 0, 0, 7779340]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12240444], [0, 0, 0, 11075513], [0, 0, 0, 9910583], [0, 0, 0, 8745652], [0, 0, 0, 7764112]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12430361], [0, 0, 0, 10750647], [0, 0, 0, 9070933], [0, 0, 0, 7391219], [0, 0, 0, 5874312]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12303590], [0, 0, 0, 10623876], [0, 0, 0, 8944163], [0, 0, 0, 7264449], [0, 0, 0, 6029983]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12307916], [0, 0, 0, 10662878], [0, 0, 0, 9017841], [0, 0, 0, 7372804], [0, 0, 0, 5861296]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)))))

private theorem ok_b0_p45_52 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_52 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_53 : SlimCountTreeJ := .split 3 t_b0_p45_51 t_b0_p45_52

private theorem ok_b0_p45_53 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_53 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_51 ok_b0_p45_52

private def t_b0_p45_54 : SlimCountTreeJ := .split 2 t_b0_p45_50 t_b0_p45_53

private theorem ok_b0_p45_54 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_54 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_50 ok_b0_p45_53

private def t_b0_p45_55 : SlimCountTreeJ := .split 1 t_b0_p45_47 t_b0_p45_54

private theorem ok_b0_p45_55 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_55 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_47 ok_b0_p45_54

private def t_b0_p45_56 : SlimCountTreeJ := .split 3 t_b0_p45_6 t_b0_p45_55

private theorem ok_b0_p45_56 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_6 ok_b0_p45_55

private def t_b0_p45_57 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p45_57 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_57 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_58 : SlimCountTreeJ := .split 1 t_b0_p45_56 t_b0_p45_57

private theorem ok_b0_p45_58 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨27627, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_58 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_56 ok_b0_p45_57

private def t_b0_p45_59 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p45_59 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_59 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_60 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3664890], [0, 0, 0, 4945492], [0, 0, 0, 6356565], [0, 0, 0, 7767637], [0, 0, 0, 9178710]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3674617], [0, 0, 0, 4927176], [0, 0, 0, 6337266], [0, 0, 0, 7747355], [0, 0, 0, 9157445]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p45_60 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 800000⟩, lamU := ⟨55254, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_60 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_61 : SlimCountTreeJ := .split 1 t_b0_p45_59 t_b0_p45_60

private theorem ok_b0_p45_61 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨27627, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 800000⟩, lamU := ⟨55254, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_59 ok_b0_p45_60

private def t_b0_p45_62 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p45_62 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_63 : SlimCountTreeJ := .split 3 t_b0_p45_61 t_b0_p45_62

private theorem ok_b0_p45_63 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_63 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_61 ok_b0_p45_62

private def t_b0_p45_64 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3942458], [0, 0, 0, 4480504], [0, 0, 0, 5186040], [0, 0, 0, 5891576], [0, 0, 0, 6597113]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4878937], [0, 0, 0, 5403480], [0, 0, 0, 5928022], [0, 0, 0, 6452565], [0, 0, 0, 6977107]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3967583], [0, 0, 0, 4486068], [0, 0, 0, 5191113], [0, 0, 0, 5896158], [0, 0, 0, 6601203]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4863808], [0, 0, 0, 5387985], [0, 0, 0, 5912162], [0, 0, 0, 6436339], [0, 0, 0, 6960516]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4279608], [0, 0, 0, 4685189], [0, 0, 0, 5390725], [0, 0, 0, 6096262], [0, 0, 0, 6801798]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53455726584550824⟩), (false, ⟨false, 45761864053042726⟩), (false, ⟨false, 41914932787288677⟩), (false, ⟨false, 41854824486261269⟩), (true, ⟨false, 15387725063016196⟩), (true, ⟨false, 7693862531508098⟩), (true, ⟨false, 3846931265754049⟩), (true, ⟨false, 2885198449315536⟩), (true, ⟨false, 2764981847260722⟩), (true, ⟨false, 2734927696747018⟩), (true, ⟨false, 2719900621490166⟩), (true, ⟨false, 2712387083861740⟩)], [(false, ⟨false, 41381471615670438⟩), (false, ⟨false, 41144795180375023⟩), (false, ⟨false, 41026456962727315⟩), (false, ⟨false, 40967287853903461⟩), (false, ⟨false, 40937703299491534⟩), (false, ⟨false, 40922911022285571⟩), (false, ⟨false, 40915514883682589⟩), (false, ⟨false, 40911816814381098⟩), (false, ⟨false, 40909967779730353⟩), (false, ⟨false, 40909043262404980⟩), (true, ⟨false, 2542862891120381⟩), (true, ⟨false, 2500481842935041⟩), (true, ⟨false, 2497833027423457⟩), (true, ⟨false, 2496508619667665⟩), (false, ⟨false, 40731478153600583⟩), (false, ⟨false, 40642695599198384⟩), (false, ⟨false, 40598304321997285⟩), (false, ⟨false, 40576108683396735⟩), (false, ⟨false, 40565010864096460⟩), (false, ⟨false, 40559461954446323⟩), (false, ⟨false, 40556687499621254⟩), (false, ⟨false, 40555300272208720⟩), (false, ⟨false, 40554606658502453⟩), (true, ⟨false, 2418492725303050⟩), (true, ⟨false, 2398988751711896⟩), (true, ⟨false, 2394112758314107⟩), (true, ⟨false, 2392893759964660⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5767803], [0, 0, 0, 6608877], [0, 0, 0, 7580657], [0, 0, 0, 8552437], [0, 0, 0, 9524216]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5115802], [0, 0, 0, 5640345], [0, 0, 0, 6164887], [0, 0, 0, 6689430], [0, 0, 0, 7213972]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5922255], [0, 0, 0, 6459085], [0, 0, 0, 7430187], [0, 0, 0, 8401290], [0, 0, 0, 9372393]⟩) (.active ⟨[0, 0, 575602, 0], [0, 0, 808913, 0], [0, 0, 548058, 0], [0, 0, 167663, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 2307086], [0, 0, 0, 2548184], [0, 0, 0, 2789283], [0, 0, 0, 3030381], [0, 0, 0, 3271480]⟩) (.active ⟨[0, 0, 0, 785078], [0, 0, 0, 543979], [0, 0, 0, 302881], [0, 0, 0, 61782], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 42125404846180341⟩), (false, ⟨false, 40878912890392526⟩), (false, ⟨false, 40255666912498618⟩), (false, ⟨false, 40099855418025141⟩), (false, ⟨false, 40021949670788402⟩), (false, ⟨false, 39982996797170033⟩), (false, ⟨false, 39963520360360848⟩), (true, ⟨false, 31222582487717543⟩), (true, ⟨false, 28729598576141913⟩), (true, ⟨false, 27483106620354098⟩), (true, ⟨false, 27327295125880621⟩), (true, ⟨false, 27249389378643882⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 2458021], [0, 0, 0, 3194982], [0, 0, 0, 3990509], [0, 0, 0, 4786036], [0, 0, 0, 5581564]⟩) (.active ⟨[0, 0, 0, 634142], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 6, true⟩)))))

private theorem ok_b0_p45_64 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_64 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_65 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4224877], [0, 0, 0, 4532354], [0, 0, 0, 4839831], [0, 0, 0, 5147308], [0, 0, 0, 5454785]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [8], 5, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4203139], [0, 0, 0, 4510402], [0, 0, 0, 4817665], [0, 0, 0, 5124928], [0, 0, 0, 5432191]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_b0_p45_65 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_65 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_66 : SlimCountTreeJ := .split 3 t_b0_p45_64 t_b0_p45_65

private theorem ok_b0_p45_66 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_66 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_64 ok_b0_p45_65

private def t_b0_p45_67 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7661562], [0, 0, 0, 9037891], [0, 0, 0, 10414219], [0, 0, 0, 11790547], [0, 0, 0, 13166876]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7666315], [0, 0, 0, 9041684], [0, 0, 0, 10417054], [0, 0, 0, 11792423], [0, 0, 0, 13167793]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 5, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))))))

private theorem ok_b0_p45_67 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_67 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_68 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_b0_p45_68 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_68 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_69 : SlimCountTreeJ := .split 3 t_b0_p45_67 t_b0_p45_68

private theorem ok_b0_p45_69 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_69 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_67 ok_b0_p45_68

private def t_b0_p45_70 : SlimCountTreeJ := .split 2 t_b0_p45_66 t_b0_p45_69

private theorem ok_b0_p45_70 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_70 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_66 ok_b0_p45_69

private def t_b0_p45_71 : SlimCountTreeJ := .split 1 t_b0_p45_63 t_b0_p45_70

private theorem ok_b0_p45_71 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_71 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_63 ok_b0_p45_70

private def t_b0_p45_72 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_b0_p45_72 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_72 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_73 : SlimCountTreeJ := .split 3 t_b0_p45_71 t_b0_p45_72

private theorem ok_b0_p45_73 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_73 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_71 ok_b0_p45_72

private def t_b0_p45_74 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p45_74 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_74 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_75 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p45_75 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_75 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_76 : SlimCountTreeJ := .split 3 t_b0_p45_74 t_b0_p45_75

private theorem ok_b0_p45_76 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_76 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_74 ok_b0_p45_75

private def t_b0_p45_77 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p45_77 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_77 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_78 : SlimCountTreeJ := .split 2 t_b0_p45_76 t_b0_p45_77

private theorem ok_b0_p45_78 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_78 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_76 ok_b0_p45_77

private def t_b0_p45_79 : SlimCountTreeJ := .split 1 t_b0_p45_73 t_b0_p45_78

private theorem ok_b0_p45_79 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨27627, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_73 ok_b0_p45_78

private def t_b0_p45_80 : SlimCountTreeJ := .split 3 t_b0_p45_58 t_b0_p45_79

private theorem ok_b0_p45_80 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      spec_b0_p45.rootBoxShift t_b0_p45_80 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨27627, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨27627, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_58 ok_b0_p45_79

private def t_b0_p45_81 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p45_81 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_81 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_82 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 16183855], [0, 0, 0, 15136257], [0, 0, 0, 14088658], [0, 0, 0, 13041060], [0, 0, 0, 11993461]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40960128138343145⟩), (false, ⟨false, 38612803815247164⟩), (false, ⟨false, 38025972734473169⟩), (false, ⟨false, 37879264964279670⟩), (false, ⟨false, 37842588021731295⟩), (false, ⟨false, 37824249550457107⟩), (true, ⟨false, 30057305779880347⟩), (true, ⟨false, 25362657133688386⟩), (true, ⟨false, 25289303248591636⟩), (true, ⟨false, 25270964777317448⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))))))

private theorem ok_b0_p45_82 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_82 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_83 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p45_83 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_83 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_84 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_b0_p45_84 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_84 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_85 : SlimCountTreeJ := .split 3 t_b0_p45_83 t_b0_p45_84

private theorem ok_b0_p45_85 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_85 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_83 ok_b0_p45_84

private def t_b0_p45_86 : SlimCountTreeJ := .split 2 t_b0_p45_82 t_b0_p45_85

private theorem ok_b0_p45_86 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_86 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_82 ok_b0_p45_85

private def t_b0_p45_87 : SlimCountTreeJ := .split 1 t_b0_p45_81 t_b0_p45_86

private theorem ok_b0_p45_87 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_87 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_81 ok_b0_p45_86

private def t_b0_p45_88 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15534191], [0, 0, 0, 14125117], [0, 0, 0, 12716044], [0, 0, 0, 11306970], [0, 0, 0, 9897897]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p45_88 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_88 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_89 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16118288], [0, 0, 0, 14716956], [0, 0, 0, 13315625], [0, 0, 0, 11914294], [0, 0, 0, 10512962]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 945784], [0, 0, 0, 2115703], [0, 0, 0, 3285622]⟩) (.active ⟨[0, 0, 0, 4486217], [0, 0, 0, 3316298], [0, 0, 0, 2146379], [0, 0, 0, 976461], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)))

private theorem ok_b0_p45_89 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_89 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_90 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17912311], [0, 0, 0, 16941408], [0, 0, 0, 15970506], [0, 0, 0, 14999603], [0, 0, 0, 14028700]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11897878], [0, 0, 0, 10849739], [0, 0, 0, 9801601], [0, 0, 0, 8753463], [0, 0, 0, 7705325]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))))

private theorem ok_b0_p45_90 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_90 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_91 : SlimCountTreeJ := .split 2 t_b0_p45_89 t_b0_p45_90

private theorem ok_b0_p45_91 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_91 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_89 ok_b0_p45_90

private def t_b0_p45_92 : SlimCountTreeJ := .split 1 t_b0_p45_88 t_b0_p45_91

private theorem ok_b0_p45_92 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_92 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨27627, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 400000⟩, lamU := ⟨55254, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_88 ok_b0_p45_91

private def t_b0_p45_93 : SlimCountTreeJ := .split 3 t_b0_p45_87 t_b0_p45_92

private theorem ok_b0_p45_93 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_93 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_87 ok_b0_p45_92

private def t_b0_p45_94 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p45_94 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_94 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_95 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [], 0, true⟩))) .leafJointInward)

private theorem ok_b0_p45_95 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_95 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_96 : SlimCountTreeJ := .split 3 t_b0_p45_94 t_b0_p45_95

private theorem ok_b0_p45_96 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_96 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_94 ok_b0_p45_95

private def t_b0_p45_97 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p45_97 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_97 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_98 : SlimCountTreeJ := .split 2 t_b0_p45_96 t_b0_p45_97

private theorem ok_b0_p45_98 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_98 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_96 ok_b0_p45_97

private def t_b0_p45_99 : SlimCountTreeJ := .split 1 t_b0_p45_93 t_b0_p45_98

private theorem ok_b0_p45_99 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨27627, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_99 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨27627, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨27627, 200000⟩, lamU := ⟨55254, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_93 ok_b0_p45_98

private def t_b0_p45_100 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 35975309648295657⟩), (false, ⟨false, 33405644673417396⟩), (false, ⟨false, 32763228429697830⟩), (false, ⟨false, 32682926399232884⟩), (true, ⟨false, 35975309648295657⟩), (true, ⟨false, 33405644673417396⟩), (true, ⟨false, 32763228429697830⟩), (true, ⟨false, 32682926399232884⟩)], [], .fast⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward))

private theorem ok_b0_p45_100 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨27627, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ } t_b0_p45_100 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_101 : SlimCountTreeJ := .split 3 t_b0_p45_99 t_b0_p45_100

private theorem ok_b0_p45_101 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      spec_b0_p45.rootBoxShift t_b0_p45_101 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨27627, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨27627, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨107537, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_99 ok_b0_p45_100

private def t_b0_p45_102 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_102 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 7
      spec_b0_p45.rootBoxShift t_b0_p45_102 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_103 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_103 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 8
      spec_b0_p45.rootBoxShift t_b0_p45_103 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_104 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_104 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 9
      spec_b0_p45.rootBoxShift t_b0_p45_104 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_105 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_105 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 10
      spec_b0_p45.rootBoxShift t_b0_p45_105 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_106 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_106 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 11
      spec_b0_p45.rootBoxShift t_b0_p45_106 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_107 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_107 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 12
      spec_b0_p45.rootBoxShift t_b0_p45_107 = true := by
  prawitz_kernel_rfl

private def roots_b0_p45 : List SlimCountTreeJ :=
  [t_b0_p45_1, t_b0_p45_2, t_b0_p45_3, t_b0_p45_4, t_b0_p45_5, t_b0_p45_80, t_b0_p45_101, t_b0_p45_102, t_b0_p45_103, t_b0_p45_104, t_b0_p45_105, t_b0_p45_106, t_b0_p45_107]

private theorem roots_b0_p45_ok :
    checkJointCountForestFast spec_b0_p45 roots_b0_p45 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p45_eq rc0_b0_p45_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p45_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p45_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p45_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p45_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p45_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p45_80
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p45_101
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p45_102
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p45_103
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p45_104
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p45_105
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p45_106
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p45_107
    (by decide))))))))))))))

theorem b0_p45_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p45 P H) :
    Real.sqrt (spec_b0_p45.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p45.n H - gaussianCDF (H / Real.sqrt (spec_b0_p45.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p45_ok

end BerryEsseen.Data.Finite12To14.N12

end
