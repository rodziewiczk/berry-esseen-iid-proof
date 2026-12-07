module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p36 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨36, 100⟩, pU := ⟨37, 100⟩,
    lamMax := ⟨531711, 1000000⟩, d0 := ⟨86177, 500000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨12, 5⟩,
    outer0 := ⟨45351, 100000⟩, outer1 := ⟨118053, 200000⟩,
    hMinus := ⟨2009839, 1000000⟩, hPlus := ⟨14151, 8000⟩,
    dCap := ⟨1281557, 1000000⟩,
    bCharge := ⟨52181, 1000000⟩, gCharge := ⟨7132869, 1000000⟩, hCharge := ⟨144507, 62500⟩,
    gapA := ⟨84063, 200000⟩, gapB := ⟨14033, 15625⟩,
    quads := [
    { a := ⟨false, 128659, 125000⟩, fPlus := ⟨false, 493171, 1000000⟩, fMinus := ⟨false, 902763, 1000000⟩, qBudget := ⟨430927, 1000000⟩ },
    { a := ⟨false, 1080017, 1000000⟩, fPlus := ⟨false, 493171, 1000000⟩, fMinus := ⟨false, 902763, 1000000⟩, qBudget := ⟨7671, 15625⟩ },
    { a := ⟨false, 1029689, 1000000⟩, fPlus := ⟨false, 493097, 1000000⟩, fMinus := ⟨false, 903117, 1000000⟩, qBudget := ⟨431191, 1000000⟩ },
    { a := ⟨false, 216093, 200000⟩, fPlus := ⟨false, 493097, 1000000⟩, fMinus := ⟨false, 903117, 1000000⟩, qBudget := ⟨24561, 50000⟩ },
    { a := ⟨false, 6007, 6250⟩, fPlus := ⟨false, 491417, 1000000⟩, fMinus := ⟨false, 911167, 1000000⟩, qBudget := ⟨437197, 1000000⟩ },
    { a := ⟨false, 504511, 500000⟩, fPlus := ⟨false, 491417, 1000000⟩, fMinus := ⟨false, 911167, 1000000⟩, qBudget := ⟨497499, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 136127, 1000000⟩, ⟨false, 307221, 1000000⟩)),
    useAlloc := false }

private def sqN_bn_p36 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_bn_p36_eq :
    sqN_bn_p36 = sqrtCheckedF (DInterval.ofNat spec_bn_p36.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p36 : ProbSlabCache :=
  { n := 13, pL := ⟨36, 100⟩, pU := ⟨37, 100⟩,
    massTbl := [(⟨false, 2839401992360641⟩, ⟨false, 3484491437270411⟩), (⟨false, 21678608862309009⟩, ⟨false, 25480343635039878⟩), (⟨false, 76391288371946028⟩, ⟨false, 85996159768259598⟩), (⟨false, 164503991361809528⟩, ⟨false, 177367079522035546⟩), (⟨false, 241533638110593400⟩, ⟨false, 249422455577862710⟩), (⟨false, 252540236272584546⟩, ⟨false, 255335560288342677⟩), (⟨false, 189405177204438624⟩, ⟨false, 199945306469179128⟩), (⟨false, 106540412177495868⟩, ⟨false, 117428195862851016⟩), (⟨false, 44946736387380828⟩, ⟨false, 51724324368160587⟩), (⟨false, 14045855121056330⟩, ⟨false, 16876543224179925⟩), (⟨false, 3160317402237710⟩, ⟨false, 3964648249489928⟩), (⟨false, 484821419661462⟩, ⟨false, 635030239095798⟩), (⟨false, 45452008093245⟩, ⟨false, 62159044567581⟩), (⟨false, 1966673427112⟩, ⟨false, 2808161964592⟩)],
    cumHiTbl := [⟨false, 3484491437270411⟩, ⟨false, 28964835072310289⟩, ⟨false, 114960994840569887⟩, ⟨false, 292328074362605433⟩, ⟨false, 541750529940468143⟩, ⟨false, 794290766213053976⟩, ⟨false, 983695943417494316⟩, ⟨false, 1090236355594991900⟩, ⟨false, 1135183091982374015⟩, ⟨false, 1149228947103431060⟩, ⟨false, 1152389264505669056⟩, ⟨false, 1152874085925330596⟩, ⟨false, 1152919537933423867⟩, ⟨false, 1152921504606850980⟩],
    cdfMidTbl := [⟨⟨false, 3146720494113860⟩, ⟨false, 3146720494113862⟩⟩, ⟨⟨false, 26660403556429241⟩, ⟨false, 26660403556429256⟩⟩, ⟨⟨false, 107754838054808231⟩, ⟨false, 107754838054808324⟩⟩, ⟨⟨false, 278670404727244817⟩, ⟨false, 278670404727245196⟩⟩, ⟨⟨false, 524277419827399382⟩, ⟨false, 524277419827400476⟩⟩, ⟨⟨false, 778393654348347038⟩, ⟨false, 778393654348349419⟩⟩, ⟨⟨false, 973149403639991150⟩, ⟨false, 973149403639995247⟩⟩, ⟨⟨false, 1085095621736761922⟩, ⟨false, 1085095621736767735⟩⟩, ⟨⟨false, 1133355900798165617⟩, ⟨false, 1133355900798172717⟩⟩, ⟨⟨false, 1148767101023372832⟩, ⟨false, 1148767101023380647⟩⟩, ⟨⟨false, 1152310463594837834⟩, ⟨false, 1152310463594845935⟩⟩, ⟨⟨false, 1152865937040185564⟩, ⟨false, 1152865937040193821⟩⟩, ⟨⟨false, 1152919151687836989⟩, ⟨false, 1152919151687845259⟩⟩, ⟨⟨false, 1152921504606842775⟩, ⟨false, 1152921504606851047⟩⟩] }

private theorem rc0_bn_p36_eq :
    rc0_bn_p36 = buildProbSlabCache spec_bn_p36.n
      spec_bn_p36.rootBoxShift.pL spec_bn_p36.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p36_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_1 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 0
      spec_bn_p36.rootBoxShift t_bn_p36_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_2 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 1
      spec_bn_p36.rootBoxShift t_bn_p36_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_3 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 2
      spec_bn_p36.rootBoxShift t_bn_p36_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_4 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 3
      spec_bn_p36.rootBoxShift t_bn_p36_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_5 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p36_5 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_6 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p36_6 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨531711, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_6 = true := by
  prawitz_kernel_rfl

private def pc_bn_p36_7 : ProbSlabCache :=
  { n := 13, pL := ⟨72, 200⟩, pU := ⟨73, 200⟩,
    massTbl := [(⟨false, 3146720494113860⟩, ⟨false, 3484491437270411⟩), (⟨false, 23513683062315381⟩, ⟨false, 25480343635039878⟩), (⟨false, 81094434498378990⟩, ⟨false, 85996159768259598⟩), (⟨false, 170915566672436586⟩, ⟨false, 177367079522035546⟩), (⟨false, 245607015100154565⟩, ⟨false, 249422455577862710⟩), (⟨false, 252540236272584546⟩, ⟨false, 254116234520948943⟩), (⟨false, 189405177204438624⟩, ⟨false, 194755749291645828⟩), (⟨false, 106540412177495868⟩, ⟨false, 111946218096772488⟩), (⟨false, 44946736387380828⟩, ⟨false, 48260279061404982⟩), (⟨false, 14045855121056330⟩, ⟨false, 15411200225207930⟩), (⟨false, 3160317402237710⟩, ⟨false, 3543362571465288⟩), (⟨false, 484821419661462⟩, ⟨false, 555473445347886⟩), (⟨false, 45452008093245⟩, ⟨false, 53214647651438⟩), (⟨false, 1966673427112⟩, ⟨false, 2352919005788⟩)],
    cumHiTbl := [⟨false, 3484491437270411⟩, ⟨false, 28964835072310289⟩, ⟨false, 114960994840569887⟩, ⟨false, 292328074362605433⟩, ⟨false, 541750529940468143⟩, ⟨false, 794290766213053976⟩, ⟨false, 983695943417494316⟩, ⟨false, 1090236355594991900⟩, ⟨false, 1135183091982374015⟩, ⟨false, 1149228947103431060⟩, ⟨false, 1152389264505669056⟩, ⟨false, 1152874085925330596⟩, ⟨false, 1152919537933423867⟩, ⟨false, 1152921504606850980⟩],
    cdfMidTbl := [⟨⟨false, 3311632973961717⟩, ⟨false, 3311632973961719⟩⟩, ⟨⟨false, 27791743389325788⟩, ⟨false, 27791743389325803⟩⟩, ⟨⟨false, 111312120100567908⟩, ⟨false, 111312120100568001⟩⟩, ⟨⟨false, 285449376119432046⟩, ⟨false, 285449376119432425⟩⟩, ⟨⟨false, 532997436146248881⟩, ⟨false, 532997436146249975⟩⟩, ⟨⟨false, 786370156408990818⟩, ⟨false, 786370156408993199⟩⟩, ⟨⟨false, 978469735170283878⟩, ⟨false, 978469735170287975⟩⟩, ⟨⟨false, 1087702828975725198⟩, ⟨false, 1087702828975731011⟩⟩, ⟨⟨false, 1134287530745692416⟩, ⟨false, 1134287530745699516⟩⟩, ⟨⟨false, 1149003830869102301⟩, ⟨false, 1149003830869110116⟩⟩, ⟨⟨false, 1152351067759916975⟩, ⟨false, 1152351067759925362⟩⟩, ⟨⟨false, 1152870157972930997⟩, ⟨false, 1152870157972939462⟩⟩, ⟨⟨false, 1152919352797040168⟩, ⟨false, 1152919352797048646⟩⟩, ⟨⟨false, 1152921504606842831⟩, ⟨false, 1152921504606851311⟩⟩] }

private theorem pc_bn_p36_7_eq :
    pc_bn_p36_7 = buildProbSlabCache spec_bn_p36.n ⟨72, 200⟩ ⟨73, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p36_8 : ProbSlabCache :=
  { n := 13, pL := ⟨73, 200⟩, pU := ⟨74, 200⟩,
    massTbl := [(⟨false, 2839401992360641⟩, ⟨false, 3146720494113862⟩), (⟨false, 21678608862309009⟩, ⟨false, 23513683062315394⟩), (⟨false, 76391288371946028⟩, ⟨false, 81094434498379068⟩), (⟨false, 164503991361809528⟩, ⟨false, 170915566672436872⟩), (⟨false, 241533638110593400⟩, ⟨false, 245607015100155280⟩), (⟨false, 254116234520947656⟩, ⟨false, 255335560288342677⟩), (⟨false, 194755749291644112⟩, ⟨false, 199945306469179128⟩), (⟨false, 111946218096770772⟩, ⟨false, 117428195862851016⟩), (⟨false, 48260279061403695⟩, ⟨false, 51724324368160587⟩), (⟨false, 15411200225207215⟩, ⟨false, 16876543224179925⟩), (⟨false, 3543362571465002⟩, ⟨false, 3964648249489928⟩), (⟨false, 555473445347730⟩, ⟨false, 635030239095798⟩), (⟨false, 53214647651425⟩, ⟨false, 62159044567581⟩), (⟨false, 2352919005786⟩, ⟨false, 2808161964592⟩)],
    cumHiTbl := [⟨false, 3146720494113862⟩, ⟨false, 26660403556429256⟩, ⟨false, 107754838054808324⟩, ⟨false, 278670404727245196⟩, ⟨false, 524277419827400476⟩, ⟨false, 778393654348349419⟩, ⟨false, 973149403639995247⟩, ⟨false, 1085095621736767735⟩, ⟨false, 1133355900798172717⟩, ⟨false, 1148767101023380647⟩, ⟨false, 1152310463594845935⟩, ⟨false, 1152865937040193821⟩, ⟨false, 1152919151687845259⟩, ⟨false, 1152921504606851047⟩],
    cdfMidTbl := [⟨⟨false, 2989417880762308⟩, ⟨false, 2989417880762310⟩⟩, ⟨⟨false, 25569566379326614⟩, ⟨false, 25569566379326642⟩⟩, ⟨⟨false, 104287712528471740⟩, ⟨false, 104287712528471846⟩⟩, ⟨⟨false, 271991589107085258⟩, ⟨false, 271991589107085650⟩⟩, ⟨⟨false, 515593069908035673⟩, ⟨false, 515593069908036780⟩⟩, ⟨⟨false, 770363630461123824⟩, ⟨false, 770363630461126218⟩⟩, ⟨⟨false, 967735290020038236⟩, ⟨false, 967735290020042346⟩⟩, ⟨⟨false, 1082413685099723244⟩, ⟨false, 1082413685099729070⟩⟩, ⟨⟨false, 1132387175445711882⟩, ⟨false, 1132387175445718995⟩⟩, ⟨⟨false, 1148518275755023012⟩, ⟨false, 1148518275755030840⟩⟩, ⟨⟨false, 1152267321992918256⟩, ⟨false, 1152267321992926370⟩⟩, ⟨⟨false, 1152861403700037078⟩, ⟨false, 1152861403700045348⟩⟩, ⟨⟨false, 1152918933351516950⟩, ⟨false, 1152918933351525246⟩⟩, ⟨⟨false, 1152921504606843050⟩, ⟨false, 1152921504606851347⟩⟩] }

private theorem pc_bn_p36_8_eq :
    pc_bn_p36_8 = buildProbSlabCache spec_bn_p36.n ⟨73, 200⟩ ⟨74, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p36_9 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 138998061269808843⟩), (false, ⟨false, 127414889497324772⟩), (false, ⟨false, 125966993025764263⟩), (true, ⟨false, 149032671248506083⟩), (true, ⟨false, 136613281977797242⟩), (true, ⟨false, 130403587342442822⟩), (true, ⟨false, 127298740024765612⟩), (true, ⟨false, 126522528195346309⟩), (true, ⟨false, 126134422280636658⟩), (true, ⟨false, 125940369323281832⟩)], [(false, ⟨false, 125936239365357582⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 5301068], [0, 0, 0, 4991533], [0, 0, 0, 4681997], [0, 0, 0, 4372461], [0, 0, 0, 4062926]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6402353], [0, 0, 0, 5982260], [0, 0, 0, 5562167], [0, 0, 0, 5142075], [0, 0, 0, 4721982]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 138514840150151633⟩), (false, ⟨false, 132743388477228648⟩), (false, ⟨false, 129857662640767155⟩), (false, ⟨false, 128414799722536409⟩), (false, ⟨false, 127693368263421036⟩), (false, ⟨false, 127332652533863349⟩), (false, ⟨false, 127242473601473927⟩), (true, ⟨false, 144375402606990136⟩), (true, ⟨false, 132344119056407624⟩), (true, ⟨false, 129336298168761996⟩), (true, ⟨false, 127832387724939182⟩), (true, ⟨false, 127456410113983478⟩), (true, ⟨false, 127268421308505626⟩), (true, ⟨false, 127221424107136163⟩)], [(false, ⟨false, 127211408544442317⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 12796322], [0, 0, 0, 11588666], [0, 0, 0, 10381009], [0, 0, 0, 9173353], [0, 0, 0, 7965696]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11610489], [0, 0, 0, 10420537], [0, 0, 0, 9230584], [0, 0, 0, 8040632], [0, 0, 0, 6850680]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩)))))

private theorem ok_bn_p36_9 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨531711, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_10 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 144230119753039359⟩), (false, ⟨false, 132210943106952745⟩), (false, ⟨false, 130708546026191918⟩), (false, ⟨false, 130332946756001711⟩), (false, ⟨false, 130239046938454159⟩), (true, ⟨false, 144375402606990136⟩), (true, ⟨false, 132344119056407624⟩), (true, ⟨false, 130840208612584810⟩), (true, ⟨false, 130464231001629106⟩), (true, ⟨false, 130276242196151254⟩)], [(true, ⟨false, 130244436472958834⟩)], (.coupledZero 11)⟩, [], [8], 4, true⟩))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 144711217676112718⟩), (false, ⟨false, 132651949536436658⟩), (false, ⟨false, 129637132501517643⟩), (false, ⟨false, 129260280372152766⟩), (false, ⟨false, 129071854307470327⟩), (false, ⟨false, 128977641275129108⟩), (true, ⟨false, 149032671248506083⟩), (true, ⟨false, 136613281977797242⟩), (true, ⟨false, 130403587342442822⟩), (true, ⟨false, 129627375513023519⟩), (true, ⟨false, 129239269598313868⟩), (true, ⟨false, 129045216640959042⟩), (true, ⟨false, 128996703401620335⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 12374923], [0, 0, 0, 11220573], [0, 0, 0, 10066224], [0, 0, 0, 8911874], [0, 0, 0, 7757524]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 4, true⟩))))

private theorem ok_bn_p36_10 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨531711, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_10 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_11 : SlimCountTreeJ := .split 0 t_bn_p36_9 t_bn_p36_10

private theorem ok_bn_p36_11 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨531711, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_11 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨531711, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨531711, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_9 ok_bn_p36_10

private def t_bn_p36_12 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p36_12 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨531711, 16000000⟩, lamU := ⟨1063422, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_12 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_13 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8379296], [0, 0, 0, 7526610], [0, 0, 0, 6673924], [0, 0, 0, 5821238], [0, 0, 0, 4968552]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 135060865323958241⟩), (false, ⟨false, 132247097296375777⟩), (false, ⟨false, 130840213282584545⟩), (false, ⟨false, 130136771275688929⟩), (false, ⟨false, 129785050272241121⟩), (true, ⟨false, 135060865323958241⟩), (true, ⟨false, 132247097296375777⟩), (true, ⟨false, 130840213282584545⟩), (true, ⟨false, 130136771275688929⟩), (true, ⟨false, 129785050272241121⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 9091066], [0, 0, 0, 8238379], [0, 0, 0, 7385693], [0, 0, 0, 6533007], [0, 0, 0, 5680321]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 173652], [0, 0, 0, 1254421], [0, 0, 0, 2335190], [0, 0, 0, 3415959], [0, 0, 0, 4496729]⟩) (.active ⟨[0, 0, 0, 3380096], [0, 0, 0, 2299327], [0, 0, 0, 1218557], [0, 0, 0, 137788], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))))

private theorem ok_bn_p36_13 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨531711, 16000000⟩, lamU := ⟨1063422, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_14 : SlimCountTreeJ := .split 3 t_bn_p36_12 t_bn_p36_13

private theorem ok_bn_p36_14 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨531711, 16000000⟩, lamU := ⟨1063422, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨531711, 16000000⟩, lamU := ⟨1063422, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨531711, 16000000⟩, lamU := ⟨1063422, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_12 ok_bn_p36_13

private def t_bn_p36_15 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 135060865323958241⟩), (false, ⟨false, 133653981310167009⟩), (false, ⟨false, 132950539303271393⟩), (false, ⟨false, 132862609052409441⟩), (false, ⟨false, 132818643926978465⟩), (true, ⟨false, 135060865323958241⟩), (true, ⟨false, 133653981310167009⟩), (true, ⟨false, 132950539303271393⟩), (true, ⟨false, 132862609052409441⟩), (true, ⟨false, 132818643926978465⟩)], [], (.coupledZero 12)⟩, [], [6], 4, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩))))

private theorem ok_bn_p36_15 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨531711, 16000000⟩, lamU := ⟨1063422, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_16 : SlimCountTreeJ := .split 0 t_bn_p36_14 t_bn_p36_15

private theorem ok_bn_p36_16 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 16000000⟩, lamU := ⟨1063422, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_16 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨531711, 16000000⟩, lamU := ⟨1063422, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨531711, 16000000⟩, lamU := ⟨1063422, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_14 ok_bn_p36_15

private def t_bn_p36_17 : SlimCountTreeJ := .split 1 t_bn_p36_11 t_bn_p36_16

private theorem ok_bn_p36_17 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨531711, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨531711, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 16000000⟩, lamU := ⟨1063422, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_11 ok_bn_p36_16

private def t_bn_p36_18 : SlimCountTreeJ := .split 3 t_bn_p36_6 t_bn_p36_17

private theorem ok_bn_p36_18 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨531711, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨531711, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨531711, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_6 ok_bn_p36_17

private def t_bn_p36_19 : SlimCountTreeJ :=
  (.split 3 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15433860], [0, 0, 0, 14581174], [0, 0, 0, 13728488], [0, 0, 0, 12875802], [0, 0, 0, 12023116]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15263742], [0, 0, 0, 14423556], [0, 0, 0, 13583370], [0, 0, 0, 12743185], [0, 0, 0, 11902999]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)) .leafJointInward))))

private theorem ok_bn_p36_19 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_19 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_20 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))

private theorem ok_bn_p36_20 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_21 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p36_21 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_22 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p36_22 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_22 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_23 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p36_23 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_24 : SlimCountTreeJ := .split 3 t_bn_p36_22 t_bn_p36_23

private theorem ok_bn_p36_24 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_22 ok_bn_p36_23

private def t_bn_p36_25 : SlimCountTreeJ := .split 3 t_bn_p36_21 t_bn_p36_24

private theorem ok_bn_p36_25 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_21 ok_bn_p36_24

private def t_bn_p36_26 : SlimCountTreeJ := .split 3 t_bn_p36_20 t_bn_p36_25

private theorem ok_bn_p36_26 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_20 ok_bn_p36_25

private def t_bn_p36_27 : SlimCountTreeJ := .split 0 t_bn_p36_19 t_bn_p36_26

private theorem ok_bn_p36_27 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_27 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_19 ok_bn_p36_26

private def t_bn_p36_28 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 125162829227782937⟩), (false, ⟨false, 116090516734925205⟩), (false, ⟨false, 111554360488496339⟩), (false, ⟨false, 110420321426889122⟩), (false, ⟨false, 109853301896085514⟩), (false, ⟨false, 109711547013384612⟩), (false, ⟨false, 109640669572034161⟩), (true, ⟨false, 108867749914292781⟩), (true, ⟨false, 90723124928577317⟩), (true, ⟨false, 86186968682148451⟩), (true, ⟨false, 83918890558934018⟩), (true, ⟨false, 83635380793532213⟩), (true, ⟨false, 83599942072856987⟩)], [], (.coupledZero 12)⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 125192243911901281⟩), (false, ⟨false, 116127285090073135⟩), (false, ⟨false, 111594805679159062⟩), (false, ⟨false, 111028245752794802⟩), (false, ⟨false, 110744965789612672⟩), (false, ⟨false, 110603325808021607⟩), (false, ⟨false, 110567915812623841⟩), (true, ⟨false, 108779505861937750⟩), (true, ⟨false, 90649588218281458⟩), (true, ⟨false, 86117108807367385⟩), (true, ⟨false, 84983988954638866⟩), (true, ⟨false, 84417429028274607⟩), (true, ⟨false, 84382019032876840⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19752196], [0, 0, 0, 18912011], [0, 0, 0, 18071825], [0, 0, 0, 17231639], [0, 0, 0, 16391454]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 3 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 121195373809404719⟩), (false, ⟨false, 112683620342457748⟩), (false, ⟨false, 108427743608984262⟩), (false, ⟨false, 107895759017300076⟩), (false, ⟨false, 107629766721457983⟩), (false, ⟨false, 107563268647497459⟩), (false, ⟨false, 107530019610517197⟩), (true, ⟨false, 102141041603363648⟩), (true, ⟨false, 85117534669469706⟩), (true, ⟨false, 80861657935996220⟩), (true, ⟨false, 78733719569259477⟩), (true, ⟨false, 78201734977575291⟩), (true, ⟨false, 77935742681733198⟩), (true, ⟨false, 77869244607772675⟩), (true, ⟨false, 77835995570792413⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 13206482], [0, 0, 0, 12901484], [0, 0, 0, 12596486], [0, 0, 0, 12291488], [0, 0, 0, 11986490]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 125152174596409324⟩), (false, ⟨false, 116077198445708189⟩), (false, ⟨false, 111539710370357621⟩), (false, ⟨false, 111256117365648210⟩), (true, ⟨false, 108899713808413620⟩), (true, ⟨false, 90749761507011350⟩), (true, ⟨false, 86212273431660782⟩), (true, ⟨false, 85645087422241961⟩), (true, ⟨false, 85361494417532550⟩), (true, ⟨false, 85219697915177845⟩), (true, ⟨false, 85148799664000492⟩)], [(false, ⟨false, 111232923113554056⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 16439004], [0, 0, 0, 15595921], [0, 0, 0, 14752839], [0, 0, 0, 13909756], [0, 0, 0, 13066673]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 121195373809404719⟩), (false, ⟨false, 112683620342457748⟩), (false, ⟨false, 108427743608984262⟩), (false, ⟨false, 107895759017300076⟩), (false, ⟨false, 107629766721457983⟩), (false, ⟨false, 107563268647497459⟩), (false, ⟨false, 107530019610517197⟩), (true, ⟨false, 102141041603363648⟩), (true, ⟨false, 85117534669469706⟩), (true, ⟨false, 80861657935996220⟩), (true, ⟨false, 78733719569259477⟩), (true, ⟨false, 78201734977575291⟩), (true, ⟨false, 77935742681733198⟩), (true, ⟨false, 77869244607772675⟩), (true, ⟨false, 77835995570792413⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16509748], [0, 0, 0, 15669563], [0, 0, 0, 14829377], [0, 0, 0, 13989191], [0, 0, 0, 13149006]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩)))))

private theorem ok_bn_p36_28 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_29 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_29 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_29 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_30 : SlimCountTreeJ := .split 2 t_bn_p36_28 t_bn_p36_29

private theorem ok_bn_p36_30 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_28 ok_bn_p36_29

private def t_bn_p36_31 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 121218052999690414⟩), (false, ⟨false, 112711969330314867⟩), (false, ⟨false, 110585448412970980⟩), (false, ⟨false, 110053818183635008⟩), (false, ⟨false, 109987364404968011⟩), (false, ⟨false, 109954137515634513⟩), (true, ⟨false, 102073004032506561⟩), (true, ⟨false, 85060836693755467⟩), (true, ⟨false, 80807794859067693⟩), (true, ⟨false, 80276164629731721⟩), (true, ⟨false, 80010349515063735⟩)], [(false, ⟨false, 109931967328000613⟩)], (.coupledZero 13)⟩, [], [4, 6], 6, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 121218052999690414⟩), (false, ⟨false, 112711969330314867⟩), (false, ⟨false, 110585448412970980⟩), (false, ⟨false, 110053818183635008⟩), (false, ⟨false, 109987364404968011⟩), (false, ⟨false, 109954137515634513⟩), (true, ⟨false, 102073004032506561⟩), (true, ⟨false, 85060836693755467⟩), (true, ⟨false, 80807794859067693⟩), (true, ⟨false, 80276164629731721⟩), (true, ⟨false, 80010349515063735⟩)], [(false, ⟨false, 109931967328000613⟩)], (.coupledZero 13)⟩, [], [4], 5, true⟩))))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 121230098562072597⟩), (false, ⟨false, 112727026283292596⟩), (false, ⟨false, 108475490143902595⟩), (false, ⟨false, 108409059891724626⟩), (true, ⟨false, 102036867345360013⟩), (true, ⟨false, 85030722787800011⟩), (true, ⟨false, 80779186648410010⟩), (true, ⟨false, 78653418578715010⟩), (true, ⟨false, 78586988326537041⟩), (true, ⟨false, 78553773200448056⟩)], [(false, ⟨false, 108387278683552015⟩)], (.coupledZero 12)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p36_31 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_31 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_32 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_32 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_32 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_33 : SlimCountTreeJ := .split 2 t_bn_p36_31 t_bn_p36_32

private theorem ok_bn_p36_33 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_33 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_31 ok_bn_p36_32

private def t_bn_p36_34 : SlimCountTreeJ := .split 0 t_bn_p36_30 t_bn_p36_33

private theorem ok_bn_p36_34 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_34 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_30 ok_bn_p36_33

private def t_bn_p36_35 : SlimCountTreeJ := .split 1 t_bn_p36_27 t_bn_p36_34

private theorem ok_bn_p36_35 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_27 ok_bn_p36_34

private def t_bn_p36_36 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 5, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_36 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_36 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_37 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_37 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_38 : SlimCountTreeJ := .split 3 t_bn_p36_36 t_bn_p36_37

private theorem ok_bn_p36_38 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_36 ok_bn_p36_37

private def t_bn_p36_39 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16843890], [0, 0, 0, 15671711], [0, 0, 0, 14499532], [0, 0, 0, 13327352], [0, 0, 0, 12155173]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p36_39 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_40 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_40 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_41 : SlimCountTreeJ := .split 3 t_bn_p36_39 t_bn_p36_40

private theorem ok_bn_p36_41 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_39 ok_bn_p36_40

private def t_bn_p36_42 : SlimCountTreeJ := .split 0 t_bn_p36_38 t_bn_p36_41

private theorem ok_bn_p36_42 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_42 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_38 ok_bn_p36_41

private def t_bn_p36_43 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 121148991439358113⟩), (false, ⟨false, 112625642379899490⟩), (false, ⟨false, 108363967850170179⟩), (false, ⟨false, 108297379185643158⟩), (false, ⟨false, 108264084853379648⟩), (true, ⟨false, 102280188713503467⟩), (true, ⟨false, 85233490594586222⟩), (true, ⟨false, 80971816064856911⟩), (true, ⟨false, 78840978799992255⟩), (true, ⟨false, 78707801470938214⟩), (true, ⟨false, 78641212806411193⟩)], [(false, ⟨false, 108242259833328982⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 13184926], [0, 0, 0, 12341843], [0, 0, 0, 11498760], [0, 0, 0, 10655677], [0, 0, 0, 9812594]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8991739], [0, 0, 0, 8148656], [0, 0, 0, 7305573], [0, 0, 0, 6462491], [0, 0, 0, 5619408]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6633776], [0, 0, 0, 6021677], [0, 0, 0, 5409578], [0, 0, 0, 4797478], [0, 0, 0, 4185379]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)))) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 677356]⟩) (.active ⟨[0, 0, 0, 7012882], [0, 0, 0, 5943736], [0, 0, 0, 4874589], [0, 0, 0, 3805443], [0, 0, 0, 2736297]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 778558], [0, 0, 0, 2292787], [0, 0, 0, 3807015], [0, 0, 0, 5321243], [0, 0, 0, 6835472]⟩) (.active ⟨[0, 0, 0, 2662170], [0, 0, 0, 1147941], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 491778], [0, 0, 0, 1268005], [0, 0, 0, 2044232], [0, 0, 0, 2820458], [0, 0, 0, 3596685]⟩) (.active ⟨[0, 0, 0, 2921876], [0, 0, 0, 2145649], [0, 0, 0, 1369422], [0, 0, 0, 593195], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) .leafJointInward))

private theorem ok_bn_p36_43 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_43 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_44 : SlimCountTreeJ := .split 1 t_bn_p36_42 t_bn_p36_43

private theorem ok_bn_p36_44 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_42 ok_bn_p36_43

private def t_bn_p36_45 : SlimCountTreeJ := .split 3 t_bn_p36_35 t_bn_p36_44

private theorem ok_bn_p36_45 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_35 ok_bn_p36_44

private def t_bn_p36_46 : SlimCountTreeJ := .split 1 t_bn_p36_18 t_bn_p36_45

private theorem ok_bn_p36_46 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨531711, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_18 ok_bn_p36_45

private def t_bn_p36_47 : SlimCountTreeJ := .split 3 t_bn_p36_5 t_bn_p36_46

private theorem ok_bn_p36_47 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_5 ok_bn_p36_46

private def t_bn_p36_48 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_48 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_48 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_49 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 4 (.split 2 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))) .leafJointInward))

private theorem ok_bn_p36_49 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_50 : SlimCountTreeJ :=
  (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_50 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_50 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_51 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 4 (.split 2 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) .leafJointInward) (.split 1 (.split 4 (.split 2 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) .leafJointInward))

private theorem ok_bn_p36_51 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_51 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_52 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_52 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_52 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_53 : SlimCountTreeJ := .split 0 t_bn_p36_51 t_bn_p36_52

private theorem ok_bn_p36_53 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_53 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_51 ok_bn_p36_52

private def t_bn_p36_54 : SlimCountTreeJ := .split 1 t_bn_p36_50 t_bn_p36_53

private theorem ok_bn_p36_54 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_54 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_50 ok_bn_p36_53

private def t_bn_p36_55 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_55 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_55 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_56 : SlimCountTreeJ :=
  (.split 1 (.split 4 (.split 2 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_56 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨26, 128⟩, uShiftU := ⟨27, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_57 : SlimCountTreeJ :=
  (.split 1 (.split 4 (.split 2 (.split 0 .leafJointInward (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_57 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨27, 128⟩, uShiftU := ⟨28, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_57 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_58 : SlimCountTreeJ := .split 3 t_bn_p36_56 t_bn_p36_57

private theorem ok_bn_p36_58 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_58 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨26, 128⟩, uShiftU := ⟨27, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨27, 128⟩, uShiftU := ⟨28, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_56 ok_bn_p36_57

private def t_bn_p36_59 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_59 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_59 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_60 : SlimCountTreeJ := .split 0 t_bn_p36_58 t_bn_p36_59

private theorem ok_bn_p36_60 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_60 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_58 ok_bn_p36_59

private def t_bn_p36_61 : SlimCountTreeJ := .split 1 t_bn_p36_55 t_bn_p36_60

private theorem ok_bn_p36_61 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_55 ok_bn_p36_60

private def t_bn_p36_62 : SlimCountTreeJ := .split 3 t_bn_p36_54 t_bn_p36_61

private theorem ok_bn_p36_62 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_62 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨12, 64⟩, uShiftU := ⟨13, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨13, 64⟩, uShiftU := ⟨14, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_54 ok_bn_p36_61

private def t_bn_p36_63 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_63 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_63 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_64 : SlimCountTreeJ := .split 1 t_bn_p36_62 t_bn_p36_63

private theorem ok_bn_p36_64 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_64 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_62 ok_bn_p36_63

private def t_bn_p36_65 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 4 (.split 2 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 102072047010669615⟩), (false, ⟨false, 101987149182289447⟩), (false, ⟨false, 101965924725194405⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 2716730508165364⟩), (true, ⟨false, 2377139194644693⟩), (true, ⟨false, 2207343537884358⟩), (true, ⟨false, 2186119080789316⟩)], [(false, ⟨false, 101960825881009463⟩), (false, ⟨false, 101958276458916992⟩), (false, ⟨false, 101957001747870756⟩)], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p36_65 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨28, 128⟩, uShiftU := ⟨29, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_65 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_66 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 4 (.split 2 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 102072047010669615⟩), (false, ⟨false, 101987149182289447⟩), (false, ⟨false, 101965924725194405⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 2716730508165364⟩), (true, ⟨false, 2377139194644693⟩), (true, ⟨false, 2207343537884358⟩), (true, ⟨false, 2186119080789316⟩)], [(false, ⟨false, 101960825881009463⟩), (false, ⟨false, 101958276458916992⟩), (false, ⟨false, 101957001747870756⟩)], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p36_66 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_66 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_67 : SlimCountTreeJ := .split 3 t_bn_p36_65 t_bn_p36_66

private theorem ok_bn_p36_67 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_67 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨28, 128⟩, uShiftU := ⟨29, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_65 ok_bn_p36_66

private def t_bn_p36_68 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_68 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_68 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_69 : SlimCountTreeJ := .split 0 t_bn_p36_67 t_bn_p36_68

private theorem ok_bn_p36_69 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_69 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_67 ok_bn_p36_68

private def t_bn_p36_70 : SlimCountTreeJ :=
  (.split 2 (.split 0 .leafJointInward (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p36_70 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨28, 128⟩, uShiftU := ⟨29, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_70 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_71 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p36_71 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨28, 128⟩, uShiftU := ⟨29, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_71 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_72 : SlimCountTreeJ := .split 4 t_bn_p36_70 t_bn_p36_71

private theorem ok_bn_p36_72 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨28, 128⟩, uShiftU := ⟨29, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨28, 128⟩, uShiftU := ⟨29, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨28, 128⟩, uShiftU := ⟨29, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_70 ok_bn_p36_71

private def t_bn_p36_73 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_73 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨28, 128⟩, uShiftU := ⟨29, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_73 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_74 : SlimCountTreeJ := .split 1 t_bn_p36_72 t_bn_p36_73

private theorem ok_bn_p36_74 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨28, 128⟩, uShiftU := ⟨29, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨28, 128⟩, uShiftU := ⟨29, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨28, 128⟩, uShiftU := ⟨29, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_72 ok_bn_p36_73

private def t_bn_p36_75 : SlimCountTreeJ :=
  (.split 2 (.split 0 .leafJointInward (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p36_75 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_75 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_76 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p36_76 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_76 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_77 : SlimCountTreeJ := .split 4 t_bn_p36_75 t_bn_p36_76

private theorem ok_bn_p36_77 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_77 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_75 ok_bn_p36_76

private def t_bn_p36_78 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_78 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_78 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_79 : SlimCountTreeJ := .split 1 t_bn_p36_77 t_bn_p36_78

private theorem ok_bn_p36_79 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_77 ok_bn_p36_78

private def t_bn_p36_80 : SlimCountTreeJ := .split 3 t_bn_p36_74 t_bn_p36_79

private theorem ok_bn_p36_80 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_80 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨28, 128⟩, uShiftU := ⟨29, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨29, 128⟩, uShiftU := ⟨30, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_74 ok_bn_p36_79

private def t_bn_p36_81 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_81 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_81 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_82 : SlimCountTreeJ := .split 0 t_bn_p36_80 t_bn_p36_81

private theorem ok_bn_p36_82 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_82 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_80 ok_bn_p36_81

private def t_bn_p36_83 : SlimCountTreeJ := .split 1 t_bn_p36_69 t_bn_p36_82

private theorem ok_bn_p36_83 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_83 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_69 ok_bn_p36_82

private def t_bn_p36_84 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_84 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_84 = true := by
  prawitz_kernel_rfl

private def pc_bn_p36_85 : ProbSlabCache :=
  { n := 13, pL := ⟨144, 400⟩, pU := ⟨145, 400⟩,
    massTbl := [(⟨false, 3311632973961717⟩, ⟨false, 3484491437270411⟩), (⟨false, 24480110415364071⟩, ⟨false, 25480343635039878⟩), (⟨false, 83520376711242120⟩, ⟨false, 85996159768259598⟩), (⟨false, 174137256018864138⟩, ⟨false, 177367079522035546⟩), (⟨false, 247548060026816835⟩, ⟨false, 249422455577862710⟩), (⟨false, 252540236272584546⟩, ⟨false, 253372720262743224⟩), (⟨false, 189405177204438624⟩, ⟨false, 192099578761294776⟩), (⟨false, 106540412177495868⟩, ⟨false, 109233093805443036⟩), (⟨false, 44946736387380828⟩, ⟨false, 46584701769968505⟩), (⟨false, 14045855121056330⟩, ⟨false, 14716300123410600⟩), (⟨false, 3160317402237710⟩, ⟨false, 3347236890815246⟩), (⟨false, 484821419661462⟩, ⟨false, 519090213014100⟩), (⟨false, 45452008093245⟩, ⟨false, 49194824109184⟩), (⟨false, 1966673427112⟩, ⟨false, 2151809802665⟩)],
    cumHiTbl := [⟨false, 3484491437270411⟩, ⟨false, 28964835072310289⟩, ⟨false, 114960994840569887⟩, ⟨false, 292328074362605433⟩, ⟨false, 541750529940468143⟩, ⟨false, 794290766213053976⟩, ⟨false, 983695943417494316⟩, ⟨false, 1090236355594991900⟩, ⟨false, 1135183091982374015⟩, ⟨false, 1149228947103431060⟩, ⟨false, 1152389264505669056⟩, ⟨false, 1152874085925330596⟩, ⟨false, 1152919537933423867⟩, ⟨false, 1152921504606850980⟩],
    cdfMidTbl := [⟨⟨false, 3397047430850850⟩, ⟨false, 3397047430850852⟩⟩, ⟨⟨false, 28372991066284589⟩, ⟨false, 28372991066284604⟩⟩, ⟨⟨false, 113125018979869907⟩, ⟨false, 113125018979870000⟩⟩, ⟨⟨false, 288876288867206765⟩, ⟨false, 288876288867207430⟩⟩, ⟨⟨false, 537370011946660760⟩, ⟨false, 537370011946662140⟩⟩, ⟨⟨false, 790337594619717011⟩, ⟨false, 790337594619719678⟩⟩, ⟨⟨false, 981094623693462431⟩, ⟨false, 981094623693466814⟩⟩, ⟨⟨false, 1088978736026754011⟩, ⟨false, 1088978736026760110⟩⟩, ⟨⟨false, 1134739756277715026⟩, ⟨false, 1134739756277722412⟩⟩, ⟨⟨false, 1149117811129343351⟩, ⟨false, 1149117811129351452⟩⟩, ⟨⟨false, 1152370459154486439⟩, ⟨false, 1152370459154495112⟩⟩, ⟨⟨false, 1152872157399958629⟩, ⟨false, 1152872157399967380⟩⟩, ⟨⟨false, 1152919447286762750⟩, ⟨false, 1152919447286771527⟩⟩, ⟨⟨false, 1152921504606841990⟩, ⟨false, 1152921504606850768⟩⟩] }

private theorem pc_bn_p36_85_eq :
    pc_bn_p36_85 = buildProbSlabCache spec_bn_p36.n ⟨144, 400⟩ ⟨145, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p36_86 : ProbSlabCache :=
  { n := 13, pL := ⟨145, 400⟩, pU := ⟨146, 400⟩,
    massTbl := [(⟨false, 3146720494113860⟩, ⟨false, 3311632973961719⟩), (⟨false, 23513683062315381⟩, ⟨false, 24480110415364084⟩), (⟨false, 81094434498378990⟩, ⟨false, 83520376711242198⟩), (⟨false, 170915566672436586⟩, ⟨false, 174137256018864424⟩), (⟨false, 245607015100154565⟩, ⟨false, 247548060026817550⟩), (⟨false, 253372720262741937⟩, ⟨false, 254116234520948943⟩), (⟨false, 192099578761293060⟩, ⟨false, 194755749291645828⟩), (⟨false, 109233093805441320⟩, ⟨false, 111946218096772488⟩), (⟨false, 46584701769967218⟩, ⟨false, 48260279061404982⟩), (⟨false, 14716300123409885⟩, ⟨false, 15411200225207930⟩), (⟨false, 3347236890814674⟩, ⟨false, 3543362571465288⟩), (⟨false, 519090213014022⟩, ⟨false, 555473445347886⟩), (⟨false, 49194824109171⟩, ⟨false, 53214647651438⟩), (⟨false, 2151809802663⟩, ⟨false, 2352919005788⟩)],
    cumHiTbl := [⟨false, 3311632973961719⟩, ⟨false, 27791743389325803⟩, ⟨false, 111312120100568001⟩, ⟨false, 285449376119432425⟩, ⟨false, 532997436146249975⟩, ⟨false, 786370156408993199⟩, ⟨false, 978469735170287975⟩, ⟨false, 1087702828975731011⟩, ⟨false, 1134287530745699516⟩, ⟨false, 1149003830869110116⟩, ⟨false, 1152351067759925362⟩, ⟨false, 1152870157972939462⟩, ⟨false, 1152919352797048646⟩, ⟨false, 1152921504606851311⟩],
    cdfMidTbl := [⟨⟨false, 3228204802928351⟩, ⟨false, 3228204802928353⟩⟩, ⟨⟨false, 27220933230193481⟩, ⟨false, 27220933230193496⟩⟩, ⟨⟨false, 109522119544544927⟩, ⟨false, 109522119544545098⟩⟩, ⟨⟨false, 282047396160287549⟩, ⟨false, 282047396160288006⟩⟩, ⟨⟨false, 528633130419526924⟩, ⟨false, 528633130419528096⟩⟩, ⟨⟨false, 782388744574711780⟩, ⟨false, 782388744574714239⟩⟩, ⟨⟨false, 975821314893398908⟩, ⟨false, 975821314893403083⟩⟩, ⟨⟨false, 1086408501460663744⟩, ⟨false, 1086408501460669635⟩⟩, ⟨⟨false, 1133826288235330195⟩, ⟨false, 1133826288235337373⟩⟩, ⟨⟨false, 1148886947427021880⟩, ⟨false, 1148886947427029773⟩⟩, ⟨⟨false, 1152331074597774148⟩, ⟨false, 1152331074597782327⟩⟩, ⟨⟨false, 1152868085317557400⟩, ⟨false, 1152868085317565735⟩⟩, ⟨⟨false, 1152919254315414936⟩, ⟨false, 1152919254315423297⟩⟩, ⟨⟨false, 1152921504606842553⟩, ⟨false, 1152921504606850915⟩⟩] }

private theorem pc_bn_p36_86_eq :
    pc_bn_p36_86 = buildProbSlabCache spec_bn_p36.n ⟨145, 400⟩ ⟨146, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p36_87 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p36_87 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_85 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_87 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_88 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 6, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 10882567], [0, 0, 0, 10854223], [0, 0, 0, 10825878], [0, 0, 0, 10797534], [0, 0, 0, 10769189]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p36_88 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_88 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_89 : SlimCountTreeJ := .split 0 t_bn_p36_87 t_bn_p36_88

private theorem ok_bn_p36_89 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_89 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_85_eq pc_bn_p36_86_eq ok_bn_p36_87 ok_bn_p36_88

private def t_bn_p36_90 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_90 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_90 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_91 : SlimCountTreeJ := .split 2 t_bn_p36_89 t_bn_p36_90

private theorem ok_bn_p36_91 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_91 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_89 ok_bn_p36_90

private def t_bn_p36_92 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 102072047010669615⟩), (false, ⟨false, 101987149182289447⟩), (false, ⟨false, 101965924725194405⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 2716730508165364⟩), (true, ⟨false, 2377139194644693⟩), (true, ⟨false, 2207343537884358⟩), (true, ⟨false, 2186119080789316⟩)], [(false, ⟨false, 101960825881009463⟩), (false, ⟨false, 101958276458916992⟩), (false, ⟨false, 101957001747870756⟩)], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p36_92 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_92 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_93 : SlimCountTreeJ := .split 4 t_bn_p36_91 t_bn_p36_92

private theorem ok_bn_p36_93 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_93 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_91 ok_bn_p36_92

private def t_bn_p36_94 : SlimCountTreeJ := .split 1 t_bn_p36_84 t_bn_p36_93

private theorem ok_bn_p36_94 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_94 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_84 ok_bn_p36_93

private def t_bn_p36_95 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))

private theorem ok_bn_p36_95 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_95 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_96 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 6, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p36_96 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_85 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_96 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_97 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 10769189], [0, 0, 0, 10740845], [0, 0, 0, 10712500], [0, 0, 0, 10684156], [0, 0, 0, 10655811]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 10655811], [0, 0, 0, 10627467], [0, 0, 0, 10599123], [0, 0, 0, 10570778], [0, 0, 0, 10542434]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p36_97 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_97 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_98 : SlimCountTreeJ := .split 0 t_bn_p36_96 t_bn_p36_97

private theorem ok_bn_p36_98 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_98 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_85_eq pc_bn_p36_86_eq ok_bn_p36_96 ok_bn_p36_97

private def t_bn_p36_99 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_99 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_99 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_100 : SlimCountTreeJ := .split 2 t_bn_p36_98 t_bn_p36_99

private theorem ok_bn_p36_100 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_100 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_98 ok_bn_p36_99

private def t_bn_p36_101 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 102072047010669615⟩), (false, ⟨false, 101987149182289447⟩), (false, ⟨false, 101965924725194405⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 2716730508165364⟩), (true, ⟨false, 2377139194644693⟩), (true, ⟨false, 2207343537884358⟩), (true, ⟨false, 2186119080789316⟩)], [(false, ⟨false, 101960825881009463⟩), (false, ⟨false, 101958276458916992⟩), (false, ⟨false, 101957001747870756⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p36_101 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_101 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_102 : SlimCountTreeJ := .split 4 t_bn_p36_100 t_bn_p36_101

private theorem ok_bn_p36_102 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_102 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_100 ok_bn_p36_101

private def t_bn_p36_103 : SlimCountTreeJ := .split 1 t_bn_p36_95 t_bn_p36_102

private theorem ok_bn_p36_103 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_103 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_95 ok_bn_p36_102

private def t_bn_p36_104 : SlimCountTreeJ := .split 3 t_bn_p36_94 t_bn_p36_103

private theorem ok_bn_p36_104 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_104 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_94 ok_bn_p36_103

private def t_bn_p36_105 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 2 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14165730], [0, 0, 0, 14128175], [0, 0, 0, 14090620], [0, 0, 0, 14053064], [0, 0, 0, 14015509]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 120936630308839172⟩), (false, ⟨false, 110145973405671711⟩), (false, ⟨false, 104750644954087981⟩), (false, ⟨false, 103401812841192048⟩), (false, ⟨false, 103359661837664050⟩), (false, ⟨false, 103338586335900051⟩), (false, ⟨false, 103328048585018051⟩), (true, ⟨false, 21581313806334921⟩), (true, ⟨false, 10790656903167460⟩), (true, ⟨false, 5395328451583730⟩), (true, ⟨false, 4046496338687797⟩), (true, ⟨false, 3372080282239831⟩), (true, ⟨false, 3329929278711833⟩), (true, ⟨false, 3319391527829833⟩)], [(false, ⟨false, 103320289342669391⟩), (false, ⟨false, 103319319437375808⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p36_105 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_105 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_106 : SlimCountTreeJ := .split 0 t_bn_p36_104 t_bn_p36_105

private theorem ok_bn_p36_106 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_106 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_104 ok_bn_p36_105

private def t_bn_p36_107 : SlimCountTreeJ :=
  (.split 2 (.split 0 .leafJointInward (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p36_107 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_107 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_108 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p36_108 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_108 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_109 : SlimCountTreeJ := .split 4 t_bn_p36_107 t_bn_p36_108

private theorem ok_bn_p36_109 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_109 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_107 ok_bn_p36_108

private def t_bn_p36_110 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_110 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_110 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_111 : SlimCountTreeJ := .split 1 t_bn_p36_109 t_bn_p36_110

private theorem ok_bn_p36_111 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_111 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_109 ok_bn_p36_110

private def t_bn_p36_112 : SlimCountTreeJ :=
  (.split 2 (.split 0 .leafJointInward (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward))) (.slim (.leaf ⟨⟨[(false, ⟨false, 49677658251252126⟩), (false, ⟨false, 46572804610548868⟩), (false, ⟨false, 46524291272412879⟩), (true, ⟨false, 111553600105814636⟩), (true, ⟨false, 99023743603157548⟩), (true, ⟨false, 92758815351829004⟩), (true, ⟨false, 89626351226164732⟩), (true, ⟨false, 89430572218310715⟩), (true, ⟨false, 89381627466347210⟩)], [], .fast⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p36_112 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_112 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_113 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p36_113 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_113 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_114 : SlimCountTreeJ := .split 4 t_bn_p36_112 t_bn_p36_113

private theorem ok_bn_p36_114 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_114 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_112 ok_bn_p36_113

private def t_bn_p36_115 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_115 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_115 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_116 : SlimCountTreeJ := .split 1 t_bn_p36_114 t_bn_p36_115

private theorem ok_bn_p36_116 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_116 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_114 ok_bn_p36_115

private def t_bn_p36_117 : SlimCountTreeJ := .split 3 t_bn_p36_111 t_bn_p36_116

private theorem ok_bn_p36_117 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_117 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_111 ok_bn_p36_116

private def t_bn_p36_118 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_118 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_118 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_119 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p36_119 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_119 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_120 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 117984314806816531⟩), (false, ⟨false, 108669815654660391⟩), (false, ⟨false, 104012566078582321⟩), (false, ⟨false, 101683941290543286⟩), (false, ⟨false, 100519628896523768⟩), (false, ⟨false, 100228550798018888⟩), (false, ⟨false, 100219454607440610⟩), (true, ⟨false, 18628998304312280⟩), (true, ⟨false, 9314499152156140⟩), (true, ⟨false, 4657249576078070⟩), (true, ⟨false, 2328624788039035⟩), (true, ⟨false, 1164312394019517⟩), (true, ⟨false, 873234295514637⟩), (true, ⟨false, 727695246262197⟩), (true, ⟨false, 718599055683919⟩)], [(false, ⟨false, 100219032665006559⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p36_120 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_120 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_121 : SlimCountTreeJ := .split 4 t_bn_p36_119 t_bn_p36_120

private theorem ok_bn_p36_121 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_121 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_119 ok_bn_p36_120

private def t_bn_p36_122 : SlimCountTreeJ :=
  (.split 4 (.split 2 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p36_122 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_122 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_123 : SlimCountTreeJ := .split 1 t_bn_p36_121 t_bn_p36_122

private theorem ok_bn_p36_123 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_123 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_121 ok_bn_p36_122

private def t_bn_p36_124 : SlimCountTreeJ := .split 3 t_bn_p36_118 t_bn_p36_123

private theorem ok_bn_p36_124 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_124 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨30, 128⟩, uShiftU := ⟨31, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨31, 128⟩, uShiftU := ⟨32, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_118 ok_bn_p36_123

private def t_bn_p36_125 : SlimCountTreeJ := .split 0 t_bn_p36_117 t_bn_p36_124

private theorem ok_bn_p36_125 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_125 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_117 ok_bn_p36_124

private def t_bn_p36_126 : SlimCountTreeJ := .split 1 t_bn_p36_106 t_bn_p36_125

private theorem ok_bn_p36_126 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_126 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_106 ok_bn_p36_125

private def t_bn_p36_127 : SlimCountTreeJ := .split 3 t_bn_p36_83 t_bn_p36_126

private theorem ok_bn_p36_127 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_127 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 64⟩, uShiftU := ⟨15, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 64⟩, uShiftU := ⟨16, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_83 ok_bn_p36_126

private def t_bn_p36_128 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_128 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_128 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_129 : SlimCountTreeJ := .split 1 t_bn_p36_127 t_bn_p36_128

private theorem ok_bn_p36_129 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_129 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_127 ok_bn_p36_128

private def t_bn_p36_130 : SlimCountTreeJ := .split 3 t_bn_p36_64 t_bn_p36_129

private theorem ok_bn_p36_130 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_130 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 32⟩, uShiftU := ⟨7, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 32⟩, uShiftU := ⟨8, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_64 ok_bn_p36_129

private def t_bn_p36_131 : SlimCountTreeJ := .split 3 t_bn_p36_49 t_bn_p36_130

private theorem ok_bn_p36_131 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_131 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_49 ok_bn_p36_130

private def t_bn_p36_132 : SlimCountTreeJ := .split 3 t_bn_p36_48 t_bn_p36_131

private theorem ok_bn_p36_132 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_132 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_48 ok_bn_p36_131

private def t_bn_p36_133 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)

private theorem ok_bn_p36_133 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_85 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_133 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_134 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 3 (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 6, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13312858], [0, 0, 0, 13274734], [0, 0, 0, 13236609], [0, 0, 0, 13198484], [0, 0, 0, 13160360]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 124194006328837795⟩), (false, ⟨false, 111774661415671023⟩), (false, ⟨false, 105564988959087637⟩), (false, ⟨false, 104788779902014713⟩), (false, ⟨false, 104400675373478251⟩), (false, ⟨false, 104388547106961486⟩), (true, ⟨false, 24838689826333544⟩), (true, ⟨false, 12419344913166772⟩), (true, ⟨false, 6209672456583386⟩), (true, ⟨false, 4657254342437539⟩), (true, ⟨false, 4269149813901077⟩), (true, ⟨false, 4257021547384312⟩)], [(false, ⟨false, 104386089474830403⟩), (false, ⟨false, 104384860658764861⟩), (false, ⟨false, 104383632742711086⟩)], (.coupledZero 10)⟩, [], [4, 6], 5, true⟩)) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13160360], [0, 0, 0, 13122235], [0, 0, 0, 13084110], [0, 0, 0, 13045985], [0, 0, 0, 13007861]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13007861], [0, 0, 0, 12969736], [0, 0, 0, 12931611], [0, 0, 0, 12893486], [0, 0, 0, 12855362]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 124194006328837795⟩), (false, ⟨false, 111774661415671023⟩), (false, ⟨false, 105564988959087637⟩), (false, ⟨false, 104788779902014713⟩), (false, ⟨false, 104400675373478251⟩), (false, ⟨false, 104388547106961486⟩), (true, ⟨false, 24838689826333544⟩), (true, ⟨false, 12419344913166772⟩), (true, ⟨false, 6209672456583386⟩), (true, ⟨false, 4657254342437539⟩), (true, ⟨false, 4269149813901077⟩), (true, ⟨false, 4257021547384312⟩)], [(false, ⟨false, 104386089474830403⟩), (false, ⟨false, 104384860658764861⟩), (false, ⟨false, 104383632742711086⟩)], (.coupledZero 10)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_134 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_134 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_135 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12855362], [0, 0, 0, 12817237], [0, 0, 0, 12779112], [0, 0, 0, 12740987], [0, 0, 0, 12702863]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12702863], [0, 0, 0, 12664738], [0, 0, 0, 12626613], [0, 0, 0, 12588488], [0, 0, 0, 12550364]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 124194006328837795⟩), (false, ⟨false, 111774661415671023⟩), (false, ⟨false, 105564988959087637⟩), (false, ⟨false, 104788779902014713⟩), (false, ⟨false, 104400675373478251⟩), (false, ⟨false, 104388547106961486⟩), (true, ⟨false, 24838689826333544⟩), (true, ⟨false, 12419344913166772⟩), (true, ⟨false, 6209672456583386⟩), (true, ⟨false, 4657254342437539⟩), (true, ⟨false, 4269149813901077⟩), (true, ⟨false, 4257021547384312⟩)], [(false, ⟨false, 104386089474830403⟩), (false, ⟨false, 104384860658764861⟩), (false, ⟨false, 104383632742711086⟩)], (.coupledZero 10)⟩, [], [4], 3, true⟩)) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12550364], [0, 0, 0, 12512239], [0, 0, 0, 12474114], [0, 0, 0, 12435989], [0, 0, 0, 12397865]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12397865], [0, 0, 0, 12359740], [0, 0, 0, 12321615], [0, 0, 0, 12283491], [0, 0, 0, 12245366]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 124194006328837795⟩), (false, ⟨false, 111774661415671023⟩), (false, ⟨false, 105564988959087637⟩), (false, ⟨false, 104788779902014713⟩), (false, ⟨false, 104400675373478251⟩), (false, ⟨false, 104388547106961486⟩), (true, ⟨false, 24838689826333544⟩), (true, ⟨false, 12419344913166772⟩), (true, ⟨false, 6209672456583386⟩), (true, ⟨false, 4657254342437539⟩), (true, ⟨false, 4269149813901077⟩), (true, ⟨false, 4257021547384312⟩)], [(false, ⟨false, 104386089474830403⟩), (false, ⟨false, 104384860658764861⟩), (false, ⟨false, 104383632742711086⟩)], (.coupledZero 10)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p36_135 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨18, 64⟩, uShiftU := ⟨19, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_135 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_136 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12245366], [0, 0, 0, 12207241], [0, 0, 0, 12169116], [0, 0, 0, 12130992], [0, 0, 0, 12092867]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12092867], [0, 0, 0, 12054742], [0, 0, 0, 12016617], [0, 0, 0, 11978493], [0, 0, 0, 11940368]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 124194006328837795⟩), (false, ⟨false, 111774661415671023⟩), (false, ⟨false, 105564988959087637⟩), (false, ⟨false, 104788779902014713⟩), (false, ⟨false, 104400675373478251⟩), (false, ⟨false, 104388547106961486⟩), (true, ⟨false, 24838689826333544⟩), (true, ⟨false, 12419344913166772⟩), (true, ⟨false, 6209672456583386⟩), (true, ⟨false, 4657254342437539⟩), (true, ⟨false, 4269149813901077⟩), (true, ⟨false, 4257021547384312⟩)], [(false, ⟨false, 104386089474830403⟩), (false, ⟨false, 104384860658764861⟩), (false, ⟨false, 104383632742711086⟩)], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11940368], [0, 0, 0, 11902243], [0, 0, 0, 11864118], [0, 0, 0, 11825994], [0, 0, 0, 11787869]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11787869], [0, 0, 0, 11749744], [0, 0, 0, 11711619], [0, 0, 0, 11673495], [0, 0, 0, 11635370]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 124194006328837795⟩), (false, ⟨false, 111774661415671023⟩), (false, ⟨false, 105564988959087637⟩), (false, ⟨false, 104788779902014713⟩), (false, ⟨false, 104400675373478251⟩), (false, ⟨false, 104388547106961486⟩), (true, ⟨false, 24838689826333544⟩), (true, ⟨false, 12419344913166772⟩), (true, ⟨false, 6209672456583386⟩), (true, ⟨false, 4657254342437539⟩), (true, ⟨false, 4269149813901077⟩), (true, ⟨false, 4257021547384312⟩)], [(false, ⟨false, 104386089474830403⟩), (false, ⟨false, 104384860658764861⟩), (false, ⟨false, 104383632742711086⟩)], (.coupledZero 10)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p36_136 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 64⟩, uShiftU := ⟨20, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_136 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_137 : SlimCountTreeJ := .split 3 t_bn_p36_135 t_bn_p36_136

private theorem ok_bn_p36_137 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_137 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨18, 64⟩, uShiftU := ⟨19, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 64⟩, uShiftU := ⟨20, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_135 ok_bn_p36_136

private def t_bn_p36_138 : SlimCountTreeJ := .split 3 t_bn_p36_134 t_bn_p36_137

private theorem ok_bn_p36_138 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_138 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_134 ok_bn_p36_137

private def t_bn_p36_139 : SlimCountTreeJ := .split 0 t_bn_p36_133 t_bn_p36_138

private theorem ok_bn_p36_139 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_139 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_85_eq pc_bn_p36_86_eq ok_bn_p36_133 ok_bn_p36_138

private def t_bn_p36_140 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19852853], [0, 0, 0, 19000167], [0, 0, 0, 18147481], [0, 0, 0, 17294795], [0, 0, 0, 16442109]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)

private theorem ok_bn_p36_140 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_85 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_140 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_141 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14180110], [0, 0, 0, 14141986], [0, 0, 0, 14103861], [0, 0, 0, 14065736], [0, 0, 0, 14027611]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13975269], [0, 0, 0, 13937144], [0, 0, 0, 13899020], [0, 0, 0, 13860895], [0, 0, 0, 13822770]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14027611], [0, 0, 0, 13989487], [0, 0, 0, 13951362], [0, 0, 0, 13913237], [0, 0, 0, 13875112]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 102072047010669615⟩), (false, ⟨false, 101392864383628274⟩), (false, ⟨false, 101223068726867938⟩), (false, ⟨false, 101180619812677854⟩), (false, ⟨false, 101159395355582812⟩), (false, ⟨false, 101148783127035291⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 2716730508165364⟩), (true, ⟨false, 2037547881124023⟩), (true, ⟨false, 1697956567603352⟩), (true, ⟨false, 1528160910843017⟩), (true, ⟨false, 1506936453747975⟩), (true, ⟨false, 1496324225200454⟩)], [(false, ⟨false, 101141777398033216⟩), (false, ⟨false, 101140901681907956⟩), (false, ⟨false, 101140463823845326⟩), (false, ⟨false, 101140027996862576⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p36_141 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_141 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_142 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13822770], [0, 0, 0, 13784645], [0, 0, 0, 13746521], [0, 0, 0, 13708396], [0, 0, 0, 13670271]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13875112], [0, 0, 0, 13836988], [0, 0, 0, 13798863], [0, 0, 0, 13760738], [0, 0, 0, 13722613]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13670271], [0, 0, 0, 13632146], [0, 0, 0, 13594022], [0, 0, 0, 13555897], [0, 0, 0, 13517772]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13722613], [0, 0, 0, 13684489], [0, 0, 0, 13646364], [0, 0, 0, 13608239], [0, 0, 0, 13570114]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p36_142 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_142 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_143 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 102072047010669615⟩), (false, ⟨false, 101392864383628274⟩), (false, ⟨false, 101223068726867938⟩), (false, ⟨false, 101180619812677854⟩), (false, ⟨false, 101159395355582812⟩), (false, ⟨false, 101148783127035291⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 2716730508165364⟩), (true, ⟨false, 2037547881124023⟩), (true, ⟨false, 1697956567603352⟩), (true, ⟨false, 1528160910843017⟩), (true, ⟨false, 1506936453747975⟩), (true, ⟨false, 1496324225200454⟩)], [(false, ⟨false, 101141777398033216⟩), (false, ⟨false, 101140901681907956⟩), (false, ⟨false, 101140463823845326⟩), (false, ⟨false, 101140027996862576⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_143 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_143 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_144 : SlimCountTreeJ := .split 4 t_bn_p36_142 t_bn_p36_143

private theorem ok_bn_p36_144 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_144 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_142 ok_bn_p36_143

private def t_bn_p36_145 : SlimCountTreeJ := .split 3 t_bn_p36_141 t_bn_p36_144

private theorem ok_bn_p36_145 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 64⟩, uShiftU := ⟨17, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_145 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_141 ok_bn_p36_144

private def t_bn_p36_146 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13517772], [0, 0, 0, 13479647], [0, 0, 0, 13441523], [0, 0, 0, 13403398], [0, 0, 0, 13365273]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13570114], [0, 0, 0, 13531990], [0, 0, 0, 13493865], [0, 0, 0, 13455740], [0, 0, 0, 13417616]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13365273], [0, 0, 0, 13327148], [0, 0, 0, 13289024], [0, 0, 0, 13250899], [0, 0, 0, 13212774]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13417616], [0, 0, 0, 13379491], [0, 0, 0, 13341366], [0, 0, 0, 13303241], [0, 0, 0, 13265117]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p36_146 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_146 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_147 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 102072047010669615⟩), (false, ⟨false, 101392864383628274⟩), (false, ⟨false, 101223068726867938⟩), (false, ⟨false, 101180619812677854⟩), (false, ⟨false, 101159395355582812⟩), (false, ⟨false, 101148783127035291⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 2716730508165364⟩), (true, ⟨false, 2037547881124023⟩), (true, ⟨false, 1697956567603352⟩), (true, ⟨false, 1528160910843017⟩), (true, ⟨false, 1506936453747975⟩), (true, ⟨false, 1496324225200454⟩)], [(false, ⟨false, 101141777398033216⟩), (false, ⟨false, 101140901681907956⟩), (false, ⟨false, 101140463823845326⟩), (false, ⟨false, 101140027996862576⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_147 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_147 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_148 : SlimCountTreeJ := .split 4 t_bn_p36_146 t_bn_p36_147

private theorem ok_bn_p36_148 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_148 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_146 ok_bn_p36_147

private def t_bn_p36_149 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13212774], [0, 0, 0, 13174650], [0, 0, 0, 13136525], [0, 0, 0, 13098400], [0, 0, 0, 13060275]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13265117], [0, 0, 0, 13226992], [0, 0, 0, 13188867], [0, 0, 0, 13150742], [0, 0, 0, 13112618]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩)))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13060275], [0, 0, 0, 13022151], [0, 0, 0, 12984026], [0, 0, 0, 12945901], [0, 0, 0, 12907776]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13112618], [0, 0, 0, 13074493], [0, 0, 0, 13036368], [0, 0, 0, 12998243], [0, 0, 0, 12960119]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p36_149 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_149 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_150 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 102072047010669615⟩), (false, ⟨false, 101392864383628274⟩), (false, ⟨false, 101223068726867938⟩), (false, ⟨false, 101180619812677854⟩), (false, ⟨false, 101159395355582812⟩), (false, ⟨false, 101148783127035291⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 2716730508165364⟩), (true, ⟨false, 2037547881124023⟩), (true, ⟨false, 1697956567603352⟩), (true, ⟨false, 1528160910843017⟩), (true, ⟨false, 1506936453747975⟩), (true, ⟨false, 1496324225200454⟩)], [(false, ⟨false, 101141777398033216⟩), (false, ⟨false, 101140901681907956⟩), (false, ⟨false, 101140463823845326⟩), (false, ⟨false, 101140027996862576⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_150 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_150 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_151 : SlimCountTreeJ := .split 4 t_bn_p36_149 t_bn_p36_150

private theorem ok_bn_p36_151 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_151 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_149 ok_bn_p36_150

private def t_bn_p36_152 : SlimCountTreeJ := .split 3 t_bn_p36_148 t_bn_p36_151

private theorem ok_bn_p36_152 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 64⟩, uShiftU := ⟨18, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_152 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_148 ok_bn_p36_151

private def t_bn_p36_153 : SlimCountTreeJ := .split 3 t_bn_p36_145 t_bn_p36_152

private theorem ok_bn_p36_153 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_153 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 64⟩, uShiftU := ⟨17, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 64⟩, uShiftU := ⟨18, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_145 ok_bn_p36_152

private def t_bn_p36_154 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17778694], [0, 0, 0, 17726182], [0, 0, 0, 17673671], [0, 0, 0, 17621159], [0, 0, 0, 17568648]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12960119], [0, 0, 0, 12921994], [0, 0, 0, 12883869], [0, 0, 0, 12845744], [0, 0, 0, 12807620]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17568648], [0, 0, 0, 17516136], [0, 0, 0, 17463624], [0, 0, 0, 17411113], [0, 0, 0, 17358601]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12807620], [0, 0, 0, 12769495], [0, 0, 0, 12731370], [0, 0, 0, 12693246], [0, 0, 0, 12655121]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p36_154 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_154 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_155 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 102072047010669615⟩), (false, ⟨false, 101392864383628274⟩), (false, ⟨false, 101223068726867938⟩), (false, ⟨false, 101180619812677854⟩), (false, ⟨false, 101159395355582812⟩), (false, ⟨false, 101148783127035291⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 2716730508165364⟩), (true, ⟨false, 2037547881124023⟩), (true, ⟨false, 1697956567603352⟩), (true, ⟨false, 1528160910843017⟩), (true, ⟨false, 1506936453747975⟩), (true, ⟨false, 1496324225200454⟩)], [(false, ⟨false, 101141777398033216⟩), (false, ⟨false, 101140901681907956⟩), (false, ⟨false, 101140463823845326⟩), (false, ⟨false, 101140027996862576⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_155 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_155 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_156 : SlimCountTreeJ := .split 4 t_bn_p36_154 t_bn_p36_155

private theorem ok_bn_p36_156 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_156 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_154 ok_bn_p36_155

private def t_bn_p36_157 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17358601], [0, 0, 0, 17306090], [0, 0, 0, 17253578], [0, 0, 0, 17201066], [0, 0, 0, 17148555]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12655121], [0, 0, 0, 12616996], [0, 0, 0, 12578871], [0, 0, 0, 12540747], [0, 0, 0, 12502622]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩)))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17148555], [0, 0, 0, 17096043], [0, 0, 0, 17043532], [0, 0, 0, 16991020], [0, 0, 0, 16938508]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12502622], [0, 0, 0, 12464497], [0, 0, 0, 12426372], [0, 0, 0, 12388248], [0, 0, 0, 12350123]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩))))))

private theorem ok_bn_p36_157 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_157 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_158 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 102072047010669615⟩), (false, ⟨false, 101392864383628274⟩), (false, ⟨false, 101223068726867938⟩), (false, ⟨false, 101180619812677854⟩), (false, ⟨false, 101159395355582812⟩), (false, ⟨false, 101148783127035291⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 2716730508165364⟩), (true, ⟨false, 2037547881124023⟩), (true, ⟨false, 1697956567603352⟩), (true, ⟨false, 1528160910843017⟩), (true, ⟨false, 1506936453747975⟩), (true, ⟨false, 1496324225200454⟩)], [(false, ⟨false, 101141777398033216⟩), (false, ⟨false, 101140901681907956⟩), (false, ⟨false, 101140463823845326⟩), (false, ⟨false, 101140027996862576⟩)], (.coupledZero 11)⟩, [], [4], 1, true⟩))

private theorem ok_bn_p36_158 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_158 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_159 : SlimCountTreeJ := .split 4 t_bn_p36_157 t_bn_p36_158

private theorem ok_bn_p36_159 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_159 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_157 ok_bn_p36_158

private def t_bn_p36_160 : SlimCountTreeJ := .split 3 t_bn_p36_156 t_bn_p36_159

private theorem ok_bn_p36_160 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨18, 64⟩, uShiftU := ⟨19, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_160 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_156 ok_bn_p36_159

private def t_bn_p36_161 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12350123], [0, 0, 0, 12311998], [0, 0, 0, 12273873], [0, 0, 0, 12235749], [0, 0, 0, 12197624]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12197624], [0, 0, 0, 12159499], [0, 0, 0, 12121374], [0, 0, 0, 12083250], [0, 0, 0, 12045125]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p36_161 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_161 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_162 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 102072047010669615⟩), (false, ⟨false, 101392864383628274⟩), (false, ⟨false, 101223068726867938⟩), (false, ⟨false, 101180619812677854⟩), (false, ⟨false, 101159395355582812⟩), (false, ⟨false, 101148783127035291⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 2716730508165364⟩), (true, ⟨false, 2037547881124023⟩), (true, ⟨false, 1697956567603352⟩), (true, ⟨false, 1528160910843017⟩), (true, ⟨false, 1506936453747975⟩), (true, ⟨false, 1496324225200454⟩)], [(false, ⟨false, 101141777398033216⟩), (false, ⟨false, 101140901681907956⟩), (false, ⟨false, 101140463823845326⟩), (false, ⟨false, 101140027996862576⟩)], (.coupledZero 11)⟩, [], [4], 1, true⟩))

private theorem ok_bn_p36_162 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_162 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_163 : SlimCountTreeJ := .split 4 t_bn_p36_161 t_bn_p36_162

private theorem ok_bn_p36_163 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_163 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_161 ok_bn_p36_162

private def t_bn_p36_164 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12045125], [0, 0, 0, 12007000], [0, 0, 0, 11968876], [0, 0, 0, 11930751], [0, 0, 0, 11892626]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 6, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11892626], [0, 0, 0, 11854501], [0, 0, 0, 11816377], [0, 0, 0, 11778252], [0, 0, 0, 11740127]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p36_164 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_164 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_165 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 102072047010669615⟩), (false, ⟨false, 101392864383628274⟩), (false, ⟨false, 101223068726867938⟩), (false, ⟨false, 101180619812677854⟩), (false, ⟨false, 101159395355582812⟩), (false, ⟨false, 101148783127035291⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 2716730508165364⟩), (true, ⟨false, 2037547881124023⟩), (true, ⟨false, 1697956567603352⟩), (true, ⟨false, 1528160910843017⟩), (true, ⟨false, 1506936453747975⟩), (true, ⟨false, 1496324225200454⟩)], [(false, ⟨false, 101141777398033216⟩), (false, ⟨false, 101140901681907956⟩), (false, ⟨false, 101140463823845326⟩), (false, ⟨false, 101140027996862576⟩)], (.coupledZero 11)⟩, [], [4], 1, true⟩))

private theorem ok_bn_p36_165 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_165 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_166 : SlimCountTreeJ := .split 4 t_bn_p36_164 t_bn_p36_165

private theorem ok_bn_p36_166 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_166 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_164 ok_bn_p36_165

private def t_bn_p36_167 : SlimCountTreeJ := .split 3 t_bn_p36_163 t_bn_p36_166

private theorem ok_bn_p36_167 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 64⟩, uShiftU := ⟨20, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_167 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_163 ok_bn_p36_166

private def t_bn_p36_168 : SlimCountTreeJ := .split 3 t_bn_p36_160 t_bn_p36_167

private theorem ok_bn_p36_168 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_168 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨18, 64⟩, uShiftU := ⟨19, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 64⟩, uShiftU := ⟨20, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_160 ok_bn_p36_167

private def t_bn_p36_169 : SlimCountTreeJ := .split 3 t_bn_p36_153 t_bn_p36_168

private theorem ok_bn_p36_169 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_169 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_153 ok_bn_p36_168

private def t_bn_p36_170 : SlimCountTreeJ := .split 0 t_bn_p36_140 t_bn_p36_169

private theorem ok_bn_p36_170 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_170 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_85_eq pc_bn_p36_86_eq ok_bn_p36_140 ok_bn_p36_169

private def t_bn_p36_171 : SlimCountTreeJ := .split 1 t_bn_p36_139 t_bn_p36_170

private theorem ok_bn_p36_171 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_171 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_139 ok_bn_p36_170

private def t_bn_p36_172 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16442109], [0, 0, 0, 15589423], [0, 0, 0, 14736737], [0, 0, 0, 13884051], [0, 0, 0, 13031365]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_172 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_172 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_173 : SlimCountTreeJ := .split 3 t_bn_p36_171 t_bn_p36_172

private theorem ok_bn_p36_173 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_173 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_171 ok_bn_p36_172

private def t_bn_p36_174 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_174 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_174 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_175 : SlimCountTreeJ := .split 2 t_bn_p36_173 t_bn_p36_174

private theorem ok_bn_p36_175 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_175 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_173 ok_bn_p36_174

private def t_bn_p36_176 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14009497], [0, 0, 0, 13971942], [0, 0, 0, 13934387], [0, 0, 0, 13896832], [0, 0, 0, 13859276]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13859276], [0, 0, 0, 13821721], [0, 0, 0, 13784166], [0, 0, 0, 13746610], [0, 0, 0, 13709055]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 104109594891793638⟩), (false, ⟨false, 103770003578272967⟩), (false, ⟨false, 103600207921512632⟩), (false, ⟨false, 103578983464417590⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3735504448727375⟩), (true, ⟨false, 3565708791967040⟩), (true, ⟨false, 3544484334871998⟩), (true, ⟨false, 3533872106324477⟩)], [(false, ⟨false, 103570734114882603⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p36_176 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_176 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_177 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))

private theorem ok_bn_p36_177 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_177 = true := by
  prawitz_kernel_rfl

private def pc_bn_p36_178 : ProbSlabCache :=
  { n := 13, pL := ⟨146, 400⟩, pU := ⟨147, 400⟩,
    massTbl := [(⟨false, 2989417880762309⟩, ⟨false, 3146720494113862⟩), (⟨false, 22580148498564306⟩, ⟨false, 23513683062315394⟩), (⟨false, 78718146149145126⟩, ⟨false, 81094434498379068⟩), (⟨false, 167703876578613518⟩, ⟨false, 170915566672436872⟩), (⟨false, 243601480800950415⟩, ⟨false, 245607015100155280⟩), (⟨false, 254116234520947656⟩, ⟨false, 254770560553089438⟩), (⟨false, 194755749291644112⟩, ⟨false, 197371659558916128⟩), (⟨false, 111946218096770772⟩, ⟨false, 114678395079686724⟩), (⟨false, 48260279061403695⟩, ⟨false, 49973490345989925⟩), (⟨false, 15411200225207215⟩, ⟨false, 16131100309311845⟩), (⟨false, 3543362571465002⟩, ⟨false, 3749046237895530⟩), (⟨false, 555473445347730⟩, ⟨false, 594081707118978⟩), (⟨false, 53214647651425⟩, ⟨false, 57529651479898⟩), (⟨false, 2352919005786⟩, ⟨false, 2571255326101⟩)],
    cumHiTbl := [⟨false, 3146720494113862⟩, ⟨false, 26660403556429256⟩, ⟨false, 107754838054808324⟩, ⟨false, 278670404727245196⟩, ⟨false, 524277419827400476⟩, ⟨false, 778393654348349419⟩, ⟨false, 973149403639995247⟩, ⟨false, 1085095621736767735⟩, ⟨false, 1133355900798172717⟩, ⟨false, 1148767101023380647⟩, ⟨false, 1152310463594845935⟩, ⟨false, 1152865937040193821⟩, ⟨false, 1152919151687845259⟩, ⟨false, 1152921504606851047⟩],
    cdfMidTbl := [⟨⟨false, 3067138449210816⟩, ⟨false, 3067138449210818⟩⟩, ⟨⟨false, 26109999106102333⟩, ⟨false, 26109999106102361⟩⟩, ⟨⟨false, 106010095821714337⟩, ⟨false, 106010095821714443⟩⟩, ⟨⟨false, 275318453293389187⟩, ⟨false, 275318453293389579⟩⟩, ⟨⟨false, 519930626563609657⟩, ⟨false, 519930626563610764⟩⟩, ⟨⟨false, 774385183137009697⟩, ⟨false, 774385183137012091⟩⟩, ⟨⟨false, 970454045927295325⟩, ⟨false, 970454045927299435⟩⟩, ⟨⟨false, 1083764059334699281⟩, ⟨false, 1083764059334705107⟩⟩, ⟨⟨false, 1132876239702109441⟩, ⟨false, 1132876239702116554⟩⟩, ⟨⟨false, 1148644230988161446⟩, ⟨false, 1148644230988169274⟩⟩, ⟨⟨false, 1152289218322925078⟩, ⟨false, 1152289218322933478⟩⟩, ⟨⟨false, 1152863710678538696⟩, ⟨false, 1152863710678547174⟩⟩, ⟨⟨false, 1152919044754868345⟩, ⟨false, 1152919044754876836⟩⟩, ⟨⟨false, 1152921504606842944⟩, ⟨false, 1152921504606851437⟩⟩] }

private theorem pc_bn_p36_178_eq :
    pc_bn_p36_178 = buildProbSlabCache spec_bn_p36.n ⟨146, 400⟩ ⟨147, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p36_179 : ProbSlabCache :=
  { n := 13, pL := ⟨147, 400⟩, pU := ⟨148, 400⟩,
    massTbl := [(⟨false, 2839401992360641⟩, ⟨false, 2989417880762310⟩), (⟨false, 21678608862309009⟩, ⟨false, 22580148498564332⟩), (⟨false, 76391288371946028⟩, ⟨false, 78718146149145204⟩), (⟨false, 164503991361809528⟩, ⟨false, 167703876578613804⟩), (⟨false, 241533638110593400⟩, ⟨false, 243601480800951130⟩), (⟨false, 254770560553088151⟩, ⟨false, 255335560288342677⟩), (⟨false, 197371659558914412⟩, ⟨false, 199945306469179128⟩), (⟨false, 114678395079685008⟩, ⟨false, 117428195862851016⟩), (⟨false, 49973490345988638⟩, ⟨false, 51724324368160587⟩), (⟨false, 16131100309311130⟩, ⟨false, 16876543224179925⟩), (⟨false, 3749046237895244⟩, ⟨false, 3964648249489928⟩), (⟨false, 594081707118822⟩, ⟨false, 635030239095798⟩), (⟨false, 57529651479872⟩, ⟨false, 62159044567581⟩), (⟨false, 2571255326100⟩, ⟨false, 2808161964592⟩)],
    cumHiTbl := [⟨false, 2989417880762310⟩, ⟨false, 25569566379326642⟩, ⟨false, 104287712528471846⟩, ⟨false, 271991589107085650⟩, ⟨false, 515593069908036780⟩, ⟨false, 770363630461126218⟩, ⟨false, 967735290020042346⟩, ⟨false, 1082413685099729070⟩, ⟨false, 1132387175445718995⟩, ⟨false, 1148518275755030840⟩, ⟨false, 1152267321992926370⟩, ⟨false, 1152861403700045348⟩, ⟨false, 1152918933351525246⟩, ⟨false, 1152921504606851347⟩],
    cdfMidTbl := [⟨⟨false, 2913518797909220⟩, ⟨false, 2913518797909222⟩⟩, ⟨⟨false, 25038953629556458⟩, ⟨false, 25038953629556486⟩⟩, ⟨⟨false, 102587507395924012⟩, ⟨false, 102587507395924118⟩⟩, ⟨⟨false, 268689855232137086⟩, ⟨false, 268689855232137478⟩⟩, ⟨⟨false, 511265066181061511⟩, ⟨false, 511265066181062618⟩⟩, ⟨⟨false, 766329297891712445⟩, ⟨false, 766329297891714839⟩⟩, ⟨⟨false, 964993187936972513⟩, ⟨false, 964993187936976623⟩⟩, ⟨⟨false, 1081044371230737089⟩, ⟨false, 1081044371230742915⟩⟩, ⟨⟨false, 1131888577772806601⟩, ⟨false, 1131888577772813714⟩⟩, ⟨⟨false, 1148389172855216611⟩, ⟨false, 1148389172855224439⟩⟩, ⟨⟨false, 1152244757448730121⟩, ⟨false, 1152244757448738235⟩⟩, ⟨⟨false, 1152859013500081895⟩, ⟨false, 1152859013500090165⟩⟩, ⟨⟨false, 1152918817307061695⟩, ⟨false, 1152918817307069978⟩⟩, ⟨⟨false, 1152921504606842203⟩, ⟨false, 1152921504606850488⟩⟩] }

private theorem pc_bn_p36_179_eq :
    pc_bn_p36_179 = buildProbSlabCache spec_bn_p36.n ⟨147, 400⟩ ⟨148, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p36_180 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13709055], [0, 0, 0, 13671500], [0, 0, 0, 13633944], [0, 0, 0, 13596389], [0, 0, 0, 13558834]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13558834], [0, 0, 0, 13521278], [0, 0, 0, 13483723], [0, 0, 0, 13446168], [0, 0, 0, 13408612]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p36_180 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_180 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_181 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_181 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_181 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_182 : SlimCountTreeJ := .split 0 t_bn_p36_180 t_bn_p36_181

private theorem ok_bn_p36_182 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_182 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_180 ok_bn_p36_181

private def t_bn_p36_183 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 104109594891793638⟩), (false, ⟨false, 103770003578272967⟩), (false, ⟨false, 103600207921512632⟩), (false, ⟨false, 103578983464417590⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3735504448727375⟩), (true, ⟨false, 3565708791967040⟩), (true, ⟨false, 3544484334871998⟩), (true, ⟨false, 3533872106324477⟩)], [(false, ⟨false, 103570734114882603⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_183 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_183 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_184 : SlimCountTreeJ := .split 4 t_bn_p36_182 t_bn_p36_183

private theorem ok_bn_p36_184 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_184 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_182 ok_bn_p36_183

private def t_bn_p36_185 : SlimCountTreeJ := .split 1 t_bn_p36_177 t_bn_p36_184

private theorem ok_bn_p36_185 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_185 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_177 ok_bn_p36_184

private def t_bn_p36_186 : SlimCountTreeJ := .split 3 t_bn_p36_176 t_bn_p36_185

private theorem ok_bn_p36_186 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 64⟩, uShiftU := ⟨17, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_186 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_176 ok_bn_p36_185

private def t_bn_p36_187 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 124194006328837795⟩), (false, ⟨false, 111774661415671023⟩), (false, ⟨false, 108669825187379330⟩), (false, ⟨false, 107117407073233483⟩), (false, ⟨false, 106923354808965252⟩), (false, ⟨false, 106826328676831136⟩), (false, ⟨false, 106802072143797607⟩), (true, ⟨false, 24838689826333544⟩), (true, ⟨false, 12419344913166772⟩), (true, ⟨false, 9314508684875079⟩), (true, ⟨false, 7762090570729232⟩), (true, ⟨false, 6985881513656309⟩), (true, ⟨false, 6597776985119847⟩), (true, ⟨false, 6403724720851616⟩), (true, ⟨false, 6306698588717501⟩)], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p36_187 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_187 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_188 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13408612], [0, 0, 0, 13371057], [0, 0, 0, 13333502], [0, 0, 0, 13295947], [0, 0, 0, 13258391]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13258391], [0, 0, 0, 13220836], [0, 0, 0, 13183281], [0, 0, 0, 13145725], [0, 0, 0, 13108170]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p36_188 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_188 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_189 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_189 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_189 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_190 : SlimCountTreeJ := .split 0 t_bn_p36_188 t_bn_p36_189

private theorem ok_bn_p36_190 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_190 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_188 ok_bn_p36_189

private def t_bn_p36_191 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 104109594891793638⟩), (false, ⟨false, 103770003578272967⟩), (false, ⟨false, 103600207921512632⟩), (false, ⟨false, 103578983464417590⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3735504448727375⟩), (true, ⟨false, 3565708791967040⟩), (true, ⟨false, 3544484334871998⟩), (true, ⟨false, 3533872106324477⟩)], [(false, ⟨false, 103570734114882603⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_191 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_191 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_192 : SlimCountTreeJ := .split 4 t_bn_p36_190 t_bn_p36_191

private theorem ok_bn_p36_192 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_192 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_190 ok_bn_p36_191

private def t_bn_p36_193 : SlimCountTreeJ := .split 1 t_bn_p36_187 t_bn_p36_192

private theorem ok_bn_p36_193 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_193 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_187 ok_bn_p36_192

private def t_bn_p36_194 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13004863], [0, 0, 0, 12967308], [0, 0, 0, 12929753], [0, 0, 0, 12892198], [0, 0, 0, 12854642]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12854642], [0, 0, 0, 12817087], [0, 0, 0, 12779532], [0, 0, 0, 12741976], [0, 0, 0, 12704421]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 124194006328837795⟩), (false, ⟨false, 111774661415671023⟩), (false, ⟨false, 108669825187379330⟩), (false, ⟨false, 107117407073233483⟩), (false, ⟨false, 106923354808965252⟩), (false, ⟨false, 106826328676831136⟩), (false, ⟨false, 106802072143797607⟩), (true, ⟨false, 24838689826333544⟩), (true, ⟨false, 12419344913166772⟩), (true, ⟨false, 9314508684875079⟩), (true, ⟨false, 7762090570729232⟩), (true, ⟨false, 6985881513656309⟩), (true, ⟨false, 6597776985119847⟩), (true, ⟨false, 6403724720851616⟩), (true, ⟨false, 6306698588717501⟩)], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p36_194 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_194 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_195 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13108170], [0, 0, 0, 13070615], [0, 0, 0, 13033059], [0, 0, 0, 12995504], [0, 0, 0, 12957949]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12957949], [0, 0, 0, 12920393], [0, 0, 0, 12882838], [0, 0, 0, 12845283], [0, 0, 0, 12807727]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p36_195 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_195 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_196 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p36_196 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_196 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_197 : SlimCountTreeJ := .split 0 t_bn_p36_195 t_bn_p36_196

private theorem ok_bn_p36_197 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_197 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_195 ok_bn_p36_196

private def t_bn_p36_198 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 104109594891793638⟩), (false, ⟨false, 103770003578272967⟩), (false, ⟨false, 103600207921512632⟩), (false, ⟨false, 103578983464417590⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3735504448727375⟩), (true, ⟨false, 3565708791967040⟩), (true, ⟨false, 3544484334871998⟩), (true, ⟨false, 3533872106324477⟩)], [(false, ⟨false, 103570734114882603⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_198 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_198 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_199 : SlimCountTreeJ := .split 4 t_bn_p36_197 t_bn_p36_198

private theorem ok_bn_p36_199 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_199 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_197 ok_bn_p36_198

private def t_bn_p36_200 : SlimCountTreeJ := .split 1 t_bn_p36_194 t_bn_p36_199

private theorem ok_bn_p36_200 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_200 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_194 ok_bn_p36_199

private def t_bn_p36_201 : SlimCountTreeJ := .split 3 t_bn_p36_193 t_bn_p36_200

private theorem ok_bn_p36_201 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 64⟩, uShiftU := ⟨18, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_201 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_193 ok_bn_p36_200

private def t_bn_p36_202 : SlimCountTreeJ := .split 3 t_bn_p36_186 t_bn_p36_201

private theorem ok_bn_p36_202 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_202 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 64⟩, uShiftU := ⟨17, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 64⟩, uShiftU := ⟨18, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_186 ok_bn_p36_201

private def t_bn_p36_203 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 124194006328837795⟩), (false, ⟨false, 111774661415671023⟩), (false, ⟨false, 108669825187379330⟩), (false, ⟨false, 107117407073233483⟩), (false, ⟨false, 106923354808965252⟩), (false, ⟨false, 106826328676831136⟩), (false, ⟨false, 106802072143797607⟩), (true, ⟨false, 24838689826333544⟩), (true, ⟨false, 12419344913166772⟩), (true, ⟨false, 9314508684875079⟩), (true, ⟨false, 7762090570729232⟩), (true, ⟨false, 6985881513656309⟩), (true, ⟨false, 6597776985119847⟩), (true, ⟨false, 6403724720851616⟩), (true, ⟨false, 6306698588717501⟩)], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p36_203 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_203 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_204 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12807727], [0, 0, 0, 12770172], [0, 0, 0, 12732617], [0, 0, 0, 12695062], [0, 0, 0, 12657506]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩)))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12657506], [0, 0, 0, 12619951], [0, 0, 0, 12582396], [0, 0, 0, 12544840], [0, 0, 0, 12507285]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p36_204 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_204 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_205 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9369381], [0, 0, 0, 9341885], [0, 0, 0, 9314388], [0, 0, 0, 9286892], [0, 0, 0, 9259395]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12454359], [0, 0, 0, 12417375], [0, 0, 0, 12380391], [0, 0, 0, 12343406], [0, 0, 0, 12306422]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p36_205 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_205 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_206 : SlimCountTreeJ := .split 0 t_bn_p36_204 t_bn_p36_205

private theorem ok_bn_p36_206 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_206 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_204 ok_bn_p36_205

private def t_bn_p36_207 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 104109594891793638⟩), (false, ⟨false, 103770003578272967⟩), (false, ⟨false, 103600207921512632⟩), (false, ⟨false, 103578983464417590⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3735504448727375⟩), (true, ⟨false, 3565708791967040⟩), (true, ⟨false, 3544484334871998⟩), (true, ⟨false, 3533872106324477⟩)], [(false, ⟨false, 103570734114882603⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_207 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_207 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_208 : SlimCountTreeJ := .split 4 t_bn_p36_206 t_bn_p36_207

private theorem ok_bn_p36_208 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_208 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_206 ok_bn_p36_207

private def t_bn_p36_209 : SlimCountTreeJ := .split 1 t_bn_p36_203 t_bn_p36_208

private theorem ok_bn_p36_209 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_209 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_203 ok_bn_p36_208

private def t_bn_p36_210 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 124194006328837795⟩), (false, ⟨false, 111774661415671023⟩), (false, ⟨false, 108669825187379330⟩), (false, ⟨false, 107117407073233483⟩), (false, ⟨false, 106923354808965252⟩), (false, ⟨false, 106826328676831136⟩), (false, ⟨false, 106802072143797607⟩), (true, ⟨false, 24838689826333544⟩), (true, ⟨false, 12419344913166772⟩), (true, ⟨false, 9314508684875079⟩), (true, ⟨false, 7762090570729232⟩), (true, ⟨false, 6985881513656309⟩), (true, ⟨false, 6597776985119847⟩), (true, ⟨false, 6403724720851616⟩), (true, ⟨false, 6306698588717501⟩)], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p36_210 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_210 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_211 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12507285], [0, 0, 0, 12469730], [0, 0, 0, 12432174], [0, 0, 0, 12394619], [0, 0, 0, 12357064]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12357064], [0, 0, 0, 12319508], [0, 0, 0, 12281953], [0, 0, 0, 12244398], [0, 0, 0, 12206842]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p36_211 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_211 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_212 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12306422], [0, 0, 0, 12269438], [0, 0, 0, 12232454], [0, 0, 0, 12195470], [0, 0, 0, 12158486]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12158486], [0, 0, 0, 12121502], [0, 0, 0, 12084518], [0, 0, 0, 12047534], [0, 0, 0, 12010550]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p36_212 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_212 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_213 : SlimCountTreeJ := .split 0 t_bn_p36_211 t_bn_p36_212

private theorem ok_bn_p36_213 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_213 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_211 ok_bn_p36_212

private def t_bn_p36_214 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 104109594891793638⟩), (false, ⟨false, 103770003578272967⟩), (false, ⟨false, 103600207921512632⟩), (false, ⟨false, 103578983464417590⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3735504448727375⟩), (true, ⟨false, 3565708791967040⟩), (true, ⟨false, 3544484334871998⟩), (true, ⟨false, 3533872106324477⟩)], [(false, ⟨false, 103570734114882603⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_214 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_214 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_215 : SlimCountTreeJ := .split 4 t_bn_p36_213 t_bn_p36_214

private theorem ok_bn_p36_215 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_215 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_213 ok_bn_p36_214

private def t_bn_p36_216 : SlimCountTreeJ := .split 1 t_bn_p36_210 t_bn_p36_215

private theorem ok_bn_p36_216 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_216 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_210 ok_bn_p36_215

private def t_bn_p36_217 : SlimCountTreeJ := .split 3 t_bn_p36_209 t_bn_p36_216

private theorem ok_bn_p36_217 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨18, 64⟩, uShiftU := ⟨19, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_217 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_209 ok_bn_p36_216

private def t_bn_p36_218 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[(true, ⟨false, 95282910378480236⟩), (true, ⟨false, 79402425315400196⟩), (true, ⟨false, 75432304049630186⟩), (true, ⟨false, 73447243416745181⟩), (true, ⟨false, 72950978258523929⟩), (true, ⟨false, 72826911968968616⟩), (true, ⟨false, 72764878824190959⟩), (true, ⟨false, 72733862251802131⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 12368806], [0, 0, 0, 12294838], [0, 0, 0, 12220869], [0, 0, 0, 12146901], [0, 0, 0, 12072933]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 124194006328837795⟩), (false, ⟨false, 111774661415671023⟩), (false, ⟨false, 108669825187379330⟩), (false, ⟨false, 107117407073233483⟩), (false, ⟨false, 106923354808965252⟩), (false, ⟨false, 106826328676831136⟩), (false, ⟨false, 106802072143797607⟩), (true, ⟨false, 24838689826333544⟩), (true, ⟨false, 12419344913166772⟩), (true, ⟨false, 9314508684875079⟩), (true, ⟨false, 7762090570729232⟩), (true, ⟨false, 6985881513656309⟩), (true, ⟨false, 6597776985119847⟩), (true, ⟨false, 6403724720851616⟩), (true, ⟨false, 6306698588717501⟩)], [], (.coupledZero 10)⟩, [], [4, 6], 5, true⟩)))

private theorem ok_bn_p36_218 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_218 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_219 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12206842], [0, 0, 0, 12169287], [0, 0, 0, 12131732], [0, 0, 0, 12094176], [0, 0, 0, 12056621]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12056621], [0, 0, 0, 12019066], [0, 0, 0, 11981511], [0, 0, 0, 11943955], [0, 0, 0, 11906400]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p36_219 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_219 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_220 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12010550], [0, 0, 0, 11973566], [0, 0, 0, 11936582], [0, 0, 0, 11899598], [0, 0, 0, 11862614]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11862614], [0, 0, 0, 11825629], [0, 0, 0, 11788645], [0, 0, 0, 11751661], [0, 0, 0, 11714677]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p36_220 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_220 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_221 : SlimCountTreeJ := .split 0 t_bn_p36_219 t_bn_p36_220

private theorem ok_bn_p36_221 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_221 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_219 ok_bn_p36_220

private def t_bn_p36_222 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 104109594891793638⟩), (false, ⟨false, 103770003578272967⟩), (false, ⟨false, 103600207921512632⟩), (false, ⟨false, 103578983464417590⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3735504448727375⟩), (true, ⟨false, 3565708791967040⟩), (true, ⟨false, 3544484334871998⟩), (true, ⟨false, 3533872106324477⟩)], [(false, ⟨false, 103570734114882603⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_222 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_222 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_223 : SlimCountTreeJ := .split 4 t_bn_p36_221 t_bn_p36_222

private theorem ok_bn_p36_223 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_223 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_221 ok_bn_p36_222

private def t_bn_p36_224 : SlimCountTreeJ := .split 1 t_bn_p36_218 t_bn_p36_223

private theorem ok_bn_p36_224 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_224 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_218 ok_bn_p36_223

private def t_bn_p36_225 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 124194006328837795⟩), (false, ⟨false, 111774661415671023⟩), (false, ⟨false, 108669825187379330⟩), (false, ⟨false, 107117407073233483⟩), (false, ⟨false, 106923354808965252⟩), (false, ⟨false, 106826328676831136⟩), (false, ⟨false, 106802072143797607⟩), (true, ⟨false, 24838689826333544⟩), (true, ⟨false, 12419344913166772⟩), (true, ⟨false, 9314508684875079⟩), (true, ⟨false, 7762090570729232⟩), (true, ⟨false, 6985881513656309⟩), (true, ⟨false, 6597776985119847⟩), (true, ⟨false, 6403724720851616⟩), (true, ⟨false, 6306698588717501⟩)], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p36_225 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_225 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_226 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11906400], [0, 0, 0, 11868845], [0, 0, 0, 11831289], [0, 0, 0, 11793734], [0, 0, 0, 11756179]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(true, ⟨false, 46572673190948975⟩), (true, ⟨false, 45117277153731819⟩), (true, ⟨false, 44389579135123241⟩), (true, ⟨false, 44298616882797168⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 12321871], [0, 0, 0, 12284316], [0, 0, 0, 12246760], [0, 0, 0, 12209205], [0, 0, 0, 12171650]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩)) (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11756179], [0, 0, 0, 11718623], [0, 0, 0, 11681068], [0, 0, 0, 11643513], [0, 0, 0, 11605957]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p36_226 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_226 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_227 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 6, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p36_227 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_227 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_228 : SlimCountTreeJ := .split 0 t_bn_p36_226 t_bn_p36_227

private theorem ok_bn_p36_228 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_228 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_226 ok_bn_p36_227

private def t_bn_p36_229 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 104109594891793638⟩), (false, ⟨false, 103770003578272967⟩), (false, ⟨false, 103600207921512632⟩), (false, ⟨false, 103578983464417590⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3735504448727375⟩), (true, ⟨false, 3565708791967040⟩), (true, ⟨false, 3544484334871998⟩), (true, ⟨false, 3533872106324477⟩)], [(false, ⟨false, 103570734114882603⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_229 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_229 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_230 : SlimCountTreeJ := .split 4 t_bn_p36_228 t_bn_p36_229

private theorem ok_bn_p36_230 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_230 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_228 ok_bn_p36_229

private def t_bn_p36_231 : SlimCountTreeJ := .split 1 t_bn_p36_225 t_bn_p36_230

private theorem ok_bn_p36_231 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_231 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_225 ok_bn_p36_230

private def t_bn_p36_232 : SlimCountTreeJ := .split 3 t_bn_p36_224 t_bn_p36_231

private theorem ok_bn_p36_232 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 64⟩, uShiftU := ⟨20, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_232 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_224 ok_bn_p36_231

private def t_bn_p36_233 : SlimCountTreeJ := .split 3 t_bn_p36_217 t_bn_p36_232

private theorem ok_bn_p36_233 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_233 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨18, 64⟩, uShiftU := ⟨19, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 64⟩, uShiftU := ⟨20, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_217 ok_bn_p36_232

private def t_bn_p36_234 : SlimCountTreeJ := .split 3 t_bn_p36_202 t_bn_p36_233

private theorem ok_bn_p36_234 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_234 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_202 ok_bn_p36_233

private def t_bn_p36_235 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 3 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 117271726029011260⟩), (false, ⟨false, 109331483497471240⟩), (false, ⟨false, 107346422864586235⟩), (false, ⟨false, 106353892548143732⟩), (false, ⟨false, 106105759969033106⟩), (false, ⟨false, 106043726824255449⟩), (true, ⟨false, 95282910378480236⟩), (true, ⟨false, 79402425315400196⟩), (true, ⟨false, 75432304049630186⟩), (true, ⟨false, 73447243416745181⟩), (true, ⟨false, 72950978258523929⟩), (true, ⟨false, 72826911968968616⟩), (true, ⟨false, 72764878824190959⟩), (true, ⟨false, 72733862251802131⟩)], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 117271726029011260⟩), (false, ⟨false, 109331483497471240⟩), (false, ⟨false, 107346422864586235⟩), (false, ⟨false, 106353892548143732⟩), (false, ⟨false, 106105759969033106⟩), (false, ⟨false, 106043726824255449⟩), (true, ⟨false, 95282910378480236⟩), (true, ⟨false, 79402425315400196⟩), (true, ⟨false, 75432304049630186⟩), (true, ⟨false, 73447243416745181⟩), (true, ⟨false, 72950978258523929⟩), (true, ⟨false, 72826911968968616⟩), (true, ⟨false, 72764878824190959⟩), (true, ⟨false, 72733862251802131⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 117271726029011260⟩), (false, ⟨false, 109331483497471240⟩), (false, ⟨false, 107346422864586235⟩), (false, ⟨false, 106353892548143732⟩), (false, ⟨false, 106105759969033106⟩), (false, ⟨false, 106043726824255449⟩), (true, ⟨false, 95282910378480236⟩), (true, ⟨false, 79402425315400196⟩), (true, ⟨false, 75432304049630186⟩), (true, ⟨false, 73447243416745181⟩), (true, ⟨false, 72950978258523929⟩), (true, ⟨false, 72826911968968616⟩), (true, ⟨false, 72764878824190959⟩), (true, ⟨false, 72733862251802131⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p36_235 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_235 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_236 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) .leafJointInward)

private theorem ok_bn_p36_236 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_236 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_237 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 6, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))) (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 103430412264752297⟩), (false, ⟨false, 103090820951231626⟩), (false, ⟨false, 102921025294471291⟩), (false, ⟨false, 102836127466091123⟩), (false, ⟨false, 102793678551901039⟩), (false, ⟨false, 102772454094805997⟩), (false, ⟨false, 102761841866258476⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3395913135206705⟩), (true, ⟨false, 3056321821686034⟩), (true, ⟨false, 2886526164925699⟩), (true, ⟨false, 2865301707830657⟩), (true, ⟨false, 2854689479283136⟩)], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p36_237 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨40, 128⟩, uShiftU := ⟨41, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_237 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_238 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))) (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 103430412264752297⟩), (false, ⟨false, 103090820951231626⟩), (false, ⟨false, 102921025294471291⟩), (false, ⟨false, 102836127466091123⟩), (false, ⟨false, 102793678551901039⟩), (false, ⟨false, 102772454094805997⟩), (false, ⟨false, 102761841866258476⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3395913135206705⟩), (true, ⟨false, 3056321821686034⟩), (true, ⟨false, 2886526164925699⟩), (true, ⟨false, 2865301707830657⟩), (true, ⟨false, 2854689479283136⟩)], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p36_238 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨41, 128⟩, uShiftU := ⟨42, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_238 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_239 : SlimCountTreeJ := .split 3 t_bn_p36_237 t_bn_p36_238

private theorem ok_bn_p36_239 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_239 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨40, 128⟩, uShiftU := ⟨41, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨41, 128⟩, uShiftU := ⟨42, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_237 ok_bn_p36_238

private def t_bn_p36_240 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))) (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 103430412264752297⟩), (false, ⟨false, 103090820951231626⟩), (false, ⟨false, 102921025294471291⟩), (false, ⟨false, 102836127466091123⟩), (false, ⟨false, 102793678551901039⟩), (false, ⟨false, 102772454094805997⟩), (false, ⟨false, 102761841866258476⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3395913135206705⟩), (true, ⟨false, 3056321821686034⟩), (true, ⟨false, 2886526164925699⟩), (true, ⟨false, 2865301707830657⟩), (true, ⟨false, 2854689479283136⟩)], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p36_240 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨42, 128⟩, uShiftU := ⟨43, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_240 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_241 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))) (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 103430412264752297⟩), (false, ⟨false, 103090820951231626⟩), (false, ⟨false, 102921025294471291⟩), (false, ⟨false, 102836127466091123⟩), (false, ⟨false, 102793678551901039⟩), (false, ⟨false, 102772454094805997⟩), (false, ⟨false, 102761841866258476⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3395913135206705⟩), (true, ⟨false, 3056321821686034⟩), (true, ⟨false, 2886526164925699⟩), (true, ⟨false, 2865301707830657⟩), (true, ⟨false, 2854689479283136⟩)], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p36_241 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨43, 128⟩, uShiftU := ⟨44, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_241 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_242 : SlimCountTreeJ := .split 3 t_bn_p36_240 t_bn_p36_241

private theorem ok_bn_p36_242 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_242 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨42, 128⟩, uShiftU := ⟨43, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨43, 128⟩, uShiftU := ⟨44, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_240 ok_bn_p36_241

private def t_bn_p36_243 : SlimCountTreeJ := .split 3 t_bn_p36_239 t_bn_p36_242

private theorem ok_bn_p36_243 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_243 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_239 ok_bn_p36_242

private def t_bn_p36_244 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))) (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 103430412264752297⟩), (false, ⟨false, 103090820951231626⟩), (false, ⟨false, 102921025294471291⟩), (false, ⟨false, 102836127466091123⟩), (false, ⟨false, 102793678551901039⟩), (false, ⟨false, 102772454094805997⟩), (false, ⟨false, 102761841866258476⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3395913135206705⟩), (true, ⟨false, 3056321821686034⟩), (true, ⟨false, 2886526164925699⟩), (true, ⟨false, 2865301707830657⟩), (true, ⟨false, 2854689479283136⟩)], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p36_244 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨44, 128⟩, uShiftU := ⟨45, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_244 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_245 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))) (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 103430412264752297⟩), (false, ⟨false, 103090820951231626⟩), (false, ⟨false, 102921025294471291⟩), (false, ⟨false, 102836127466091123⟩), (false, ⟨false, 102793678551901039⟩), (false, ⟨false, 102772454094805997⟩), (false, ⟨false, 102761841866258476⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3395913135206705⟩), (true, ⟨false, 3056321821686034⟩), (true, ⟨false, 2886526164925699⟩), (true, ⟨false, 2865301707830657⟩), (true, ⟨false, 2854689479283136⟩)], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p36_245 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨45, 128⟩, uShiftU := ⟨46, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_245 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_246 : SlimCountTreeJ := .split 3 t_bn_p36_244 t_bn_p36_245

private theorem ok_bn_p36_246 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_246 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨44, 128⟩, uShiftU := ⟨45, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨45, 128⟩, uShiftU := ⟨46, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_244 ok_bn_p36_245

private def t_bn_p36_247 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))) (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 103430412264752297⟩), (false, ⟨false, 103090820951231626⟩), (false, ⟨false, 102921025294471291⟩), (false, ⟨false, 102836127466091123⟩), (false, ⟨false, 102793678551901039⟩), (false, ⟨false, 102772454094805997⟩), (false, ⟨false, 102761841866258476⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3395913135206705⟩), (true, ⟨false, 3056321821686034⟩), (true, ⟨false, 2886526164925699⟩), (true, ⟨false, 2865301707830657⟩), (true, ⟨false, 2854689479283136⟩)], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p36_247 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_247 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_248 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))) (.leaf ⟨⟨[(false, ⟨false, 121089160567827163⟩), (false, ⟨false, 110222238535165707⟩), (false, ⟨false, 104788777518834979⟩), (false, ⟨false, 103430412264752297⟩), (false, ⟨false, 103090820951231626⟩), (false, ⟨false, 102921025294471291⟩), (false, ⟨false, 102836127466091123⟩), (false, ⟨false, 102793678551901039⟩), (false, ⟨false, 102772454094805997⟩), (false, ⟨false, 102761841866258476⟩), (true, ⟨false, 21733844065322912⟩), (true, ⟨false, 10866922032661456⟩), (true, ⟨false, 5433461016330728⟩), (true, ⟨false, 4075095762248046⟩), (true, ⟨false, 3395913135206705⟩), (true, ⟨false, 3056321821686034⟩), (true, ⟨false, 2886526164925699⟩), (true, ⟨false, 2865301707830657⟩), (true, ⟨false, 2854689479283136⟩)], [], (.coupledZero 11)⟩, [], [4], 1, true⟩)))

private theorem ok_bn_p36_248 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_248 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_249 : SlimCountTreeJ := .split 3 t_bn_p36_247 t_bn_p36_248

private theorem ok_bn_p36_249 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_249 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_247 ok_bn_p36_248

private def t_bn_p36_250 : SlimCountTreeJ := .split 3 t_bn_p36_246 t_bn_p36_249

private theorem ok_bn_p36_250 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_250 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_246 ok_bn_p36_249

private def t_bn_p36_251 : SlimCountTreeJ := .split 3 t_bn_p36_243 t_bn_p36_250

private theorem ok_bn_p36_251 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_251 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_243 ok_bn_p36_250

private def t_bn_p36_252 : SlimCountTreeJ := .split 0 t_bn_p36_236 t_bn_p36_251

private theorem ok_bn_p36_252 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_252 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_236 ok_bn_p36_251

private def t_bn_p36_253 : SlimCountTreeJ := .split 1 t_bn_p36_235 t_bn_p36_252

private theorem ok_bn_p36_253 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_253 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4253688, 32000000⟩, lamU := ⟨4785399, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨4785399, 32000000⟩, lamU := ⟨5317110, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_235 ok_bn_p36_252

private def t_bn_p36_254 : SlimCountTreeJ := .split 3 t_bn_p36_234 t_bn_p36_253

private theorem ok_bn_p36_254 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_254 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_234 ok_bn_p36_253

private def t_bn_p36_255 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_255 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_255 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_256 : SlimCountTreeJ := .split 2 t_bn_p36_254 t_bn_p36_255

private theorem ok_bn_p36_256 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_256 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_254 ok_bn_p36_255

private def t_bn_p36_257 : SlimCountTreeJ := .split 0 t_bn_p36_175 t_bn_p36_256

private theorem ok_bn_p36_257 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_257 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_175 ok_bn_p36_256

private def t_bn_p36_258 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_258 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_85 spec_bn_p36 4
      { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_258 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_259 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 1906174], [0, 0, 1896393], [0, 0, 1886613], [0, 0, 1876833], [0, 0, 1867052]⟩)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p36_259 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_259 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_260 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 1867052], [0, 0, 1857272], [0, 0, 1847492], [0, 0, 1837711], [0, 0, 1827931]⟩)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p36_260 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_260 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_261 : SlimCountTreeJ := .split 3 t_bn_p36_259 t_bn_p36_260

private theorem ok_bn_p36_261 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 64⟩, uShiftU := ⟨17, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_261 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_259 ok_bn_p36_260

private def t_bn_p36_262 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 1827931], [0, 0, 1818150], [0, 0, 1808370], [0, 0, 1798590], [0, 0, 1788809]⟩)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p36_262 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_262 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_263 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 1788809], [0, 0, 1779029], [0, 0, 1769249], [0, 0, 1759468], [0, 0, 1749688]⟩)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p36_263 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_263 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_264 : SlimCountTreeJ := .split 3 t_bn_p36_262 t_bn_p36_263

private theorem ok_bn_p36_264 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 64⟩, uShiftU := ⟨18, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_264 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_262 ok_bn_p36_263

private def t_bn_p36_265 : SlimCountTreeJ := .split 3 t_bn_p36_261 t_bn_p36_264

private theorem ok_bn_p36_265 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_265 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 64⟩, uShiftU := ⟨17, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 64⟩, uShiftU := ⟨18, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_261 ok_bn_p36_264

private def t_bn_p36_266 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 1749688], [0, 0, 1739908], [0, 0, 1730127], [0, 0, 1720347], [0, 0, 1710567]⟩)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p36_266 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_266 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_267 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 1710567], [0, 0, 1700786], [0, 0, 1691006], [0, 0, 1681226], [0, 0, 1671445]⟩)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p36_267 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_267 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_268 : SlimCountTreeJ := .split 3 t_bn_p36_266 t_bn_p36_267

private theorem ok_bn_p36_268 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨18, 64⟩, uShiftU := ⟨19, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_268 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_266 ok_bn_p36_267

private def t_bn_p36_269 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 1671445], [0, 0, 1661665], [0, 0, 1651885], [0, 0, 1642104], [0, 0, 1632324]⟩)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p36_269 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_269 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_270 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.coupled 12 ⟨[0, 0, 2248303], [0, 0, 2234832], [0, 0, 2221361], [0, 0, 2207890], [0, 0, 2194419]⟩)⟩, [], [4, 6], 5, true⟩)))

private theorem ok_bn_p36_270 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_270 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_271 : SlimCountTreeJ := .split 3 t_bn_p36_269 t_bn_p36_270

private theorem ok_bn_p36_271 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 64⟩, uShiftU := ⟨20, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_271 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_269 ok_bn_p36_270

private def t_bn_p36_272 : SlimCountTreeJ := .split 3 t_bn_p36_268 t_bn_p36_271

private theorem ok_bn_p36_272 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_272 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨18, 64⟩, uShiftU := ⟨19, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 64⟩, uShiftU := ⟨20, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_268 ok_bn_p36_271

private def t_bn_p36_273 : SlimCountTreeJ := .split 3 t_bn_p36_265 t_bn_p36_272

private theorem ok_bn_p36_273 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_86 spec_bn_p36 4
      { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_273 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_265 ok_bn_p36_272

private def t_bn_p36_274 : SlimCountTreeJ := .split 0 t_bn_p36_258 t_bn_p36_273

private theorem ok_bn_p36_274 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_274 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨144, 400⟩, pU := ⟨145, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨145, 400⟩, pU := ⟨146, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_85_eq pc_bn_p36_86_eq ok_bn_p36_258 ok_bn_p36_273

private def t_bn_p36_275 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_275 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_275 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_276 : SlimCountTreeJ := .split 1 t_bn_p36_274 t_bn_p36_275

private theorem ok_bn_p36_276 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_276 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_274 ok_bn_p36_275

private def t_bn_p36_277 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 88427672539139849⟩), (false, ⟨false, 76381262396142608⟩), (false, ⟨false, 73369659860393297⟩), (false, ⟨false, 71863858592518642⟩), (false, ⟨false, 71110957958581314⟩), (true, ⟨false, 48185640571988963⟩), (true, ⟨false, 24092820285994481⟩), (true, ⟨false, 22587019018119825⟩), (true, ⟨false, 22210568701151161⟩), (true, ⟨false, 22116456121908995⟩), (true, ⟨false, 22069399832287912⟩)], [(false, ⟨false, 71095885240812060⟩)], (.coupledZero 13)⟩, [], [4], 5, true⟩)) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p36_277 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_277 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_278 : SlimCountTreeJ := .split 3 t_bn_p36_276 t_bn_p36_277

private theorem ok_bn_p36_278 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_278 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_276 ok_bn_p36_277

private def t_bn_p36_279 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_279 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_279 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_280 : SlimCountTreeJ := .split 2 t_bn_p36_278 t_bn_p36_279

private theorem ok_bn_p36_280 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_280 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_278 ok_bn_p36_279

private def t_bn_p36_281 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_281 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨64, 256⟩, uShiftU := ⟨65, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_281 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_282 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_282 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨65, 256⟩, uShiftU := ⟨66, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_282 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_283 : SlimCountTreeJ := .split 3 t_bn_p36_281 t_bn_p36_282

private theorem ok_bn_p36_283 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_283 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨64, 256⟩, uShiftU := ⟨65, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨65, 256⟩, uShiftU := ⟨66, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_281 ok_bn_p36_282

private def t_bn_p36_284 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_284 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_284 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_285 : SlimCountTreeJ := .split 0 t_bn_p36_283 t_bn_p36_284

private theorem ok_bn_p36_285 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_285 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_283 ok_bn_p36_284

private def t_bn_p36_286 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 117984314806816531⟩), (false, ⟨false, 108669815654660391⟩), (false, ⟨false, 104012566078582321⟩), (false, ⟨false, 101683941290543286⟩), (false, ⟨false, 100519628896523768⟩), (false, ⟨false, 100228550798018888⟩), (false, ⟨false, 100219454607440610⟩), (true, ⟨false, 18628998304312280⟩), (true, ⟨false, 9314499152156140⟩), (true, ⟨false, 4657249576078070⟩), (true, ⟨false, 2328624788039035⟩), (true, ⟨false, 1164312394019517⟩), (true, ⟨false, 873234295514637⟩), (true, ⟨false, 727695246262197⟩), (true, ⟨false, 718599055683919⟩)], [(false, ⟨false, 100219032665006559⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_286 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_286 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_287 : SlimCountTreeJ := .split 4 t_bn_p36_285 t_bn_p36_286

private theorem ok_bn_p36_287 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_287 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_285 ok_bn_p36_286

private def t_bn_p36_288 : SlimCountTreeJ :=
  (.split 4 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_288 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_288 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_289 : SlimCountTreeJ := .split 1 t_bn_p36_287 t_bn_p36_288

private theorem ok_bn_p36_289 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_289 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_287 ok_bn_p36_288

private def t_bn_p36_290 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_290 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨66, 256⟩, uShiftU := ⟨67, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_290 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_291 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_291 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨67, 256⟩, uShiftU := ⟨68, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_291 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_292 : SlimCountTreeJ := .split 3 t_bn_p36_290 t_bn_p36_291

private theorem ok_bn_p36_292 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_292 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨66, 256⟩, uShiftU := ⟨67, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨67, 256⟩, uShiftU := ⟨68, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_290 ok_bn_p36_291

private def t_bn_p36_293 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_293 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_293 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_294 : SlimCountTreeJ := .split 0 t_bn_p36_292 t_bn_p36_293

private theorem ok_bn_p36_294 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_294 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_292 ok_bn_p36_293

private def t_bn_p36_295 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 117984314806816531⟩), (false, ⟨false, 108669815654660391⟩), (false, ⟨false, 104012566078582321⟩), (false, ⟨false, 101683941290543286⟩), (false, ⟨false, 100519628896523768⟩), (false, ⟨false, 100228550798018888⟩), (false, ⟨false, 100219454607440610⟩), (true, ⟨false, 18628998304312280⟩), (true, ⟨false, 9314499152156140⟩), (true, ⟨false, 4657249576078070⟩), (true, ⟨false, 2328624788039035⟩), (true, ⟨false, 1164312394019517⟩), (true, ⟨false, 873234295514637⟩), (true, ⟨false, 727695246262197⟩), (true, ⟨false, 718599055683919⟩)], [(false, ⟨false, 100219032665006559⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_295 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_295 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_296 : SlimCountTreeJ := .split 4 t_bn_p36_294 t_bn_p36_295

private theorem ok_bn_p36_296 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_296 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_294 ok_bn_p36_295

private def t_bn_p36_297 : SlimCountTreeJ :=
  (.split 4 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_297 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_297 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_298 : SlimCountTreeJ := .split 1 t_bn_p36_296 t_bn_p36_297

private theorem ok_bn_p36_298 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_298 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_296 ok_bn_p36_297

private def t_bn_p36_299 : SlimCountTreeJ := .split 3 t_bn_p36_289 t_bn_p36_298

private theorem ok_bn_p36_299 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 64⟩, uShiftU := ⟨17, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_299 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 128⟩, uShiftU := ⟨33, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 128⟩, uShiftU := ⟨34, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_289 ok_bn_p36_298

private def t_bn_p36_300 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_300 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨68, 256⟩, uShiftU := ⟨69, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_300 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_301 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_301 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨69, 256⟩, uShiftU := ⟨70, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_301 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_302 : SlimCountTreeJ := .split 3 t_bn_p36_300 t_bn_p36_301

private theorem ok_bn_p36_302 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_302 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨68, 256⟩, uShiftU := ⟨69, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨69, 256⟩, uShiftU := ⟨70, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_300 ok_bn_p36_301

private def t_bn_p36_303 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_303 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_303 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_304 : SlimCountTreeJ := .split 0 t_bn_p36_302 t_bn_p36_303

private theorem ok_bn_p36_304 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_304 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_302 ok_bn_p36_303

private def t_bn_p36_305 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 117984314806816531⟩), (false, ⟨false, 108669815654660391⟩), (false, ⟨false, 104012566078582321⟩), (false, ⟨false, 101683941290543286⟩), (false, ⟨false, 100519628896523768⟩), (false, ⟨false, 100228550798018888⟩), (false, ⟨false, 100219454607440610⟩), (true, ⟨false, 18628998304312280⟩), (true, ⟨false, 9314499152156140⟩), (true, ⟨false, 4657249576078070⟩), (true, ⟨false, 2328624788039035⟩), (true, ⟨false, 1164312394019517⟩), (true, ⟨false, 873234295514637⟩), (true, ⟨false, 727695246262197⟩), (true, ⟨false, 718599055683919⟩)], [(false, ⟨false, 100219032665006559⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_305 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_305 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_306 : SlimCountTreeJ := .split 4 t_bn_p36_304 t_bn_p36_305

private theorem ok_bn_p36_306 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_306 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_304 ok_bn_p36_305

private def t_bn_p36_307 : SlimCountTreeJ :=
  (.split 4 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_307 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_307 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_308 : SlimCountTreeJ := .split 1 t_bn_p36_306 t_bn_p36_307

private theorem ok_bn_p36_308 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_308 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_306 ok_bn_p36_307

private def t_bn_p36_309 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_309 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨70, 256⟩, uShiftU := ⟨71, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_309 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_310 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_310 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨71, 256⟩, uShiftU := ⟨72, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_310 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_311 : SlimCountTreeJ := .split 3 t_bn_p36_309 t_bn_p36_310

private theorem ok_bn_p36_311 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_311 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨70, 256⟩, uShiftU := ⟨71, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨71, 256⟩, uShiftU := ⟨72, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_309 ok_bn_p36_310

private def t_bn_p36_312 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12854338], [0, 0, 0, 12817354], [0, 0, 0, 12780370], [0, 0, 0, 12743386], [0, 0, 0, 12706402]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p36_312 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_312 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_313 : SlimCountTreeJ := .split 0 t_bn_p36_311 t_bn_p36_312

private theorem ok_bn_p36_313 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_313 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_311 ok_bn_p36_312

private def t_bn_p36_314 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 117984314806816531⟩), (false, ⟨false, 108669815654660391⟩), (false, ⟨false, 104012566078582321⟩), (false, ⟨false, 101683941290543286⟩), (false, ⟨false, 100519628896523768⟩), (false, ⟨false, 100228550798018888⟩), (false, ⟨false, 100219454607440610⟩), (true, ⟨false, 18628998304312280⟩), (true, ⟨false, 9314499152156140⟩), (true, ⟨false, 4657249576078070⟩), (true, ⟨false, 2328624788039035⟩), (true, ⟨false, 1164312394019517⟩), (true, ⟨false, 873234295514637⟩), (true, ⟨false, 727695246262197⟩), (true, ⟨false, 718599055683919⟩)], [(false, ⟨false, 100219032665006559⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_314 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_314 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_315 : SlimCountTreeJ := .split 4 t_bn_p36_313 t_bn_p36_314

private theorem ok_bn_p36_315 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_315 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_313 ok_bn_p36_314

private def t_bn_p36_316 : SlimCountTreeJ :=
  (.split 4 (.split 0 .leafJointInward (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_316 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_316 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_317 : SlimCountTreeJ := .split 1 t_bn_p36_315 t_bn_p36_316

private theorem ok_bn_p36_317 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_317 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_315 ok_bn_p36_316

private def t_bn_p36_318 : SlimCountTreeJ := .split 3 t_bn_p36_308 t_bn_p36_317

private theorem ok_bn_p36_318 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 64⟩, uShiftU := ⟨18, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_318 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨34, 128⟩, uShiftU := ⟨35, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨35, 128⟩, uShiftU := ⟨36, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_308 ok_bn_p36_317

private def t_bn_p36_319 : SlimCountTreeJ := .split 3 t_bn_p36_299 t_bn_p36_318

private theorem ok_bn_p36_319 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_319 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 64⟩, uShiftU := ⟨17, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 64⟩, uShiftU := ⟨18, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_299 ok_bn_p36_318

private def t_bn_p36_320 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩)))))

private theorem ok_bn_p36_320 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨72, 256⟩, uShiftU := ⟨73, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_320 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_321 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 6, true⟩)))))

private theorem ok_bn_p36_321 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨73, 256⟩, uShiftU := ⟨74, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_321 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_322 : SlimCountTreeJ := .split 3 t_bn_p36_320 t_bn_p36_321

private theorem ok_bn_p36_322 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_322 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨72, 256⟩, uShiftU := ⟨73, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨73, 256⟩, uShiftU := ⟨74, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_320 ok_bn_p36_321

private def t_bn_p36_323 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12704005], [0, 0, 0, 12667021], [0, 0, 0, 12630037], [0, 0, 0, 12593053], [0, 0, 0, 12556069]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p36_323 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨72, 256⟩, uShiftU := ⟨73, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_323 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_324 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12556069], [0, 0, 0, 12519085], [0, 0, 0, 12482101], [0, 0, 0, 12445116], [0, 0, 0, 12408132]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p36_324 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨73, 256⟩, uShiftU := ⟨74, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_324 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_325 : SlimCountTreeJ := .split 3 t_bn_p36_323 t_bn_p36_324

private theorem ok_bn_p36_325 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_325 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨72, 256⟩, uShiftU := ⟨73, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨73, 256⟩, uShiftU := ⟨74, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_323 ok_bn_p36_324

private def t_bn_p36_326 : SlimCountTreeJ := .split 0 t_bn_p36_322 t_bn_p36_325

private theorem ok_bn_p36_326 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_326 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_322 ok_bn_p36_325

private def t_bn_p36_327 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 117984314806816531⟩), (false, ⟨false, 108669815654660391⟩), (false, ⟨false, 104012566078582321⟩), (false, ⟨false, 101683941290543286⟩), (false, ⟨false, 100519628896523768⟩), (false, ⟨false, 100228550798018888⟩), (false, ⟨false, 100219454607440610⟩), (true, ⟨false, 18628998304312280⟩), (true, ⟨false, 9314499152156140⟩), (true, ⟨false, 4657249576078070⟩), (true, ⟨false, 2328624788039035⟩), (true, ⟨false, 1164312394019517⟩), (true, ⟨false, 873234295514637⟩), (true, ⟨false, 727695246262197⟩), (true, ⟨false, 718599055683919⟩)], [(false, ⟨false, 100219032665006559⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_327 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_327 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_328 : SlimCountTreeJ := .split 4 t_bn_p36_326 t_bn_p36_327

private theorem ok_bn_p36_328 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_328 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_326 ok_bn_p36_327

private def t_bn_p36_329 : SlimCountTreeJ :=
  (.split 4 (.split 0 .leafJointInward (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_329 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_329 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_330 : SlimCountTreeJ := .split 1 t_bn_p36_328 t_bn_p36_329

private theorem ok_bn_p36_330 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_330 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_328 ok_bn_p36_329

private def t_bn_p36_331 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p36_331 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨74, 256⟩, uShiftU := ⟨75, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_331 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_332 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p36_332 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨75, 256⟩, uShiftU := ⟨76, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_332 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_333 : SlimCountTreeJ := .split 3 t_bn_p36_331 t_bn_p36_332

private theorem ok_bn_p36_333 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_333 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨74, 256⟩, uShiftU := ⟨75, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨75, 256⟩, uShiftU := ⟨76, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_331 ok_bn_p36_332

private def t_bn_p36_334 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12408132], [0, 0, 0, 12371148], [0, 0, 0, 12334164], [0, 0, 0, 12297180], [0, 0, 0, 12260196]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_334 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨74, 256⟩, uShiftU := ⟨75, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_334 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_335 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12260196], [0, 0, 0, 12223212], [0, 0, 0, 12186228], [0, 0, 0, 12149244], [0, 0, 0, 12112260]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_335 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨75, 256⟩, uShiftU := ⟨76, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_335 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_336 : SlimCountTreeJ := .split 3 t_bn_p36_334 t_bn_p36_335

private theorem ok_bn_p36_336 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_336 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨74, 256⟩, uShiftU := ⟨75, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨75, 256⟩, uShiftU := ⟨76, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_334 ok_bn_p36_335

private def t_bn_p36_337 : SlimCountTreeJ := .split 0 t_bn_p36_333 t_bn_p36_336

private theorem ok_bn_p36_337 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_337 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_333 ok_bn_p36_336

private def t_bn_p36_338 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 117984314806816531⟩), (false, ⟨false, 108669815654660391⟩), (false, ⟨false, 104012566078582321⟩), (false, ⟨false, 101683941290543286⟩), (false, ⟨false, 100519628896523768⟩), (false, ⟨false, 100228550798018888⟩), (false, ⟨false, 100219454607440610⟩), (true, ⟨false, 18628998304312280⟩), (true, ⟨false, 9314499152156140⟩), (true, ⟨false, 4657249576078070⟩), (true, ⟨false, 2328624788039035⟩), (true, ⟨false, 1164312394019517⟩), (true, ⟨false, 873234295514637⟩), (true, ⟨false, 727695246262197⟩), (true, ⟨false, 718599055683919⟩)], [(false, ⟨false, 100219032665006559⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_338 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_338 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_339 : SlimCountTreeJ := .split 4 t_bn_p36_337 t_bn_p36_338

private theorem ok_bn_p36_339 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_339 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_337 ok_bn_p36_338

private def t_bn_p36_340 : SlimCountTreeJ :=
  (.split 4 (.split 0 .leafJointInward (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_340 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_340 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_341 : SlimCountTreeJ := .split 1 t_bn_p36_339 t_bn_p36_340

private theorem ok_bn_p36_341 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_341 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_339 ok_bn_p36_340

private def t_bn_p36_342 : SlimCountTreeJ := .split 3 t_bn_p36_330 t_bn_p36_341

private theorem ok_bn_p36_342 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨18, 64⟩, uShiftU := ⟨19, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_342 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨36, 128⟩, uShiftU := ⟨37, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨37, 128⟩, uShiftU := ⟨38, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_330 ok_bn_p36_341

private def t_bn_p36_343 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p36_343 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨76, 256⟩, uShiftU := ⟨77, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_343 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_344 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p36_344 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨77, 256⟩, uShiftU := ⟨78, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_344 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_345 : SlimCountTreeJ := .split 3 t_bn_p36_343 t_bn_p36_344

private theorem ok_bn_p36_345 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_345 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨76, 256⟩, uShiftU := ⟨77, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨77, 256⟩, uShiftU := ⟨78, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_343 ok_bn_p36_344

private def t_bn_p36_346 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12112260], [0, 0, 0, 12075276], [0, 0, 0, 12038292], [0, 0, 0, 12001308], [0, 0, 0, 11964324]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_346 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨76, 256⟩, uShiftU := ⟨77, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_346 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_347 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11964324], [0, 0, 0, 11927339], [0, 0, 0, 11890355], [0, 0, 0, 11853371], [0, 0, 0, 11816387]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_347 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨77, 256⟩, uShiftU := ⟨78, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_347 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_348 : SlimCountTreeJ := .split 3 t_bn_p36_346 t_bn_p36_347

private theorem ok_bn_p36_348 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_348 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨76, 256⟩, uShiftU := ⟨77, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨77, 256⟩, uShiftU := ⟨78, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_346 ok_bn_p36_347

private def t_bn_p36_349 : SlimCountTreeJ := .split 0 t_bn_p36_345 t_bn_p36_348

private theorem ok_bn_p36_349 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_349 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_345 ok_bn_p36_348

private def t_bn_p36_350 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 117984314806816531⟩), (false, ⟨false, 108669815654660391⟩), (false, ⟨false, 104012566078582321⟩), (false, ⟨false, 101683941290543286⟩), (false, ⟨false, 100519628896523768⟩), (false, ⟨false, 100228550798018888⟩), (false, ⟨false, 100219454607440610⟩), (true, ⟨false, 18628998304312280⟩), (true, ⟨false, 9314499152156140⟩), (true, ⟨false, 4657249576078070⟩), (true, ⟨false, 2328624788039035⟩), (true, ⟨false, 1164312394019517⟩), (true, ⟨false, 873234295514637⟩), (true, ⟨false, 727695246262197⟩), (true, ⟨false, 718599055683919⟩)], [(false, ⟨false, 100219032665006559⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_350 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_350 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_351 : SlimCountTreeJ := .split 4 t_bn_p36_349 t_bn_p36_350

private theorem ok_bn_p36_351 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_351 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_349 ok_bn_p36_350

private def t_bn_p36_352 : SlimCountTreeJ :=
  (.split 4 (.split 0 .leafJointInward (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 1647265], [0, 0, 1637745], [0, 0, 1628225], [0, 0, 1618705], [0, 0, 1609185]⟩)⟩, [], [2, 3, 4, 6, 8], 5, true⟩)))

private theorem ok_bn_p36_352 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_352 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_353 : SlimCountTreeJ := .split 1 t_bn_p36_351 t_bn_p36_352

private theorem ok_bn_p36_353 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_353 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_351 ok_bn_p36_352

private def t_bn_p36_354 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p36_354 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨78, 256⟩, uShiftU := ⟨79, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_354 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_355 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p36_355 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨79, 256⟩, uShiftU := ⟨80, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_355 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_356 : SlimCountTreeJ := .split 3 t_bn_p36_354 t_bn_p36_355

private theorem ok_bn_p36_356 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_356 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨78, 256⟩, uShiftU := ⟨79, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨79, 256⟩, uShiftU := ⟨80, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_354 ok_bn_p36_355

private def t_bn_p36_357 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11816387], [0, 0, 0, 11779403], [0, 0, 0, 11742419], [0, 0, 0, 11705435], [0, 0, 0, 11668451]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_357 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨78, 256⟩, uShiftU := ⟨79, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_357 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_358 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11668451], [0, 0, 0, 11631467], [0, 0, 0, 11594483], [0, 0, 0, 11557499], [0, 0, 0, 11520515]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_358 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨79, 256⟩, uShiftU := ⟨80, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_358 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_359 : SlimCountTreeJ := .split 3 t_bn_p36_357 t_bn_p36_358

private theorem ok_bn_p36_359 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_359 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨78, 256⟩, uShiftU := ⟨79, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨79, 256⟩, uShiftU := ⟨80, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_357 ok_bn_p36_358

private def t_bn_p36_360 : SlimCountTreeJ := .split 0 t_bn_p36_356 t_bn_p36_359

private theorem ok_bn_p36_360 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_360 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_356 ok_bn_p36_359

private def t_bn_p36_361 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 117984314806816531⟩), (false, ⟨false, 108669815654660391⟩), (false, ⟨false, 104012566078582321⟩), (false, ⟨false, 101683941290543286⟩), (false, ⟨false, 100519628896523768⟩), (false, ⟨false, 100228550798018888⟩), (false, ⟨false, 100219454607440610⟩), (true, ⟨false, 18628998304312280⟩), (true, ⟨false, 9314499152156140⟩), (true, ⟨false, 4657249576078070⟩), (true, ⟨false, 2328624788039035⟩), (true, ⟨false, 1164312394019517⟩), (true, ⟨false, 873234295514637⟩), (true, ⟨false, 727695246262197⟩), (true, ⟨false, 718599055683919⟩)], [(false, ⟨false, 100219032665006559⟩)], (.coupledZero 11)⟩, [], [4, 6], 5, true⟩))

private theorem ok_bn_p36_361 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_361 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_362 : SlimCountTreeJ := .split 4 t_bn_p36_360 t_bn_p36_361

private theorem ok_bn_p36_362 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_362 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_360 ok_bn_p36_361

private def t_bn_p36_363 : SlimCountTreeJ :=
  (.split 4 (.split 0 .leafJointInward (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 1609185], [0, 0, 1599665], [0, 0, 1590145], [0, 0, 1580625], [0, 0, 1571105]⟩)⟩, [], [2, 3, 4, 6, 8], 5, true⟩)))

private theorem ok_bn_p36_363 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_363 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_364 : SlimCountTreeJ := .split 1 t_bn_p36_362 t_bn_p36_363

private theorem ok_bn_p36_364 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_364 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_362 ok_bn_p36_363

private def t_bn_p36_365 : SlimCountTreeJ := .split 3 t_bn_p36_353 t_bn_p36_364

private theorem ok_bn_p36_365 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 64⟩, uShiftU := ⟨20, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_365 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨38, 128⟩, uShiftU := ⟨39, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨39, 128⟩, uShiftU := ⟨40, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_353 ok_bn_p36_364

private def t_bn_p36_366 : SlimCountTreeJ := .split 3 t_bn_p36_342 t_bn_p36_365

private theorem ok_bn_p36_366 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_366 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨18, 64⟩, uShiftU := ⟨19, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨19, 64⟩, uShiftU := ⟨20, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_342 ok_bn_p36_365

private def t_bn_p36_367 : SlimCountTreeJ := .split 3 t_bn_p36_319 t_bn_p36_366

private theorem ok_bn_p36_367 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_367 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_319 ok_bn_p36_366

private def t_bn_p36_368 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 88573772568038509⟩), (false, ⟨false, 76563887432265933⟩), (false, ⟨false, 73561416148322789⟩), (false, ⟨false, 72060180506351217⟩), (false, ⟨false, 71872526051104770⟩), (true, ⟨false, 48039540543090303⟩), (true, ⟨false, 24019770271545151⟩), (true, ⟨false, 22518534629573579⟩), (true, ⟨false, 22495077822667773⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) .leafJointInward)

private theorem ok_bn_p36_368 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_368 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_369 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11520515], [0, 0, 0, 11483531], [0, 0, 0, 11446547], [0, 0, 0, 11409563], [0, 0, 0, 11372578]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_369 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨80, 256⟩, uShiftU := ⟨81, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_369 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_370 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11372578], [0, 0, 0, 11335594], [0, 0, 0, 11298610], [0, 0, 0, 11261626], [0, 0, 0, 11224642]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_370 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨81, 256⟩, uShiftU := ⟨82, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_370 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_371 : SlimCountTreeJ := .split 3 t_bn_p36_369 t_bn_p36_370

private theorem ok_bn_p36_371 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨40, 128⟩, uShiftU := ⟨41, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_371 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨80, 256⟩, uShiftU := ⟨81, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨81, 256⟩, uShiftU := ⟨82, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_369 ok_bn_p36_370

private def t_bn_p36_372 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 117984314806816531⟩), (false, ⟨false, 108669815654660391⟩), (false, ⟨false, 104012566078582321⟩), (false, ⟨false, 101683941290543286⟩), (false, ⟨false, 100519628896523768⟩), (false, ⟨false, 99937472699514009⟩), (false, ⟨false, 99646394601009130⟩), (false, ⟨false, 99500855551756690⟩), (false, ⟨false, 99428086027130470⟩), (false, ⟨false, 99391701264817360⟩), (false, ⟨false, 99373508883660805⟩), (false, ⟨false, 99364412693082528⟩), (true, ⟨false, 18628998304312280⟩), (true, ⟨false, 9314499152156140⟩), (true, ⟨false, 4657249576078070⟩), (true, ⟨false, 2328624788039035⟩), (true, ⟨false, 1164312394019517⟩), (true, ⟨false, 582156197009758⟩), (true, ⟨false, 291078098504879⟩), (true, ⟨false, 145539049252439⟩), (true, ⟨false, 72769524626219⟩), (true, ⟨false, 36384762313109⟩), (true, ⟨false, 18192381156554⟩), (true, ⟨false, 9096190578277⟩)], [(false, ⟨false, 99362138645437958⟩), (false, ⟨false, 99361001621615673⟩), (false, ⟨false, 99360717365660102⟩), (false, ⟨false, 99360646301671209⟩), (false, ⟨false, 99360610769676762⟩), (false, ⟨false, 99360593003679539⟩), (false, ⟨false, 99360584120680927⟩), (false, ⟨false, 99360579679181621⟩), (false, ⟨false, 99360577458431968⟩), (true, ⟨false, 6822142933707⟩), (true, ⟨false, 5685119111422⟩), (true, ⟨false, 5116607200280⟩), (true, ⟨false, 4832351244709⟩), (true, ⟨false, 4796819250262⟩), (true, ⟨false, 4779053253039⟩), (true, ⟨false, 4770170254427⟩), (true, ⟨false, 4765728755121⟩), (false, ⟨false, 99360576174018899⟩), (true, ⟨false, 4764565247124⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_372 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨40, 128⟩, uShiftU := ⟨41, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_372 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_373 : SlimCountTreeJ := .split 4 t_bn_p36_371 t_bn_p36_372

private theorem ok_bn_p36_373 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨40, 128⟩, uShiftU := ⟨41, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_373 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨40, 128⟩, uShiftU := ⟨41, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨40, 128⟩, uShiftU := ⟨41, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_371 ok_bn_p36_372

private def t_bn_p36_374 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11224642], [0, 0, 0, 11187658], [0, 0, 0, 11150674], [0, 0, 0, 11113690], [0, 0, 0, 11076706]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_374 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨82, 256⟩, uShiftU := ⟨83, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_374 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_375 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11076706], [0, 0, 0, 11039722], [0, 0, 0, 11002738], [0, 0, 0, 10965754], [0, 0, 0, 10928770]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_375 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨83, 256⟩, uShiftU := ⟨84, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_375 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_376 : SlimCountTreeJ := .split 3 t_bn_p36_374 t_bn_p36_375

private theorem ok_bn_p36_376 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨41, 128⟩, uShiftU := ⟨42, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_376 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨82, 256⟩, uShiftU := ⟨83, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨83, 256⟩, uShiftU := ⟨84, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_374 ok_bn_p36_375

private def t_bn_p36_377 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 117984314806816531⟩), (false, ⟨false, 108669815654660391⟩), (false, ⟨false, 104012566078582321⟩), (false, ⟨false, 101683941290543286⟩), (false, ⟨false, 100519628896523768⟩), (false, ⟨false, 99937472699514009⟩), (false, ⟨false, 99646394601009130⟩), (false, ⟨false, 99500855551756690⟩), (false, ⟨false, 99428086027130470⟩), (false, ⟨false, 99391701264817360⟩), (false, ⟨false, 99373508883660805⟩), (false, ⟨false, 99364412693082528⟩), (true, ⟨false, 18628998304312280⟩), (true, ⟨false, 9314499152156140⟩), (true, ⟨false, 4657249576078070⟩), (true, ⟨false, 2328624788039035⟩), (true, ⟨false, 1164312394019517⟩), (true, ⟨false, 582156197009758⟩), (true, ⟨false, 291078098504879⟩), (true, ⟨false, 145539049252439⟩), (true, ⟨false, 72769524626219⟩), (true, ⟨false, 36384762313109⟩), (true, ⟨false, 18192381156554⟩), (true, ⟨false, 9096190578277⟩)], [(false, ⟨false, 99362138645437958⟩), (false, ⟨false, 99361001621615673⟩), (false, ⟨false, 99360717365660102⟩), (false, ⟨false, 99360646301671209⟩), (false, ⟨false, 99360610769676762⟩), (false, ⟨false, 99360593003679539⟩), (false, ⟨false, 99360584120680927⟩), (false, ⟨false, 99360579679181621⟩), (false, ⟨false, 99360577458431968⟩), (true, ⟨false, 6822142933707⟩), (true, ⟨false, 5685119111422⟩), (true, ⟨false, 5116607200280⟩), (true, ⟨false, 4832351244709⟩), (true, ⟨false, 4796819250262⟩), (true, ⟨false, 4779053253039⟩), (true, ⟨false, 4770170254427⟩), (true, ⟨false, 4765728755121⟩), (false, ⟨false, 99360576174018899⟩), (true, ⟨false, 4764565247124⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_377 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨41, 128⟩, uShiftU := ⟨42, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_377 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_378 : SlimCountTreeJ := .split 4 t_bn_p36_376 t_bn_p36_377

private theorem ok_bn_p36_378 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨41, 128⟩, uShiftU := ⟨42, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_378 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨41, 128⟩, uShiftU := ⟨42, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨41, 128⟩, uShiftU := ⟨42, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_376 ok_bn_p36_377

private def t_bn_p36_379 : SlimCountTreeJ := .split 3 t_bn_p36_373 t_bn_p36_378

private theorem ok_bn_p36_379 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_379 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨40, 128⟩, uShiftU := ⟨41, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨41, 128⟩, uShiftU := ⟨42, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_373 ok_bn_p36_378

private def t_bn_p36_380 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10928770], [0, 0, 0, 10891786], [0, 0, 0, 10854801], [0, 0, 0, 10817817], [0, 0, 0, 10780833]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_380 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨84, 256⟩, uShiftU := ⟨85, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_380 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_381 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10780833], [0, 0, 0, 10743849], [0, 0, 0, 10706865], [0, 0, 0, 10669881], [0, 0, 0, 10632897]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_381 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨85, 256⟩, uShiftU := ⟨86, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_381 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_382 : SlimCountTreeJ := .split 3 t_bn_p36_380 t_bn_p36_381

private theorem ok_bn_p36_382 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨42, 128⟩, uShiftU := ⟨43, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_382 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨84, 256⟩, uShiftU := ⟨85, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨85, 256⟩, uShiftU := ⟨86, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_380 ok_bn_p36_381

private def t_bn_p36_383 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[(false, ⟨false, 117984314806816531⟩), (false, ⟨false, 108669815654660391⟩), (false, ⟨false, 104012566078582321⟩), (false, ⟨false, 101683941290543286⟩), (false, ⟨false, 100519628896523768⟩), (false, ⟨false, 99937472699514009⟩), (false, ⟨false, 99646394601009130⟩), (false, ⟨false, 99500855551756690⟩), (false, ⟨false, 99428086027130470⟩), (false, ⟨false, 99391701264817360⟩), (false, ⟨false, 99373508883660805⟩), (false, ⟨false, 99364412693082528⟩), (true, ⟨false, 18628998304312280⟩), (true, ⟨false, 9314499152156140⟩), (true, ⟨false, 4657249576078070⟩), (true, ⟨false, 2328624788039035⟩), (true, ⟨false, 1164312394019517⟩), (true, ⟨false, 582156197009758⟩), (true, ⟨false, 291078098504879⟩), (true, ⟨false, 145539049252439⟩), (true, ⟨false, 72769524626219⟩), (true, ⟨false, 36384762313109⟩), (true, ⟨false, 18192381156554⟩), (true, ⟨false, 9096190578277⟩)], [(false, ⟨false, 99362138645437958⟩), (false, ⟨false, 99361001621615673⟩), (false, ⟨false, 99360717365660102⟩), (false, ⟨false, 99360646301671209⟩), (false, ⟨false, 99360610769676762⟩), (false, ⟨false, 99360593003679539⟩), (false, ⟨false, 99360584120680927⟩), (false, ⟨false, 99360579679181621⟩), (false, ⟨false, 99360577458431968⟩), (true, ⟨false, 6822142933707⟩), (true, ⟨false, 5685119111422⟩), (true, ⟨false, 5116607200280⟩), (true, ⟨false, 4832351244709⟩), (true, ⟨false, 4796819250262⟩), (true, ⟨false, 4779053253039⟩), (true, ⟨false, 4770170254427⟩), (true, ⟨false, 4765728755121⟩), (false, ⟨false, 99360576174018899⟩), (true, ⟨false, 4764565247124⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p36_383 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨42, 128⟩, uShiftU := ⟨43, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_383 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_384 : SlimCountTreeJ := .split 4 t_bn_p36_382 t_bn_p36_383

private theorem ok_bn_p36_384 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨42, 128⟩, uShiftU := ⟨43, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_384 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨42, 128⟩, uShiftU := ⟨43, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨42, 128⟩, uShiftU := ⟨43, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_382 ok_bn_p36_383

private def t_bn_p36_385 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10632897], [0, 0, 0, 10595913], [0, 0, 0, 10558929], [0, 0, 0, 10521945], [0, 0, 0, 10484961]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_385 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨86, 256⟩, uShiftU := ⟨87, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_385 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_386 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10484961], [0, 0, 0, 10447977], [0, 0, 0, 10410993], [0, 0, 0, 10374009], [0, 0, 0, 10337024]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_386 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨87, 256⟩, uShiftU := ⟨88, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_386 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_387 : SlimCountTreeJ := .split 3 t_bn_p36_385 t_bn_p36_386

private theorem ok_bn_p36_387 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨43, 128⟩, uShiftU := ⟨44, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_387 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨86, 256⟩, uShiftU := ⟨87, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨87, 256⟩, uShiftU := ⟨88, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_385 ok_bn_p36_386

private def t_bn_p36_388 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 1441644], [0, 0, 1432156], [0, 0, 1422668], [0, 0, 1413181], [0, 0, 1403693]⟩)⟩, [], [2, 3, 4, 6, 8], 5, true⟩))

private theorem ok_bn_p36_388 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨43, 128⟩, uShiftU := ⟨44, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_388 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_389 : SlimCountTreeJ := .split 4 t_bn_p36_387 t_bn_p36_388

private theorem ok_bn_p36_389 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨43, 128⟩, uShiftU := ⟨44, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_389 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨43, 128⟩, uShiftU := ⟨44, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨43, 128⟩, uShiftU := ⟨44, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_387 ok_bn_p36_388

private def t_bn_p36_390 : SlimCountTreeJ := .split 3 t_bn_p36_384 t_bn_p36_389

private theorem ok_bn_p36_390 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_390 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨42, 128⟩, uShiftU := ⟨43, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨43, 128⟩, uShiftU := ⟨44, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_384 ok_bn_p36_389

private def t_bn_p36_391 : SlimCountTreeJ := .split 3 t_bn_p36_379 t_bn_p36_390

private theorem ok_bn_p36_391 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_391 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_379 ok_bn_p36_390

private def t_bn_p36_392 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10337024], [0, 0, 0, 10300040], [0, 0, 0, 10263056], [0, 0, 0, 10226072], [0, 0, 0, 10189088]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_392 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨88, 256⟩, uShiftU := ⟨89, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_392 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_393 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10189088], [0, 0, 0, 10152104], [0, 0, 0, 10115120], [0, 0, 0, 10078136], [0, 0, 0, 10041152]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_393 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨89, 256⟩, uShiftU := ⟨90, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_393 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_394 : SlimCountTreeJ := .split 3 t_bn_p36_392 t_bn_p36_393

private theorem ok_bn_p36_394 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨44, 128⟩, uShiftU := ⟨45, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_394 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨88, 256⟩, uShiftU := ⟨89, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨89, 256⟩, uShiftU := ⟨90, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_392 ok_bn_p36_393

private def t_bn_p36_395 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 1403693], [0, 0, 1394205], [0, 0, 1384718], [0, 0, 1375230], [0, 0, 1365742]⟩)⟩, [], [2, 3, 4, 6, 8], 5, true⟩))

private theorem ok_bn_p36_395 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨44, 128⟩, uShiftU := ⟨45, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_395 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_396 : SlimCountTreeJ := .split 4 t_bn_p36_394 t_bn_p36_395

private theorem ok_bn_p36_396 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨44, 128⟩, uShiftU := ⟨45, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_396 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨44, 128⟩, uShiftU := ⟨45, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨44, 128⟩, uShiftU := ⟨45, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_394 ok_bn_p36_395

private def t_bn_p36_397 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10041152], [0, 0, 0, 10004168], [0, 0, 0, 9967184], [0, 0, 0, 9930200], [0, 0, 0, 9893216]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_397 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨90, 256⟩, uShiftU := ⟨91, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_397 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_398 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 81994927455599814⟩), (true, ⟨false, 68329106212999845⟩), (true, ⟨false, 61496195591699860⟩), (true, ⟨false, 59787967936374864⟩), (true, ⟨false, 59360911022543615⟩), (true, ⟨false, 59147382565627990⟩), (true, ⟨false, 59040618337170178⟩), (true, ⟨false, 58987236222941272⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 10306608], [0, 0, 0, 10269624], [0, 0, 0, 10232640], [0, 0, 0, 10195656], [0, 0, 0, 10158672]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_398 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨91, 256⟩, uShiftU := ⟨92, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_398 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_399 : SlimCountTreeJ := .split 3 t_bn_p36_397 t_bn_p36_398

private theorem ok_bn_p36_399 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨45, 128⟩, uShiftU := ⟨46, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_399 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨90, 256⟩, uShiftU := ⟨91, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨91, 256⟩, uShiftU := ⟨92, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_397 ok_bn_p36_398

private def t_bn_p36_400 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 1365742], [0, 0, 1356254], [0, 0, 1346767], [0, 0, 1337279], [0, 0, 1327791]⟩)⟩, [], [2, 3, 4, 6, 8], 4, true⟩))

private theorem ok_bn_p36_400 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨45, 128⟩, uShiftU := ⟨46, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_400 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_401 : SlimCountTreeJ := .split 4 t_bn_p36_399 t_bn_p36_400

private theorem ok_bn_p36_401 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨45, 128⟩, uShiftU := ⟨46, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_401 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨45, 128⟩, uShiftU := ⟨46, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨45, 128⟩, uShiftU := ⟨46, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_399 ok_bn_p36_400

private def t_bn_p36_402 : SlimCountTreeJ := .split 3 t_bn_p36_396 t_bn_p36_401

private theorem ok_bn_p36_402 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_402 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨44, 128⟩, uShiftU := ⟨45, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨45, 128⟩, uShiftU := ⟨46, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_396 ok_bn_p36_401

private def t_bn_p36_403 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_403 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨92, 256⟩, uShiftU := ⟨93, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_403 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_404 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_404 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨93, 256⟩, uShiftU := ⟨94, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_404 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_405 : SlimCountTreeJ := .split 3 t_bn_p36_403 t_bn_p36_404

private theorem ok_bn_p36_405 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_405 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨92, 256⟩, uShiftU := ⟨93, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨93, 256⟩, uShiftU := ⟨94, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_403 ok_bn_p36_404

private def t_bn_p36_406 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 1327791], [0, 0, 1318304], [0, 0, 1308816], [0, 0, 1299328], [0, 0, 1289840]⟩)⟩, [], [2, 3, 4, 6, 8], 4, true⟩))

private theorem ok_bn_p36_406 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_406 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_407 : SlimCountTreeJ := .split 4 t_bn_p36_405 t_bn_p36_406

private theorem ok_bn_p36_407 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_407 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_405 ok_bn_p36_406

private def t_bn_p36_408 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_408 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨94, 256⟩, uShiftU := ⟨95, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_408 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_409 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p36_409 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨95, 256⟩, uShiftU := ⟨96, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_409 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_410 : SlimCountTreeJ := .split 3 t_bn_p36_408 t_bn_p36_409

private theorem ok_bn_p36_410 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ } t_bn_p36_410 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨94, 256⟩, uShiftU := ⟨95, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨95, 256⟩, uShiftU := ⟨96, 256⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_408 ok_bn_p36_409

private def t_bn_p36_411 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 1289840], [0, 0, 1280353], [0, 0, 1270865], [0, 0, 1261377], [0, 0, 1251890]⟩)⟩, [], [2, 3, 4, 6, 8], 4, true⟩))

private theorem ok_bn_p36_411 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ } t_bn_p36_411 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_412 : SlimCountTreeJ := .split 4 t_bn_p36_410 t_bn_p36_411

private theorem ok_bn_p36_412 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_412 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨86177, 1000000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨86177, 1000000⟩, a0U := ⟨172354, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_410 ok_bn_p36_411

private def t_bn_p36_413 : SlimCountTreeJ := .split 3 t_bn_p36_407 t_bn_p36_412

private theorem ok_bn_p36_413 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_413 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_407 ok_bn_p36_412

private def t_bn_p36_414 : SlimCountTreeJ := .split 3 t_bn_p36_402 t_bn_p36_413

private theorem ok_bn_p36_414 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_414 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_402 ok_bn_p36_413

private def t_bn_p36_415 : SlimCountTreeJ := .split 3 t_bn_p36_391 t_bn_p36_414

private theorem ok_bn_p36_415 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_415 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_391 ok_bn_p36_414

private def t_bn_p36_416 : SlimCountTreeJ := .split 0 t_bn_p36_368 t_bn_p36_415

private theorem ok_bn_p36_416 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_416 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_368 ok_bn_p36_415

private def t_bn_p36_417 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_417 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_178 spec_bn_p36 4
      { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_417 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_418 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_418 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨40, 128⟩, uShiftU := ⟨41, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_418 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_419 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_419 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨41, 128⟩, uShiftU := ⟨42, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_419 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_420 : SlimCountTreeJ := .split 3 t_bn_p36_418 t_bn_p36_419

private theorem ok_bn_p36_420 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_420 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨40, 128⟩, uShiftU := ⟨41, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨41, 128⟩, uShiftU := ⟨42, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_418 ok_bn_p36_419

private def t_bn_p36_421 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_421 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨42, 128⟩, uShiftU := ⟨43, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_421 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_422 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_422 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨43, 128⟩, uShiftU := ⟨44, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_422 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_423 : SlimCountTreeJ := .split 3 t_bn_p36_421 t_bn_p36_422

private theorem ok_bn_p36_423 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_423 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨42, 128⟩, uShiftU := ⟨43, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨43, 128⟩, uShiftU := ⟨44, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_421 ok_bn_p36_422

private def t_bn_p36_424 : SlimCountTreeJ := .split 3 t_bn_p36_420 t_bn_p36_423

private theorem ok_bn_p36_424 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_424 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨20, 64⟩, uShiftU := ⟨21, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨21, 64⟩, uShiftU := ⟨22, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_420 ok_bn_p36_423

private def t_bn_p36_425 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_425 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨44, 128⟩, uShiftU := ⟨45, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_425 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_426 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [3], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [3], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_426 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨45, 128⟩, uShiftU := ⟨46, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_426 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_427 : SlimCountTreeJ := .split 3 t_bn_p36_425 t_bn_p36_426

private theorem ok_bn_p36_427 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_427 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨44, 128⟩, uShiftU := ⟨45, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨45, 128⟩, uShiftU := ⟨46, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_425 ok_bn_p36_426

private def t_bn_p36_428 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [3], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 5, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_428 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_428 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_429 : SlimCountTreeJ :=
  (.split 4 (.split 3 (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 5, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 4, true⟩)))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_429 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_429 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_430 : SlimCountTreeJ := .split 3 t_bn_p36_428 t_bn_p36_429

private theorem ok_bn_p36_430 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_430 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨46, 128⟩, uShiftU := ⟨47, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨47, 128⟩, uShiftU := ⟨48, 128⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_428 ok_bn_p36_429

private def t_bn_p36_431 : SlimCountTreeJ := .split 3 t_bn_p36_427 t_bn_p36_430

private theorem ok_bn_p36_431 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_431 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨22, 64⟩, uShiftU := ⟨23, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨23, 64⟩, uShiftU := ⟨24, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_427 ok_bn_p36_430

private def t_bn_p36_432 : SlimCountTreeJ := .split 3 t_bn_p36_424 t_bn_p36_431

private theorem ok_bn_p36_432 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_179 spec_bn_p36 4
      { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_432 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_424 ok_bn_p36_431

private def t_bn_p36_433 : SlimCountTreeJ := .split 0 t_bn_p36_417 t_bn_p36_432

private theorem ok_bn_p36_433 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_433 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨146, 400⟩, pU := ⟨147, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨147, 400⟩, pU := ⟨148, 400⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_178_eq pc_bn_p36_179_eq ok_bn_p36_417 ok_bn_p36_432

private def t_bn_p36_434 : SlimCountTreeJ := .split 1 t_bn_p36_416 t_bn_p36_433

private theorem ok_bn_p36_434 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_434 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5317110, 32000000⟩, lamU := ⟨5848821, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨5848821, 32000000⟩, lamU := ⟨6380532, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_416 ok_bn_p36_433

private def t_bn_p36_435 : SlimCountTreeJ := .split 3 t_bn_p36_367 t_bn_p36_434

private theorem ok_bn_p36_435 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_435 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_367 ok_bn_p36_434

private def t_bn_p36_436 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_436 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_436 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_437 : SlimCountTreeJ := .split 2 t_bn_p36_435 t_bn_p36_436

private theorem ok_bn_p36_437 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_437 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_435 ok_bn_p36_436

private def t_bn_p36_438 : SlimCountTreeJ := .split 0 t_bn_p36_280 t_bn_p36_437

private theorem ok_bn_p36_438 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_438 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_280 ok_bn_p36_437

private def t_bn_p36_439 : SlimCountTreeJ := .split 1 t_bn_p36_257 t_bn_p36_438

private theorem ok_bn_p36_439 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_439 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_257 ok_bn_p36_438

private def t_bn_p36_440 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13031365], [0, 0, 0, 12178679], [0, 0, 0, 11325992], [0, 0, 0, 10473306], [0, 0, 0, 9620620]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12899200], [0, 0, 0, 12059014], [0, 0, 0, 11218829], [0, 0, 0, 10378643], [0, 0, 0, 9538457]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_440 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_440 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_441 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9459043], [0, 0, 0, 8606357], [0, 0, 0, 7753671], [0, 0, 0, 6900985], [0, 0, 0, 6048299]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [673333, 0, 0, 0], [1758380, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9378987], [0, 0, 0, 8538801], [0, 0, 0, 7698616], [0, 0, 0, 6858430], [0, 0, 0, 6018244]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [647442, 0, 0, 0], [1728211, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9620620], [0, 0, 0, 8767934], [0, 0, 0, 7915248], [0, 0, 0, 7062562], [0, 0, 0, 6209876]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [829755, 0, 0, 0], [1914802, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9538457], [0, 0, 0, 8698272], [0, 0, 0, 7858086], [0, 0, 0, 7017900], [0, 0, 0, 6177715]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [803115, 0, 0, 0], [1883885, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_441 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_441 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_442 : SlimCountTreeJ := .split 3 t_bn_p36_440 t_bn_p36_441

private theorem ok_bn_p36_442 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_442 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_440 ok_bn_p36_441

private def t_bn_p36_443 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_443 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_443 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_444 : SlimCountTreeJ := .split 2 t_bn_p36_442 t_bn_p36_443

private theorem ok_bn_p36_444 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_444 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_442 ok_bn_p36_443

private def t_bn_p36_445 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12764159], [0, 0, 0, 11936522], [0, 0, 0, 11108885], [0, 0, 0, 10281248], [0, 0, 0, 9453612]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12626379], [0, 0, 0, 11811332], [0, 0, 0, 10996284], [0, 0, 0, 10181236], [0, 0, 0, 9366188]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_445 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_445 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_446 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9296258], [0, 0, 0, 8468621], [0, 0, 0, 7640985], [0, 0, 0, 6813348], [0, 0, 0, 5985711]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [619814, 0, 0, 0], [1695987, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9210961], [0, 0, 0, 8395913], [0, 0, 0, 7580865], [0, 0, 0, 6765817], [0, 0, 0, 5950769]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9453612], [0, 0, 0, 8625975], [0, 0, 0, 7798338], [0, 0, 0, 6970701], [0, 0, 0, 6143064]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [774708, 0, 0, 0], [1850881, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9366188], [0, 0, 0, 8551140], [0, 0, 0, 7736092], [0, 0, 0, 6921044], [0, 0, 0, 6105997]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [744590, 0, 0, 0], [1815853, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_446 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_446 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_447 : SlimCountTreeJ := .split 3 t_bn_p36_445 t_bn_p36_446

private theorem ok_bn_p36_447 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_447 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_445 ok_bn_p36_446

private def t_bn_p36_448 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_448 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_448 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_449 : SlimCountTreeJ := .split 2 t_bn_p36_447 t_bn_p36_448

private theorem ok_bn_p36_449 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_449 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_447 ok_bn_p36_448

private def t_bn_p36_450 : SlimCountTreeJ := .split 0 t_bn_p36_444 t_bn_p36_449

private theorem ok_bn_p36_450 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_450 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_444 ok_bn_p36_449

private def t_bn_p36_451 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9480530], [0, 0, 0, 8870534], [0, 0, 0, 8260539], [0, 0, 0, 7650543], [0, 0, 0, 7040547]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9697389], [0, 0, 0, 9277296], [0, 0, 0, 8857203], [0, 0, 0, 8437111], [0, 0, 0, 8017018]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8017018], [0, 0, 0, 7596925], [0, 0, 0, 7176832], [0, 0, 0, 6756739], [0, 0, 0, 6336646]⟩) (.active ⟨[0, 0, 0, 0], [417964, 0, 0, 0], [958348, 0, 0, 0], [1498733, 0, 0, 0], [2039118, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p36_451 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_451 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_452 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9380953], [0, 0, 0, 8780068], [0, 0, 0, 8179183], [0, 0, 0, 7578298], [0, 0, 0, 6977413]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9279382], [0, 0, 0, 8687637], [0, 0, 0, 8095892], [0, 0, 0, 7504146], [0, 0, 0, 6912401]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [3], 5, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 87551961969263538⟩), (false, ⟨false, 66126132159341532⟩), (false, ⟨false, 64787017796221406⟩), (false, ⟨false, 64452239205441374⟩), (false, ⟨false, 64368544557746366⟩), (false, ⟨false, 64326697233898862⟩), (true, ⟨false, 42851659619844011⟩), (true, ⟨false, 21425829809922005⟩), (true, ⟨false, 16069372357441503⟩), (true, ⟨false, 14730257994321377⟩), (true, ⟨false, 14060700812761314⟩), (true, ⟨false, 13725922221981283⟩)], [(false, ⟨false, 64250031628881364⟩), (false, ⟨false, 64230865227626989⟩), (false, ⟨false, 64221282026999802⟩), (false, ⟨false, 64216490426686208⟩), (false, ⟨false, 64206961037976605⟩), (false, ⟨false, 64202196343621803⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 9982405], [0, 0, 0, 9390660], [0, 0, 0, 8798915], [0, 0, 0, 8207169], [0, 0, 0, 7615424]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_452 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_452 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_453 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 88573772568038509⟩), (false, ⟨false, 76563887432265933⟩), (false, ⟨false, 73561416148322789⟩), (false, ⟨false, 72060180506351217⟩), (false, ⟨false, 71872526051104770⟩), (true, ⟨false, 48039540543090303⟩), (true, ⟨false, 24019770271545151⟩), (true, ⟨false, 22518534629573579⟩), (true, ⟨false, 22495077822667773⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 5643672], [0, 0, 0, 5196935], [0, 0, 0, 4750197], [0, 0, 0, 4303459], [0, 0, 0, 3856722]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [63576, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 88722502945906508⟩), (false, ⟨false, 76749800404600932⟩), (false, ⟨false, 73756624769274538⟩), (false, ⟨false, 73008330860442939⟩), (false, ⟨false, 72634183906027140⟩), (false, ⟨false, 72610799721376152⟩), (true, ⟨false, 47890810165222303⟩), (true, ⟨false, 23945405082611151⟩), (true, ⟨false, 23197111173779552⟩), (true, ⟨false, 23010037696571652⟩), (true, ⟨false, 22916500957967702⟩), (true, ⟨false, 22893116773316714⟩)], [(false, ⟨false, 72603041150345709⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 7510970], [0, 0, 0, 6919225], [0, 0, 0, 6327480], [0, 0, 0, 5735735], [0, 0, 0, 5143990]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [429474, 0, 0, 0], [1207238, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7024338], [0, 0, 0, 6432593], [0, 0, 0, 5840848], [0, 0, 0, 5249102], [0, 0, 0, 4657357]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [634620, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_453 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_453 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_454 : SlimCountTreeJ := .split 3 t_bn_p36_452 t_bn_p36_453

private theorem ok_bn_p36_454 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_454 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_452 ok_bn_p36_453

private def t_bn_p36_455 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_455 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_455 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_456 : SlimCountTreeJ := .split 2 t_bn_p36_454 t_bn_p36_455

private theorem ok_bn_p36_456 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_456 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_454 ok_bn_p36_455

private def t_bn_p36_457 : SlimCountTreeJ := .split 0 t_bn_p36_451 t_bn_p36_456

private theorem ok_bn_p36_457 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_457 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_451 ok_bn_p36_456

private def t_bn_p36_458 : SlimCountTreeJ := .split 1 t_bn_p36_450 t_bn_p36_457

private theorem ok_bn_p36_458 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_458 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_450 ok_bn_p36_457

private def t_bn_p36_459 : SlimCountTreeJ := .split 3 t_bn_p36_439 t_bn_p36_458

private theorem ok_bn_p36_459 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_459 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_439 ok_bn_p36_458

private def t_bn_p36_460 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_460 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_460 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_461 : SlimCountTreeJ := .split 1 t_bn_p36_459 t_bn_p36_460

private theorem ok_bn_p36_461 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_461 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_459 ok_bn_p36_460

private def t_bn_p36_462 : SlimCountTreeJ := .split 3 t_bn_p36_132 t_bn_p36_461

private theorem ok_bn_p36_462 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_462 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_132 ok_bn_p36_461

private def t_bn_p36_463 : SlimCountTreeJ := .split 1 t_bn_p36_47 t_bn_p36_462

private theorem ok_bn_p36_463 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_463 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_47 ok_bn_p36_462

private def t_bn_p36_464 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p36_464 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨531711, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_464 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_465 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3389417], [0, 0, 0, 3157440], [0, 0, 0, 2538369], [0, 0, 0, 1919297], [0, 0, 0, 1300226]⟩) (.active ⟨[0, 0, 0, 150941], [0, 0, 0, 382918], [0, 0, 0, 1001989], [0, 0, 0, 1621061], [0, 0, 0, 2240132]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3358698], [0, 0, 0, 3151912], [0, 0, 0, 2541917], [0, 0, 0, 1931921], [0, 0, 0, 1321925]⟩) (.active ⟨[0, 0, 0, 166481], [0, 0, 0, 373266], [0, 0, 0, 983262], [0, 0, 0, 1593258], [0, 0, 0, 2203253]⟩))⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 603465], [0, 0, 0, 333669], [0, 0, 0, 63874], [0, 0, 0, 0], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 2908503], [0, 0, 0, 3178298], [0, 0, 0, 3448093], [0, 0, 0, 3717888], [0, 0, 0, 3987683]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩)))))

private theorem ok_bn_p36_465 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_465 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_466 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3318466], [0, 0, 0, 3146418], [0, 0, 0, 2552661], [0, 0, 0, 1958903], [0, 0, 0, 1365145]⟩) (.active ⟨[0, 0, 0, 177498], [0, 0, 0, 349546], [0, 0, 0, 943303], [0, 0, 0, 1537061], [0, 0, 0, 2130819]⟩))⟩, [], [4], 5, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 146704049381080737⟩), (false, ⟨false, 136225188711003541⟩), (false, ⟨false, 134915331127243891⟩), (false, ⟨false, 134587866731303978⟩), (false, ⟨false, 134424134533334022⟩), (true, ⟨false, 146704049381080737⟩), (true, ⟨false, 136225188711003541⟩), (true, ⟨false, 134915331127243891⟩), (true, ⟨false, 134587866731303978⟩), (true, ⟨false, 134424134533334022⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 2132954], [0, 0, 0, 1976705], [0, 0, 0, 1637704], [0, 0, 0, 1298704], [0, 0, 0, 959704]⟩) (.active ⟨[0, 0, 0, 1349437], [0, 0, 0, 1505686], [0, 0, 0, 1844686], [0, 0, 0, 2183686], [0, 0, 0, 2522686]⟩))⟩, [], [4, 6], 7, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2518060], [0, 0, 0, 2391271], [0, 0, 0, 1951329], [0, 0, 0, 1511386], [0, 0, 0, 1071444]⟩) (.active ⟨[0, 0, 0, 950103], [0, 0, 0, 1076892], [0, 0, 0, 1516834], [0, 0, 0, 1956777], [0, 0, 0, 2396719]⟩))⟩, [], [4], 4, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩))))

private theorem ok_bn_p36_466 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_466 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_467 : SlimCountTreeJ := .split 0 t_bn_p36_465 t_bn_p36_466

private theorem ok_bn_p36_467 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_467 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_465 ok_bn_p36_466

private def t_bn_p36_468 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3033216], [0, 0, 0, 3236982], [0, 0, 0, 3819210], [0, 0, 0, 4401439], [0, 0, 0, 4983667]⟩) (.active ⟨[0, 0, 0, 435959], [0, 0, 0, 232194], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4273506], [0, 0, 0, 4459875], [0, 0, 0, 5247646], [0, 0, 0, 6035417], [0, 0, 0, 6823189]⟩) (.active ⟨[215791, 0, 0, 0], [198122, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4253219], [0, 0, 0, 4424823], [0, 0, 0, 5209489], [0, 0, 0, 5994154], [0, 0, 0, 6778820]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))) (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3796303], [0, 0, 0, 4240738], [0, 0, 0, 4685173], [0, 0, 0, 5129609], [0, 0, 0, 5574044]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3771501], [0, 0, 0, 4214184], [0, 0, 0, 4656867], [0, 0, 0, 5099551], [0, 0, 0, 5542234]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 121161268148565422⟩), (false, ⟨false, 112640988266408627⟩), (false, ⟨false, 108380848325330229⟩), (false, ⟨false, 107315813340060629⟩), (false, ⟨false, 106783295847425829⟩), (false, ⟨false, 106650166474267129⟩), (false, ⟨false, 106616884130977454⟩), (true, ⟨false, 102243358585881537⟩), (true, ⟨false, 85202798821567947⟩), (true, ⟨false, 80942658880489549⟩), (true, ⟨false, 78812588909950350⟩), (true, ⟨false, 77747553924680751⟩), (true, ⟨false, 77215036432045951⟩), (true, ⟨false, 77081907058887251⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 4149335], [0, 0, 0, 4593771], [0, 0, 0, 5038206], [0, 0, 0, 5482641], [0, 0, 0, 5927077]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3824392], [0, 0, 0, 4267075], [0, 0, 0, 4709758], [0, 0, 0, 5152441], [0, 0, 0, 5595125]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))) .leafJointInward)

private theorem ok_bn_p36_468 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_468 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_469 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3504014], [0, 0, 0, 4280240], [0, 0, 0, 5056467], [0, 0, 0, 5832694], [0, 0, 0, 6608921]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4231139], [0, 0, 0, 4388337], [0, 0, 0, 5169665], [0, 0, 0, 5950994], [0, 0, 0, 6732322]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5795004], [0, 0, 0, 5992164], [0, 0, 0, 7063427], [0, 0, 0, 8134691], [0, 0, 0, 9205954]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 125211740082931695⟩), (false, ⟨false, 116151655303861152⟩), (false, ⟨false, 113886634109093516⟩), (false, ⟨false, 113320378810401607⟩), (false, ⟨false, 113037251161055652⟩), (false, ⟨false, 112966469248719163⟩), (true, ⟨false, 108721017348846508⟩), (true, ⟨false, 90600847790705423⟩), (true, ⟨false, 88335826595937787⟩), (true, ⟨false, 87203315998553969⟩), (true, ⟨false, 86637060699862060⟩), (true, ⟨false, 86601669743693815⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3107832], [0, 0, 0, 3446116], [0, 0, 0, 3784401], [0, 0, 0, 4122685], [0, 0, 0, 4460970]⟩) (.active ⟨[0, 0, 0, 332896], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 121218052999690414⟩), (false, ⟨false, 112711969330314867⟩), (false, ⟨false, 110585448412970980⟩), (false, ⟨false, 110053818183635008⟩), (false, ⟨false, 109987364404968011⟩), (false, ⟨false, 109954137515634513⟩), (true, ⟨false, 102073004032506561⟩), (true, ⟨false, 85060836693755467⟩), (true, ⟨false, 80807794859067693⟩), (true, ⟨false, 80276164629731721⟩), (true, ⟨false, 80010349515063735⟩)], [(false, ⟨false, 109931967328000613⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 4056192], [0, 0, 0, 4494115], [0, 0, 0, 4932037], [0, 0, 0, 5369959], [0, 0, 0, 5807882]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_469 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_469 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_470 : SlimCountTreeJ := .split 0 t_bn_p36_468 t_bn_p36_469

private theorem ok_bn_p36_470 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_470 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_468 ok_bn_p36_469

private def t_bn_p36_471 : SlimCountTreeJ := .split 1 t_bn_p36_467 t_bn_p36_470

private theorem ok_bn_p36_471 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_471 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_467 ok_bn_p36_470

private def t_bn_p36_472 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5601826], [0, 0, 0, 6043641], [0, 0, 0, 6485456], [0, 0, 0, 6927272], [0, 0, 0, 7369087]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)))

private theorem ok_bn_p36_472 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_472 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_473 : SlimCountTreeJ := .split 3 t_bn_p36_471 t_bn_p36_472

private theorem ok_bn_p36_473 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_473 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_471 ok_bn_p36_472

private def t_bn_p36_474 : SlimCountTreeJ := .split 1 t_bn_p36_464 t_bn_p36_473

private theorem ok_bn_p36_474 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_474 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨531711, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_464 ok_bn_p36_473

private def t_bn_p36_475 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p36_475 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_475 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_476 : SlimCountTreeJ := .split 3 t_bn_p36_474 t_bn_p36_475

private theorem ok_bn_p36_476 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_476 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_474 ok_bn_p36_475

private def t_bn_p36_477 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4391216], [0, 0, 0, 4553963], [0, 0, 0, 5341735], [0, 0, 0, 6129506], [0, 0, 0, 6917278]⟩) (.active ⟨[337159, 0, 0, 0], [343112, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4369396], [0, 0, 0, 4518504], [0, 0, 0, 5303170], [0, 0, 0, 6087835], [0, 0, 0, 6872501]⟩) (.active ⟨[319199, 0, 0, 0], [344760, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4508525], [0, 0, 0, 4647983], [0, 0, 0, 5435755], [0, 0, 0, 6223526], [0, 0, 0, 7011298]⟩) (.active ⟨[458101, 0, 0, 0], [487343, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4485176], [0, 0, 0, 4612117], [0, 0, 0, 5396783], [0, 0, 0, 6181448], [0, 0, 0, 6966114]⟩) (.active ⟨[439546, 0, 0, 0], [487274, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_477 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_477 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_478 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5142763], [0, 0, 0, 5728444], [0, 0, 0, 6314126], [0, 0, 0, 6899807], [0, 0, 0, 7485489]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5109473], [0, 0, 0, 5692845], [0, 0, 0, 6276217], [0, 0, 0, 6859590], [0, 0, 0, 7442962]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5212663], [0, 0, 0, 5798345], [0, 0, 0, 6384026], [0, 0, 0, 6969708], [0, 0, 0, 7555389]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5179071], [0, 0, 0, 5762443], [0, 0, 0, 6345815], [0, 0, 0, 6929188], [0, 0, 0, 7512560]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_478 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_478 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_479 : SlimCountTreeJ := .split 3 t_bn_p36_477 t_bn_p36_478

private theorem ok_bn_p36_479 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_479 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_477 ok_bn_p36_478

private def t_bn_p36_480 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_480 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_480 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_481 : SlimCountTreeJ := .split 2 t_bn_p36_479 t_bn_p36_480

private theorem ok_bn_p36_481 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_481 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_479 ok_bn_p36_480

private def t_bn_p36_482 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5985711], [0, 0, 0, 6172768], [0, 0, 0, 7248941], [0, 0, 0, 8325114], [0, 0, 0, 9401287]⟩) (.active ⟨[1695987, 0, 0, 0], [1757465, 0, 0, 0], [929829, 0, 0, 0], [102192, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5950769], [0, 0, 0, 6119965], [0, 0, 0, 7191229], [0, 0, 0, 8262492], [0, 0, 0, 9333756]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4460018], [0, 0, 0, 4574764], [0, 0, 0, 5356092], [0, 0, 0, 6137420], [0, 0, 0, 6918749]⟩) (.active ⟨[419379, 0, 0, 0], [485077, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4433106], [0, 0, 0, 4535968], [0, 0, 0, 5313732], [0, 0, 0, 6091496], [0, 0, 0, 6869260]⟩) (.active ⟨[397646, 0, 0, 0], [480804, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_482 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_482 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_483 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6825569], [0, 0, 0, 7606897], [0, 0, 0, 8388226], [0, 0, 0, 9169554], [0, 0, 0, 9950882]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 117271726029011260⟩), (false, ⟨false, 109331483497471240⟩), (false, ⟨false, 107346422864586235⟩), (false, ⟨false, 106353892548143732⟩), (false, ⟨false, 106105759969033106⟩), (false, ⟨false, 106043726824255449⟩), (true, ⟨false, 95282910378480236⟩), (true, ⟨false, 79402425315400196⟩), (true, ⟨false, 75432304049630186⟩), (true, ⟨false, 73447243416745181⟩), (true, ⟨false, 72950978258523929⟩), (true, ⟨false, 72826911968968616⟩), (true, ⟨false, 72764878824190959⟩), (true, ⟨false, 72733862251802131⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 4084884], [0, 0, 0, 4523674], [0, 0, 0, 4962463], [0, 0, 0, 5401253], [0, 0, 0, 5840042]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 7, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5143856], [0, 0, 0, 5724748], [0, 0, 0, 6305639], [0, 0, 0, 6886530], [0, 0, 0, 7467421]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5107063], [0, 0, 0, 5685304], [0, 0, 0, 6263546], [0, 0, 0, 6841787], [0, 0, 0, 7420028]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_483 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_483 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_484 : SlimCountTreeJ := .split 3 t_bn_p36_482 t_bn_p36_483

private theorem ok_bn_p36_484 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_484 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_482 ok_bn_p36_483

private def t_bn_p36_485 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_485 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_485 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_486 : SlimCountTreeJ := .split 2 t_bn_p36_484 t_bn_p36_485

private theorem ok_bn_p36_486 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_486 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_484 ok_bn_p36_485

private def t_bn_p36_487 : SlimCountTreeJ := .split 0 t_bn_p36_481 t_bn_p36_486

private theorem ok_bn_p36_487 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_487 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_481 ok_bn_p36_486

private def t_bn_p36_488 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3420364], [0, 0, 0, 3498501], [0, 0, 0, 4081874], [0, 0, 0, 4665246], [0, 0, 0, 5248618]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3982833], [0, 0, 0, 4425516], [0, 0, 0, 4868199], [0, 0, 0, 5310882], [0, 0, 0, 5753566]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p36_488 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_488 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_489 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3400520], [0, 0, 0, 3470408], [0, 0, 0, 4051300], [0, 0, 0, 4632191], [0, 0, 0, 5213082]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3379367], [0, 0, 0, 3441224], [0, 0, 0, 4019465], [0, 0, 0, 4597706], [0, 0, 0, 5175948]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2627532], [0, 0, 0, 2663554], [0, 0, 0, 3102344], [0, 0, 0, 3541133], [0, 0, 0, 3979923]⟩) (.active ⟨[0, 0, 0, 681291], [0, 0, 0, 645269], [0, 0, 0, 206479], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_489 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_489 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_490 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3955867], [0, 0, 0, 4396667], [0, 0, 0, 4837468], [0, 0, 0, 5278268], [0, 0, 0, 5719068]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3927688], [0, 0, 0, 4366478], [0, 0, 0, 4805267], [0, 0, 0, 5244056], [0, 0, 0, 5682846]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 3074396], [0, 0, 0, 3413350], [0, 0, 0, 3752305], [0, 0, 0, 4091259], [0, 0, 0, 4430213]⟩) (.active ⟨[0, 0, 0, 234427], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_490 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_490 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_491 : SlimCountTreeJ := .split 3 t_bn_p36_489 t_bn_p36_490

private theorem ok_bn_p36_491 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_491 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_489 ok_bn_p36_490

private def t_bn_p36_492 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_492 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_492 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_493 : SlimCountTreeJ := .split 2 t_bn_p36_491 t_bn_p36_492

private theorem ok_bn_p36_493 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_493 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_491 ok_bn_p36_492

private def t_bn_p36_494 : SlimCountTreeJ := .split 0 t_bn_p36_488 t_bn_p36_493

private theorem ok_bn_p36_494 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_494 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_488 ok_bn_p36_493

private def t_bn_p36_495 : SlimCountTreeJ := .split 1 t_bn_p36_487 t_bn_p36_494

private theorem ok_bn_p36_495 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_495 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_487 ok_bn_p36_494

private def t_bn_p36_496 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4387856], [0, 0, 0, 4731171], [0, 0, 0, 5074487], [0, 0, 0, 5417803], [0, 0, 0, 5761119]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4362927], [0, 0, 0, 4704890], [0, 0, 0, 5046852], [0, 0, 0, 5388814], [0, 0, 0, 5730776]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5733291], [0, 0, 0, 6177726], [0, 0, 0, 6622161], [0, 0, 0, 7066597], [0, 0, 0, 7511032]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5700790], [0, 0, 0, 6143474], [0, 0, 0, 6586157], [0, 0, 0, 7028840], [0, 0, 0, 7471523]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_496 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_496 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_497 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 3385116], [0, 0, 0, 3650556], [0, 0, 0, 3915996], [0, 0, 0, 4181436], [0, 0, 0, 4446876]⟩) (.active ⟨[0, 0, 0, 1816], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5666537], [0, 0, 0, 6107338], [0, 0, 0, 6548138], [0, 0, 0, 6988938], [0, 0, 0, 7429739]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩)) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) .leafJointInward)

private theorem ok_bn_p36_497 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_497 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_498 : SlimCountTreeJ := .split 0 t_bn_p36_496 t_bn_p36_497

private theorem ok_bn_p36_498 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_498 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_496 ok_bn_p36_497

private def t_bn_p36_499 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4444493], [0, 0, 0, 4786455], [0, 0, 0, 5128417], [0, 0, 0, 5470379], [0, 0, 0, 5812341]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [6], 4, true⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p36_499 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 4
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_499 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_500 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4417844], [0, 0, 0, 4758352], [0, 0, 0, 5098860], [0, 0, 0, 5439368], [0, 0, 0, 5779875]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4389863], [0, 0, 0, 4728818], [0, 0, 0, 5067772], [0, 0, 0, 5406727], [0, 0, 0, 5745681]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 3476233], [0, 0, 0, 3742199], [0, 0, 0, 4008164], [0, 0, 0, 4274130], [0, 0, 0, 4540096]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_500 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_500 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_501 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.normalized 19 (.active ⟨[0, 0, 0, 2889395], [0, 0, 0, 3059849], [0, 0, 0, 3230303], [0, 0, 0, 3400757], [0, 0, 0, 3571211]⟩) (.active ⟨[0, 0, 0, 445127], [0, 0, 0, 274673], [0, 0, 0, 104220], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩))) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 4540096], [0, 0, 0, 4806061], [0, 0, 0, 5072027], [0, 0, 0, 5337993], [0, 0, 0, 5603958]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_501 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_501 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_502 : SlimCountTreeJ := .split 3 t_bn_p36_500 t_bn_p36_501

private theorem ok_bn_p36_502 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_502 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨10, 16⟩, uShiftU := ⟨11, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨11, 16⟩, uShiftU := ⟨12, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_500 ok_bn_p36_501

private def t_bn_p36_503 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_503 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_503 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_504 : SlimCountTreeJ := .split 2 t_bn_p36_502 t_bn_p36_503

private theorem ok_bn_p36_504 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 4
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_504 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_502 ok_bn_p36_503

private def t_bn_p36_505 : SlimCountTreeJ := .split 0 t_bn_p36_499 t_bn_p36_504

private theorem ok_bn_p36_505 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_505 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_499 ok_bn_p36_504

private def t_bn_p36_506 : SlimCountTreeJ := .split 1 t_bn_p36_498 t_bn_p36_505

private theorem ok_bn_p36_506 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_506 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_498 ok_bn_p36_505

private def t_bn_p36_507 : SlimCountTreeJ := .split 3 t_bn_p36_495 t_bn_p36_506

private theorem ok_bn_p36_507 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_507 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_495 ok_bn_p36_506

private def t_bn_p36_508 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_508 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_508 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_509 : SlimCountTreeJ := .split 1 t_bn_p36_507 t_bn_p36_508

private theorem ok_bn_p36_509 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_509 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_507 ok_bn_p36_508

private def t_bn_p36_510 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_510 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_510 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_511 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 22)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4], 5, true⟩)))) .leafJointInward)))

private theorem ok_bn_p36_511 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_511 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_512 : SlimCountTreeJ := .split 3 t_bn_p36_510 t_bn_p36_511

private theorem ok_bn_p36_512 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_512 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_510 ok_bn_p36_511

private def t_bn_p36_513 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_513 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_513 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_514 : SlimCountTreeJ := .split 1 t_bn_p36_512 t_bn_p36_513

private theorem ok_bn_p36_514 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_514 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_512 ok_bn_p36_513

private def t_bn_p36_515 : SlimCountTreeJ := .split 3 t_bn_p36_509 t_bn_p36_514

private theorem ok_bn_p36_515 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_515 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_509 ok_bn_p36_514

private def t_bn_p36_516 : SlimCountTreeJ := .split 1 t_bn_p36_476 t_bn_p36_515

private theorem ok_bn_p36_516 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_516 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_476 ok_bn_p36_515

private def t_bn_p36_517 : SlimCountTreeJ := .split 3 t_bn_p36_463 t_bn_p36_516

private theorem ok_bn_p36_517 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_517 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_463 ok_bn_p36_516

private def t_bn_p36_518 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_518 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 2000000⟩, lamU := ⟨1063422, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_518 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_519 : SlimCountTreeJ := .split 1 t_bn_p36_517 t_bn_p36_518

private theorem ok_bn_p36_519 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 4
      spec_bn_p36.rootBoxShift t_bn_p36_519 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 2000000⟩, lamU := ⟨1063422, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_517 ok_bn_p36_518

private def t_bn_p36_520 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)))))

private theorem ok_bn_p36_520 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_520 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_521 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p36_521 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨531711, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_521 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_522 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 139718133965474189⟩), (false, ⟨false, 133896545050246097⟩), (false, ⟨false, 132441147821439074⟩), (false, ⟨false, 132077298514237318⟩), (false, ⟨false, 131986336187436879⟩), (true, ⟨false, 139718133965474189⟩), (true, ⟨false, 133896545050246097⟩), (true, ⟨false, 132441147821439074⟩), (true, ⟨false, 132077298514237318⟩), (true, ⟨false, 131986336187436879⟩)], [(false, ⟨false, 131954112960828618⟩), (true, ⟨false, 131954112960828618⟩)], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 135060865323958241⟩), (false, ⟨false, 133653981310167009⟩), (false, ⟨false, 133302260306719201⟩), (false, ⟨false, 133258295181288225⟩), (true, ⟨false, 135060865323958241⟩), (true, ⟨false, 133653981310167009⟩), (true, ⟨false, 133302260306719201⟩), (true, ⟨false, 133258295181288225⟩)], [], (.coupledZero 12)⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p36_522 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨531711, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_522 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_523 : SlimCountTreeJ := .split 3 t_bn_p36_521 t_bn_p36_522

private theorem ok_bn_p36_523 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨531711, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_523 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨531711, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨531711, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_521 ok_bn_p36_522

private def t_bn_p36_524 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19681384], [0, 0, 0, 18594032], [0, 0, 0, 17506679], [0, 0, 0, 16419327], [0, 0, 0, 15331975]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19682946], [0, 0, 0, 18599507], [0, 0, 0, 17516068], [0, 0, 0, 16432630], [0, 0, 0, 15349191]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward))))

private theorem ok_bn_p36_524 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_524 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_525 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19677498], [0, 0, 0, 18598297], [0, 0, 0, 17519097], [0, 0, 0, 16439896], [0, 0, 0, 15360695]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14277347], [0, 0, 0, 13497128], [0, 0, 0, 12716909], [0, 0, 0, 11936691], [0, 0, 0, 11156472]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14393170], [0, 0, 0, 13609643], [0, 0, 0, 12826116], [0, 0, 0, 12042590], [0, 0, 0, 11259063]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 10693763], [0, 0, 0, 10113697], [0, 0, 0, 9533631], [0, 0, 0, 8953565], [0, 0, 0, 8373499]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))))

private theorem ok_bn_p36_525 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_525 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_526 : SlimCountTreeJ := .split 0 t_bn_p36_524 t_bn_p36_525

private theorem ok_bn_p36_526 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_526 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_524 ok_bn_p36_525

private def t_bn_p36_527 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 125162829227782937⟩), (false, ⟨false, 116090516734925205⟩), (false, ⟨false, 111554360488496339⟩), (false, ⟨false, 110420321426889122⟩), (false, ⟨false, 109853301896085514⟩), (false, ⟨false, 109711547013384612⟩), (false, ⟨false, 109640669572034161⟩), (true, ⟨false, 108867749914292781⟩), (true, ⟨false, 90723124928577317⟩), (true, ⟨false, 86186968682148451⟩), (true, ⟨false, 83918890558934018⟩), (true, ⟨false, 83635380793532213⟩), (true, ⟨false, 83599942072856987⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 25502213], [0, 0, 0, 24414861], [0, 0, 0, 23327509], [0, 0, 0, 22240157], [0, 0, 0, 21152805]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 125192243911901281⟩), (false, ⟨false, 116127285090073135⟩), (false, ⟨false, 111594805679159062⟩), (false, ⟨false, 111028245752794802⟩), (false, ⟨false, 110744965789612672⟩), (false, ⟨false, 110603325808021607⟩), (false, ⟨false, 110567915812623841⟩), (true, ⟨false, 108779505861937750⟩), (true, ⟨false, 90649588218281458⟩), (true, ⟨false, 86117108807367385⟩), (true, ⟨false, 84983988954638866⟩), (true, ⟨false, 84417429028274607⟩), (true, ⟨false, 84382019032876840⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18492519], [0, 0, 0, 17705915], [0, 0, 0, 16919311], [0, 0, 0, 16132708], [0, 0, 0, 15346104]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14820082], [0, 0, 0, 14033359], [0, 0, 0, 13246637], [0, 0, 0, 12459914], [0, 0, 0, 11673191]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_527 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_527 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_528 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17949293], [0, 0, 0, 17165767], [0, 0, 0, 16382240], [0, 0, 0, 15598713], [0, 0, 0, 14815186]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17926191], [0, 0, 0, 17145972], [0, 0, 0, 16365753], [0, 0, 0, 15585535], [0, 0, 0, 14805316]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 121218052999690414⟩), (false, ⟨false, 112711969330314867⟩), (false, ⟨false, 110585448412970980⟩), (false, ⟨false, 110053818183635008⟩), (false, ⟨false, 109987364404968011⟩), (false, ⟨false, 109954137515634513⟩), (true, ⟨false, 102073004032506561⟩), (true, ⟨false, 85060836693755467⟩), (true, ⟨false, 80807794859067693⟩), (true, ⟨false, 80276164629731721⟩), (true, ⟨false, 80010349515063735⟩)], [(false, ⟨false, 109931967328000613⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) .leafJointInward)

private theorem ok_bn_p36_528 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_528 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_529 : SlimCountTreeJ := .split 0 t_bn_p36_527 t_bn_p36_528

private theorem ok_bn_p36_529 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_529 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_527 ok_bn_p36_528

private def t_bn_p36_530 : SlimCountTreeJ := .split 1 t_bn_p36_526 t_bn_p36_529

private theorem ok_bn_p36_530 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_530 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_526 ok_bn_p36_529

private def t_bn_p36_531 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 152137529462849343⟩), (false, ⟨false, 141270563072645818⟩), (false, ⟨false, 135837079877544056⟩), (false, ⟨false, 133120338279993175⟩), (false, ⟨false, 132780745580299314⟩), (false, ⟨false, 132610949230452384⟩), (false, ⟨false, 132568500142990651⟩), (true, ⟨false, 152137529462849343⟩), (true, ⟨false, 141270563072645818⟩), (true, ⟨false, 135837079877544056⟩), (true, ⟨false, 133120338279993175⟩), (true, ⟨false, 132780745580299314⟩), (true, ⟨false, 132610949230452384⟩), (true, ⟨false, 132568500142990651⟩)], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.leaf ⟨⟨[(false, ⟨false, 152137529462849343⟩), (false, ⟨false, 141270563072645818⟩), (false, ⟨false, 135837079877544056⟩), (false, ⟨false, 134478709078768615⟩), (false, ⟨false, 134139116379074755⟩), (false, ⟨false, 133969320029227825⟩), (false, ⟨false, 133884421854304360⟩), (true, ⟨false, 152137529462849343⟩), (true, ⟨false, 141270563072645818⟩), (true, ⟨false, 135837079877544056⟩), (true, ⟨false, 134478709078768615⟩), (true, ⟨false, 134139116379074755⟩), (true, ⟨false, 133969320029227825⟩), (true, ⟨false, 133884421854304360⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 483630], [0, 0, 0, 1015776], [0, 0, 0, 1547922], [0, 0, 0, 2080068], [0, 0, 0, 2612214]⟩) (.active ⟨[0, 0, 0, 3013360], [0, 0, 0, 2481214], [0, 0, 0, 1949068], [0, 0, 0, 1416922], [0, 0, 0, 884776]⟩))⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p36_531 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_531 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_532 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 152137529462849343⟩), (false, ⟨false, 141270563072645818⟩), (false, ⟨false, 135837079877544056⟩), (false, ⟨false, 133120338279993175⟩), (true, ⟨false, 152137529462849343⟩), (true, ⟨false, 141270563072645818⟩), (true, ⟨false, 135837079877544056⟩), (true, ⟨false, 133120338279993175⟩)], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p36_532 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_532 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_533 : SlimCountTreeJ := .split 0 t_bn_p36_531 t_bn_p36_532

private theorem ok_bn_p36_533 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_533 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_531 ok_bn_p36_532

private def t_bn_p36_534 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) .leafJointInward))

private theorem ok_bn_p36_534 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_534 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_535 : SlimCountTreeJ := .split 1 t_bn_p36_533 t_bn_p36_534

private theorem ok_bn_p36_535 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_535 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 16000000⟩, lamU := ⟨1595133, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 16000000⟩, lamU := ⟨2126844, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_533 ok_bn_p36_534

private def t_bn_p36_536 : SlimCountTreeJ := .split 3 t_bn_p36_530 t_bn_p36_535

private theorem ok_bn_p36_536 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_536 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_530 ok_bn_p36_535

private def t_bn_p36_537 : SlimCountTreeJ := .split 1 t_bn_p36_523 t_bn_p36_536

private theorem ok_bn_p36_537 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_537 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨531711, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 8000000⟩, lamU := ⟨1063422, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_523 ok_bn_p36_536

private def t_bn_p36_538 : SlimCountTreeJ := .split 3 t_bn_p36_520 t_bn_p36_537

private theorem ok_bn_p36_538 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_538 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_520 ok_bn_p36_537

private def t_bn_p36_539 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward))

private theorem ok_bn_p36_539 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_539 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_540 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p36_540 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_540 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_541 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 87551961969263538⟩), (false, ⟨false, 66126132159341532⟩), (false, ⟨false, 64787017796221406⟩), (false, ⟨false, 64452239205441374⟩), (false, ⟨false, 64368544557746366⟩), (false, ⟨false, 64326697233898862⟩), (true, ⟨false, 42851659619844011⟩), (true, ⟨false, 21425829809922005⟩), (true, ⟨false, 16069372357441503⟩), (true, ⟨false, 14730257994321377⟩), (true, ⟨false, 14060700812761314⟩), (true, ⟨false, 13725922221981283⟩)], [(false, ⟨false, 64250031628881364⟩), (false, ⟨false, 64230865227626989⟩), (false, ⟨false, 64221282026999802⟩), (false, ⟨false, 64216490426686208⟩), (false, ⟨false, 64206961037976605⟩), (false, ⟨false, 64202196343621803⟩)], .fast⟩, [], [4], 2, true⟩)) .leafJointInward))) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward))))

private theorem ok_bn_p36_541 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_541 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_542 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_542 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_542 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_543 : SlimCountTreeJ := .split 2 t_bn_p36_541 t_bn_p36_542

private theorem ok_bn_p36_543 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_543 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_541 ok_bn_p36_542

private def t_bn_p36_544 : SlimCountTreeJ := .split 0 t_bn_p36_540 t_bn_p36_543

private theorem ok_bn_p36_544 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_544 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_540 ok_bn_p36_543

private def t_bn_p36_545 : SlimCountTreeJ := .split 1 t_bn_p36_539 t_bn_p36_544

private theorem ok_bn_p36_545 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_545 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_539 ok_bn_p36_544

private def t_bn_p36_546 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_546 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_546 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_547 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 21366509], [0, 0, 0, 20579906], [0, 0, 0, 19793302], [0, 0, 0, 19006698], [0, 0, 0, 18220095]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 16012930], [0, 0, 0, 15426004], [0, 0, 0, 14839078], [0, 0, 0, 14252153], [0, 0, 0, 13665227]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 89607635928720370⟩), (false, ⟨false, 82955714840666656⟩), (false, ⟨false, 79629754296639799⟩), (false, ⟨false, 78798264160633085⟩), (false, ⟨false, 78590391626631406⟩), (false, ⟨false, 78486455359630567⟩), (true, ⟨false, 53215368704429705⟩), (true, ⟨false, 39911526528322278⟩), (true, ⟨false, 33259605440268565⟩), (true, ⟨false, 31596625168255136⟩), (true, ⟨false, 31388752634253457⟩), (true, ⟨false, 31362768567503247⟩)], [(false, ⟨false, 78476178458230337⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_547 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_547 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_548 : SlimCountTreeJ := .split 3 t_bn_p36_546 t_bn_p36_547

private theorem ok_bn_p36_548 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_548 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_546 ok_bn_p36_547

private def t_bn_p36_549 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_549 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_549 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_550 : SlimCountTreeJ := .split 2 t_bn_p36_548 t_bn_p36_549

private theorem ok_bn_p36_550 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_550 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_548 ok_bn_p36_549

private def t_bn_p36_551 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 89739931008996373⟩), (false, ⟨false, 83104546805977160⟩), (false, ⟨false, 79786854704467553⟩), (false, ⟨false, 79372143191778852⟩), (false, ⟨false, 79268465313606676⟩), (true, ⟨false, 53083073624153702⟩), (true, ⟨false, 39812305218115276⟩), (true, ⟨false, 33176921015096063⟩), (true, ⟨false, 32347497989718661⟩), (true, ⟨false, 31932786477029960⟩), (true, ⟨false, 31880947537943872⟩), (true, ⟨false, 31855028068400828⟩)], [(false, ⟨false, 79258062089014692⟩), (false, ⟨false, 79247661404272462⟩)], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 89874615739288058⟩), (false, ⟨false, 83256067127555305⟩), (false, ⟨false, 81601429974622117⟩), (false, ⟨false, 80774111398155523⟩), (false, ⟨false, 80360452109922226⟩), (false, ⟨false, 80153622465805577⟩), (false, ⟨false, 80050207643747253⟩), (false, ⟨false, 79998500232718091⟩), (true, ⟨false, 52948388893862017⟩), (true, ⟨false, 39711291670396512⟩), (true, ⟨false, 33092743058663760⟩), (true, ⟨false, 32679083770430463⟩), (true, ⟨false, 32472254126313814⟩), (true, ⟨false, 32368839304255490⟩), (true, ⟨false, 32317131893226328⟩), (true, ⟨false, 32291278187711747⟩)], [(false, ⟨false, 79987984540973146⟩)], .fast⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_551 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_551 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_552 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 21337231], [0, 0, 0, 20553704], [0, 0, 0, 19770178], [0, 0, 0, 18986651], [0, 0, 0, 18203124]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 21300849], [0, 0, 0, 20520630], [0, 0, 0, 19740412], [0, 0, 0, 18960193], [0, 0, 0, 18179974]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 89739931008996373⟩), (false, ⟨false, 83104546805977160⟩), (false, ⟨false, 79786854704467553⟩), (false, ⟨false, 79372143191778852⟩), (false, ⟨false, 79268465313606676⟩), (true, ⟨false, 53083073624153702⟩), (true, ⟨false, 39812305218115276⟩), (true, ⟨false, 33176921015096063⟩), (true, ⟨false, 32347497989718661⟩), (true, ⟨false, 31932786477029960⟩), (true, ⟨false, 31880947537943872⟩), (true, ⟨false, 31855028068400828⟩)], [(false, ⟨false, 79258062089014692⟩), (false, ⟨false, 79247661404272462⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 89874615739288058⟩), (false, ⟨false, 83256067127555305⟩), (false, ⟨false, 81601429974622117⟩), (false, ⟨false, 80774111398155523⟩), (false, ⟨false, 80360452109922226⟩), (false, ⟨false, 80153622465805577⟩), (false, ⟨false, 80050207643747253⟩), (false, ⟨false, 79998500232718091⟩), (true, ⟨false, 52948388893862017⟩), (true, ⟨false, 39711291670396512⟩), (true, ⟨false, 33092743058663760⟩), (true, ⟨false, 32679083770430463⟩), (true, ⟨false, 32472254126313814⟩), (true, ⟨false, 32368839304255490⟩), (true, ⟨false, 32317131893226328⟩), (true, ⟨false, 32291278187711747⟩)], [(false, ⟨false, 79987984540973146⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_552 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_552 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_553 : SlimCountTreeJ := .split 3 t_bn_p36_551 t_bn_p36_552

private theorem ok_bn_p36_553 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_553 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_551 ok_bn_p36_552

private def t_bn_p36_554 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_554 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_554 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_555 : SlimCountTreeJ := .split 2 t_bn_p36_553 t_bn_p36_554

private theorem ok_bn_p36_555 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_555 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_553 ok_bn_p36_554

private def t_bn_p36_556 : SlimCountTreeJ := .split 0 t_bn_p36_550 t_bn_p36_555

private theorem ok_bn_p36_556 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_556 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_550 ok_bn_p36_555

private def t_bn_p36_557 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 88427672539139849⟩), (false, ⟨false, 76381262396142608⟩), (false, ⟨false, 73369659860393297⟩), (false, ⟨false, 71863858592518642⟩), (false, ⟨false, 71110957958581314⟩), (true, ⟨false, 48185640571988963⟩), (true, ⟨false, 24092820285994481⟩), (true, ⟨false, 22587019018119825⟩), (true, ⟨false, 22210568701151161⟩), (true, ⟨false, 22116456121908995⟩), (true, ⟨false, 22069399832287912⟩)], [(false, ⟨false, 71095885240812060⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 25622123], [0, 0, 0, 24835519], [0, 0, 0, 24048916], [0, 0, 0, 23262312], [0, 0, 0, 22475708]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 88427672539139849⟩), (false, ⟨false, 76381262396142608⟩), (false, ⟨false, 73369659860393297⟩), (false, ⟨false, 71863858592518642⟩), (false, ⟨false, 71110957958581314⟩), (true, ⟨false, 48185640571988963⟩), (true, ⟨false, 24092820285994481⟩), (true, ⟨false, 22587019018119825⟩), (true, ⟨false, 22210568701151161⟩), (true, ⟨false, 22116456121908995⟩), (true, ⟨false, 22069399832287912⟩)], [(false, ⟨false, 71095885240812060⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p36_557 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_557 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_558 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 88573772568038509⟩), (false, ⟨false, 76563887432265933⟩), (false, ⟨false, 73561416148322789⟩), (false, ⟨false, 72060180506351217⟩), (false, ⟨false, 71872526051104770⟩), (true, ⟨false, 48039540543090303⟩), (true, ⟨false, 24019770271545151⟩), (true, ⟨false, 22518534629573579⟩), (true, ⟨false, 22495077822667773⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 19009608], [0, 0, 0, 18427083], [0, 0, 0, 17844557], [0, 0, 0, 17262031], [0, 0, 0, 16679505]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 88722502945906508⟩), (false, ⟨false, 76749800404600932⟩), (false, ⟨false, 73756624769274538⟩), (false, ⟨false, 73008330860442939⟩), (false, ⟨false, 72634183906027140⟩), (false, ⟨false, 72610799721376152⟩), (true, ⟨false, 47890810165222303⟩), (true, ⟨false, 23945405082611151⟩), (true, ⟨false, 23197111173779552⟩), (true, ⟨false, 23010037696571652⟩), (true, ⟨false, 22916500957967702⟩), (true, ⟨false, 22893116773316714⟩)], [(false, ⟨false, 72603041150345709⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 18964055], [0, 0, 0, 18383989], [0, 0, 0, 17803923], [0, 0, 0, 17223857], [0, 0, 0, 16643790]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 87551961969263538⟩), (false, ⟨false, 66126132159341532⟩), (false, ⟨false, 64787017796221406⟩), (false, ⟨false, 64452239205441374⟩), (false, ⟨false, 64368544557746366⟩), (false, ⟨false, 64326697233898862⟩), (true, ⟨false, 42851659619844011⟩), (true, ⟨false, 21425829809922005⟩), (true, ⟨false, 16069372357441503⟩), (true, ⟨false, 14730257994321377⟩), (true, ⟨false, 14060700812761314⟩), (true, ⟨false, 13725922221981283⟩)], [(false, ⟨false, 64250031628881364⟩), (false, ⟨false, 64230865227626989⟩), (false, ⟨false, 64221282026999802⟩), (false, ⟨false, 64216490426686208⟩), (false, ⟨false, 64206961037976605⟩), (false, ⟨false, 64202196343621803⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_558 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_558 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_559 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 88573772568038509⟩), (false, ⟨false, 76563887432265933⟩), (false, ⟨false, 73561416148322789⟩), (false, ⟨false, 72060180506351217⟩), (false, ⟨false, 71872526051104770⟩), (true, ⟨false, 48039540543090303⟩), (true, ⟨false, 24019770271545151⟩), (true, ⟨false, 22518534629573579⟩), (true, ⟨false, 22495077822667773⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 88722502945906508⟩), (false, ⟨false, 76749800404600932⟩), (false, ⟨false, 73756624769274538⟩), (false, ⟨false, 73008330860442939⟩), (false, ⟨false, 72634183906027140⟩), (false, ⟨false, 72610799721376152⟩), (true, ⟨false, 47890810165222303⟩), (true, ⟨false, 23945405082611151⟩), (true, ⟨false, 23197111173779552⟩), (true, ⟨false, 23010037696571652⟩), (true, ⟨false, 22916500957967702⟩), (true, ⟨false, 22893116773316714⟩)], [(false, ⟨false, 72603041150345709⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 87551961969263538⟩), (false, ⟨false, 66126132159341532⟩), (false, ⟨false, 64787017796221406⟩), (false, ⟨false, 64452239205441374⟩), (false, ⟨false, 64368544557746366⟩), (false, ⟨false, 64326697233898862⟩), (true, ⟨false, 42851659619844011⟩), (true, ⟨false, 21425829809922005⟩), (true, ⟨false, 16069372357441503⟩), (true, ⟨false, 14730257994321377⟩), (true, ⟨false, 14060700812761314⟩), (true, ⟨false, 13725922221981283⟩)], [(false, ⟨false, 64250031628881364⟩), (false, ⟨false, 64230865227626989⟩), (false, ⟨false, 64221282026999802⟩), (false, ⟨false, 64216490426686208⟩), (false, ⟨false, 64206961037976605⟩), (false, ⟨false, 64202196343621803⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_559 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_559 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_560 : SlimCountTreeJ := .split 3 t_bn_p36_558 t_bn_p36_559

private theorem ok_bn_p36_560 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_560 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_558 ok_bn_p36_559

private def t_bn_p36_561 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_561 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_561 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_562 : SlimCountTreeJ := .split 2 t_bn_p36_560 t_bn_p36_561

private theorem ok_bn_p36_562 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_562 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_560 ok_bn_p36_561

private def t_bn_p36_563 : SlimCountTreeJ := .split 0 t_bn_p36_557 t_bn_p36_562

private theorem ok_bn_p36_563 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_563 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_557 ok_bn_p36_562

private def t_bn_p36_564 : SlimCountTreeJ := .split 1 t_bn_p36_556 t_bn_p36_563

private theorem ok_bn_p36_564 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_564 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_556 ok_bn_p36_563

private def t_bn_p36_565 : SlimCountTreeJ := .split 3 t_bn_p36_545 t_bn_p36_564

private theorem ok_bn_p36_565 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_565 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_545 ok_bn_p36_564

private def t_bn_p36_566 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_566 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_566 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_567 : SlimCountTreeJ := .split 1 t_bn_p36_565 t_bn_p36_566

private theorem ok_bn_p36_567 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_567 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_565 ok_bn_p36_566

private def t_bn_p36_568 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 117139532852078655⟩), (false, ⟨false, 109166242026305484⟩), (false, ⟨false, 105179596613418898⟩), (true, ⟨false, 95679489909278052⟩), (true, ⟨false, 79732908257731710⟩), (true, ⟨false, 75746262844845124⟩), (true, ⟨false, 73752940138401831⟩), (true, ⟨false, 72756278785180185⟩), (true, ⟨false, 72257948108569362⟩)], [(false, ⟨false, 105159157269261032⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 11567807], [0, 0, 0, 10982905], [0, 0, 0, 10398003], [0, 0, 0, 9813101], [0, 0, 0, 9228200]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 0 (.slim (.leaf ⟨⟨[(false, ⟨false, 113139314035829830⟩), (false, ⟨false, 105718391386499768⟩), (false, ⟨false, 102007930061834737⟩), (false, ⟨false, 101080314730668479⟩), (false, ⟨false, 100616507065085350⟩), (false, ⟨false, 100384603232293786⟩), (false, ⟨false, 100268651315898004⟩), (true, ⟨false, 89051071791960735⟩), (true, ⟨false, 74209226493300612⟩), (true, ⟨false, 66788303843970551⟩), (true, ⟨false, 64933073181638035⟩), (true, ⟨false, 64469265516054906⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11661427], [0, 0, 0, 11074501], [0, 0, 0, 10487575], [0, 0, 0, 9900650], [0, 0, 0, 9313724]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward))))

private theorem ok_bn_p36_568 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_568 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_569 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_569 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_569 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_570 : SlimCountTreeJ := .split 2 t_bn_p36_568 t_bn_p36_569

private theorem ok_bn_p36_570 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_570 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_568 ok_bn_p36_569

private def t_bn_p36_571 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_571 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_571 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_572 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_572 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_572 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_573 : SlimCountTreeJ := .split 3 t_bn_p36_571 t_bn_p36_572

private theorem ok_bn_p36_573 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_573 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_571 ok_bn_p36_572

private def t_bn_p36_574 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_574 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_574 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_575 : SlimCountTreeJ := .split 2 t_bn_p36_573 t_bn_p36_574

private theorem ok_bn_p36_575 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_575 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_573 ok_bn_p36_574

private def t_bn_p36_576 : SlimCountTreeJ := .split 0 t_bn_p36_570 t_bn_p36_575

private theorem ok_bn_p36_576 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_576 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_570 ok_bn_p36_575

private def t_bn_p36_577 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p36_577 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_577 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_578 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18500552], [0, 0, 0, 17717025], [0, 0, 0, 16933499], [0, 0, 0, 16149972], [0, 0, 0, 15366445]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18476656], [0, 0, 0, 17696437], [0, 0, 0, 16916219], [0, 0, 0, 16136000], [0, 0, 0, 15355781]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 87551961969263538⟩), (false, ⟨false, 66126132159341532⟩), (false, ⟨false, 64787017796221406⟩), (false, ⟨false, 64452239205441374⟩), (false, ⟨false, 64368544557746366⟩), (false, ⟨false, 64326697233898862⟩), (true, ⟨false, 42851659619844011⟩), (true, ⟨false, 21425829809922005⟩), (true, ⟨false, 16069372357441503⟩), (true, ⟨false, 14730257994321377⟩), (true, ⟨false, 14060700812761314⟩), (true, ⟨false, 13725922221981283⟩)], [(false, ⟨false, 64250031628881364⟩), (false, ⟨false, 64230865227626989⟩), (false, ⟨false, 64221282026999802⟩), (false, ⟨false, 64216490426686208⟩), (false, ⟨false, 64206961037976605⟩), (false, ⟨false, 64202196343621803⟩)], (.coupledZero 12)⟩, [], [4], 1, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_578 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_578 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_579 : SlimCountTreeJ :=
  (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_579 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_579 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_580 : SlimCountTreeJ := .split 3 t_bn_p36_578 t_bn_p36_579

private theorem ok_bn_p36_580 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_580 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_578 ok_bn_p36_579

private def t_bn_p36_581 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_581 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_581 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_582 : SlimCountTreeJ := .split 2 t_bn_p36_580 t_bn_p36_581

private theorem ok_bn_p36_582 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_582 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_580 ok_bn_p36_581

private def t_bn_p36_583 : SlimCountTreeJ := .split 0 t_bn_p36_577 t_bn_p36_582

private theorem ok_bn_p36_583 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_583 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_577 ok_bn_p36_582

private def t_bn_p36_584 : SlimCountTreeJ := .split 1 t_bn_p36_576 t_bn_p36_583

private theorem ok_bn_p36_584 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_584 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_576 ok_bn_p36_583

private def t_bn_p36_585 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 4, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 113211619926177218⟩), (false, ⟨false, 105808773749434004⟩), (false, ⟨false, 103958062205248200⟩), (false, ⟨false, 103726723262224974⟩), (false, ⟨false, 103611053790713361⟩), (false, ⟨false, 103582136422835458⟩), (true, ⟨false, 88834154120918568⟩), (true, ⟨false, 74028461767432140⟩), (true, ⟨false, 70327038679060533⟩), (true, ⟨false, 68476327134874729⟩), (true, ⟨false, 67550971362781827⟩), (true, ⟨false, 67319632419758601⟩), (true, ⟨false, 67261797684002794⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 570493], [0, 0, 0, 1296416], [0, 0, 0, 2022340], [0, 0, 0, 2748264], [0, 0, 0, 3474187]⟩) (.active ⟨[0, 0, 0, 2790064], [0, 0, 0, 2064141], [0, 0, 0, 1338217], [0, 0, 0, 612293], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward))

private theorem ok_bn_p36_585 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_585 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_586 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 109102245509176153⟩), (false, ⟨false, 102224478608687988⟩), (false, ⟨false, 98785595158443905⟩), (false, ⟨false, 98678130050623777⟩), (false, ⟨false, 98651263773668745⟩), (true, ⟨false, 82533202805857977⟩), (true, ⟨false, 68777669004881647⟩), (true, ⟨false, 61899902104393482⟩), (true, ⟨false, 60180460379271441⟩), (true, ⟨false, 59965530163631185⟩), (true, ⟨false, 59938663886676153⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9386248], [0, 0, 0, 8801346], [0, 0, 0, 8216444], [0, 0, 0, 7631543], [0, 0, 0, 7046641]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8931039], [0, 0, 0, 8144317], [0, 0, 0, 7357594], [0, 0, 0, 6570871], [0, 0, 0, 5784149]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [243803, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p36_586 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_7 spec_bn_p36 5
      { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_586 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_587 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 0 (.slim (.leaf ⟨⟨[(false, ⟨false, 109215690170837976⟩), (false, ⟨false, 102366284435765267⟩), (false, ⟨false, 98941581568228912⟩), (false, ⟨false, 98727537639007889⟩), (false, ⟨false, 98620515674397378⟩), (false, ⟨false, 98593760183244750⟩), (true, ⟨false, 82192868820872507⟩), (true, ⟨false, 68494057350727089⟩), (true, ⟨false, 61644651615654380⟩), (true, ⟨false, 59932300181886202⟩), (true, ⟨false, 59718256252665179⟩), (true, ⟨false, 59611234288054668⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9389142], [0, 0, 0, 8806616], [0, 0, 0, 8224090], [0, 0, 0, 7641565], [0, 0, 0, 7059039]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 719528], [0, 0, 0, 1445452], [0, 0, 0, 2171375], [0, 0, 0, 2897299], [0, 0, 0, 3623223]⟩) (.active ⟨[0, 0, 0, 2614995], [0, 0, 0, 1889071], [0, 0, 0, 1163147], [0, 0, 0, 437224], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 2, true⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p36_587 :
    checkJointSubtreeFast sqN_bn_p36 pc_bn_p36_8 spec_bn_p36 5
      { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_587 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_588 : SlimCountTreeJ := .split 0 t_bn_p36_586 t_bn_p36_587

private theorem ok_bn_p36_588 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_588 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨72, 200⟩, pU := ⟨73, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨73, 200⟩, pU := ⟨74, 200⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p36_7_eq pc_bn_p36_8_eq ok_bn_p36_586 ok_bn_p36_587

private def t_bn_p36_589 : SlimCountTreeJ := .split 1 t_bn_p36_585 t_bn_p36_588

private theorem ok_bn_p36_589 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_589 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_585 ok_bn_p36_588

private def t_bn_p36_590 : SlimCountTreeJ := .split 3 t_bn_p36_584 t_bn_p36_589

private theorem ok_bn_p36_590 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_590 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_584 ok_bn_p36_589

private def t_bn_p36_591 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_591 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_591 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_592 : SlimCountTreeJ := .split 1 t_bn_p36_590 t_bn_p36_591

private theorem ok_bn_p36_592 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_592 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_590 ok_bn_p36_591

private def t_bn_p36_593 : SlimCountTreeJ := .split 3 t_bn_p36_567 t_bn_p36_592

private theorem ok_bn_p36_593 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_593 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_567 ok_bn_p36_592

private def t_bn_p36_594 : SlimCountTreeJ := .split 1 t_bn_p36_538 t_bn_p36_593

private theorem ok_bn_p36_594 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_594 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_538 ok_bn_p36_593

private def t_bn_p36_595 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p36_595 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_595 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_596 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 3, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2582941], [0, 0, 0, 3122641], [0, 0, 0, 3662340], [0, 0, 0, 4202040], [0, 0, 0, 4741740]⟩) (.active ⟨[0, 0, 0, 777616], [0, 0, 0, 237916], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 3, true⟩))) .leafJointInward))

private theorem ok_bn_p36_596 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_596 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_597 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 3 (.slim (.leaf ⟨⟨[(false, ⟨false, 109070822508618746⟩), (false, ⟨false, 102185199857991229⟩), (false, ⟨false, 100463794195334350⟩), (false, ⟨false, 100033442779670130⟩), (false, ⟨false, 100006545816191116⟩), (true, ⟨false, 82627471807530195⟩), (true, ⟨false, 68856226506275162⟩), (true, ⟨false, 61970603855647646⟩), (true, ⟨false, 61540252439983426⟩), (true, ⟨false, 61486458513025398⟩), (true, ⟨false, 61459561549546384⟩)], [(false, ⟨false, 99988586051758717⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 4723600], [0, 0, 0, 4138699], [0, 0, 0, 4032736], [0, 0, 0, 4564882], [0, 0, 0, 5097028]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) .leafJointInward)) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3623223], [0, 0, 0, 4349146], [0, 0, 0, 5075069], [0, 0, 0, 5800993], [0, 0, 0, 6526917]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2092859], [0, 0, 0, 2502402], [0, 0, 0, 2911944], [0, 0, 0, 3321487], [0, 0, 0, 3731030]⟩) (.active ⟨[0, 0, 0, 1215964], [0, 0, 0, 806421], [0, 0, 0, 396879], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3731030], [0, 0, 0, 4140573], [0, 0, 0, 4550116], [0, 0, 0, 4959658], [0, 0, 0, 5369201]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward))

private theorem ok_bn_p36_597 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_597 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_598 : SlimCountTreeJ := .split 1 t_bn_p36_596 t_bn_p36_597

private theorem ok_bn_p36_598 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_598 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2126844, 16000000⟩, lamU := ⟨2658555, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨2658555, 16000000⟩, lamU := ⟨3190266, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_596 ok_bn_p36_597

private def t_bn_p36_599 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 144375424400322234⟩), (false, ⟨false, 142046788522897682⟩), (false, ⟨false, 141464629553541544⟩), (false, ⟨false, 141173550068863475⟩), (false, ⟨false, 141137165133278716⟩), (true, ⟨false, 144375424400322234⟩), (true, ⟨false, 142046788522897682⟩), (true, ⟨false, 141464629553541544⟩), (true, ⟨false, 141173550068863475⟩), (true, ⟨false, 141137165133278716⟩)], [], (.coupledZero 21)⟩, [], [2, 3, 4, 6, 8], 4, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p36_599 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_599 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_600 : SlimCountTreeJ := .split 3 t_bn_p36_598 t_bn_p36_599

private theorem ok_bn_p36_600 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_600 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_598 ok_bn_p36_599

private def t_bn_p36_601 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_601 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_601 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_602 : SlimCountTreeJ := .split 1 t_bn_p36_600 t_bn_p36_601

private theorem ok_bn_p36_602 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_602 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1063422, 8000000⟩, lamU := ⟨1595133, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨1595133, 8000000⟩, lamU := ⟨2126844, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_600 ok_bn_p36_601

private def t_bn_p36_603 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 146704060277746786⟩), (false, ⟨false, 145539742339034510⟩), (false, ⟨false, 144957583369678372⟩), (false, ⟨false, 144884813498508854⟩), (false, ⟨false, 144848428562924095⟩), (true, ⟨false, 146704060277746786⟩), (true, ⟨false, 145539742339034510⟩), (true, ⟨false, 144957583369678372⟩), (true, ⟨false, 144884813498508854⟩), (true, ⟨false, 144848428562924095⟩)], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)

private theorem ok_bn_p36_603 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_603 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_604 : SlimCountTreeJ := .split 3 t_bn_p36_602 t_bn_p36_603

private theorem ok_bn_p36_604 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_604 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_602 ok_bn_p36_603

private def t_bn_p36_605 : SlimCountTreeJ := .split 1 t_bn_p36_595 t_bn_p36_604

private theorem ok_bn_p36_605 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_605 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_595 ok_bn_p36_604

private def t_bn_p36_606 : SlimCountTreeJ := .split 3 t_bn_p36_594 t_bn_p36_605

private theorem ok_bn_p36_606 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_606 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_594 ok_bn_p36_605

private def t_bn_p36_607 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_607 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 2000000⟩, lamU := ⟨1063422, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_607 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_608 : SlimCountTreeJ := .split 1 t_bn_p36_606 t_bn_p36_607

private theorem ok_bn_p36_608 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 5
      spec_bn_p36.rootBoxShift t_bn_p36_608 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 2000000⟩, lamU := ⟨1063422, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_606 ok_bn_p36_607

private def t_bn_p36_609 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_609 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_609 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_610 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward))) (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 2, true⟩))))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_bn_p36_610 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_610 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_611 : SlimCountTreeJ := .split 1 t_bn_p36_609 t_bn_p36_610

private theorem ok_bn_p36_611 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_611 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨531711, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 4000000⟩, lamU := ⟨1063422, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_609 ok_bn_p36_610

private def t_bn_p36_612 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_612 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_612 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_613 : SlimCountTreeJ := .split 3 t_bn_p36_611 t_bn_p36_612

private theorem ok_bn_p36_613 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_613 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_611 ok_bn_p36_612

private def t_bn_p36_614 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p36_614 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 2000000⟩, lamU := ⟨1063422, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ } t_bn_p36_614 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_615 : SlimCountTreeJ := .split 1 t_bn_p36_613 t_bn_p36_614

private theorem ok_bn_p36_615 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 6
      spec_bn_p36.rootBoxShift t_bn_p36_615 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨531711, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ }) (rBox := { pL := ⟨36, 100⟩, pU := ⟨37, 100⟩, lamL := ⟨531711, 2000000⟩, lamU := ⟨1063422, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨86177, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p36_613 ok_bn_p36_614

private def t_bn_p36_616 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_616 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 7
      spec_bn_p36.rootBoxShift t_bn_p36_616 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_617 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_617 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 8
      spec_bn_p36.rootBoxShift t_bn_p36_617 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_618 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_618 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 9
      spec_bn_p36.rootBoxShift t_bn_p36_618 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_619 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_619 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 10
      spec_bn_p36.rootBoxShift t_bn_p36_619 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_620 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_620 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 11
      spec_bn_p36.rootBoxShift t_bn_p36_620 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_621 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_621 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 12
      spec_bn_p36.rootBoxShift t_bn_p36_621 = true := by
  prawitz_kernel_rfl

private def t_bn_p36_622 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p36_622 :
    checkJointSubtreeFast sqN_bn_p36 rc0_bn_p36 spec_bn_p36 13
      spec_bn_p36.rootBoxShift t_bn_p36_622 = true := by
  prawitz_kernel_rfl

private def roots_bn_p36 : List SlimCountTreeJ :=
  [t_bn_p36_1, t_bn_p36_2, t_bn_p36_3, t_bn_p36_4, t_bn_p36_519, t_bn_p36_608, t_bn_p36_615, t_bn_p36_616, t_bn_p36_617, t_bn_p36_618, t_bn_p36_619, t_bn_p36_620, t_bn_p36_621, t_bn_p36_622]

private theorem roots_bn_p36_ok :
    checkJointCountForestFast spec_bn_p36 roots_bn_p36 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p36_eq rc0_bn_p36_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p36_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p36_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p36_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p36_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p36_519
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p36_608
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p36_615
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p36_616
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p36_617
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p36_618
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p36_619
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p36_620
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p36_621
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p36_622
    (by decide)))))))))))))))

theorem bn_p36_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p36 P H) :
    Real.sqrt (spec_bn_p36.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p36.n H - gaussianCDF (H / Real.sqrt (spec_bn_p36.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p36_ok

end BerryEsseen.Data.Finite12To14.N13

end
