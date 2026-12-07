module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p34 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨34, 100⟩, pU := ⟨35, 100⟩,
    lamMax := ⟨492239, 1000000⟩, d0 := ⟨152613, 1000000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨3, 2⟩, rPos := ⟨12, 5⟩,
    outer0 := ⟨410473, 1000000⟩, outer1 := ⟨137689, 250000⟩,
    hMinus := ⟨1946653, 1000000⟩, hPlus := ⟨14151, 8000⟩,
    dCap := ⟨1281557, 1000000⟩,
    bCharge := ⟨53081, 500000⟩, gCharge := ⟨7701801, 1000000⟩, hCharge := ⟨2387853, 1000000⟩,
    gapA := ⟨84063, 200000⟩, gapB := ⟨62003, 62500⟩,
    quads := [
    { a := ⟨false, 1015869, 1000000⟩, fPlus := ⟨false, 451013, 1000000⟩, fMinus := ⟨false, 463043, 500000⟩, qBudget := ⟨430927, 1000000⟩ },
    { a := ⟨false, 267673, 250000⟩, fPlus := ⟨false, 451013, 1000000⟩, fMinus := ⟨false, 463043, 500000⟩, qBudget := ⟨7671, 15625⟩ },
    { a := ⟨false, 1016281, 1000000⟩, fPlus := ⟨false, 450901, 1000000⟩, fMinus := ⟨false, 926471, 1000000⟩, qBudget := ⟨431191, 1000000⟩ },
    { a := ⟨false, 33473, 31250⟩, fPlus := ⟨false, 450901, 1000000⟩, fMinus := ⟨false, 926471, 1000000⟩, qBudget := ⟨24561, 50000⟩ },
    { a := ⟨false, 947581, 1000000⟩, fPlus := ⟨false, 224173, 500000⟩, fMinus := ⟨false, 116903, 125000⟩, qBudget := ⟨437197, 1000000⟩ },
    { a := ⟨false, 499809, 500000⟩, fPlus := ⟨false, 224173, 500000⟩, fMinus := ⟨false, 116903, 125000⟩, qBudget := ⟨497499, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 181511, 1000000⟩, ⟨false, 307221, 1000000⟩)),
    useAlloc := false }

private def sqN_bn_p34 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_bn_p34_eq :
    sqN_bn_p34 = sqrtCheckedF (DInterval.ofNat spec_bn_p34.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p34 : ProbSlabCache :=
  { n := 13, pL := ⟨34, 100⟩, pU := ⟨35, 100⟩,
    massTbl := [(⟨false, 4262588178714592⟩, ⟨false, 5198414458078834⟩), (⟨false, 29838117251002138⟩, ⟨false, 34813624098043102⟩), (⟨false, 96400071118622310⟩, ⟨false, 107605747212133248⟩), (⟨false, 190328345541895132⟩, ⟨false, 203255300289584972⟩), (⟨false, 256211234383320645⟩, ⟨false, 261768189766890235⟩), (⟨false, 242730503238387879⟩, ⟨false, 248327811786911571⟩), (⟨false, 166723982022327444⟩, ⟨false, 178286634103423560⟩), (⟨false, 85888111950894396⟩, ⟨false, 96000495286459764⟩), (⟨false, 33184043253754965⟩, ⟨false, 38769430788763389⟩), (⟨false, 9497116756124855⟩, ⟨false, 11597692970997705⟩), (⟨false, 1956981634595416⟩, ⟨false, 2497964639907308⟩), (⟨false, 274947832959618⟩, ⟨false, 366833968098312⟩), (⟨false, 23606632122788⟩, ⟨false, 32920997137028⟩), (⟨false, 935460946591⟩, ⟨false, 1363591597392⟩)],
    cumHiTbl := [⟨false, 5198414458078834⟩, ⟨false, 40012038556121936⟩, ⟨false, 147617785768255184⟩, ⟨false, 350873086057840156⟩, ⟨false, 612641275824730391⟩, ⟨false, 855371779063119557⟩, ⟨false, 1022095761085448717⟩, ⟨false, 1107983873036344829⟩, ⟨false, 1141167916290101081⟩, ⟨false, 1150665033046226651⟩, ⟨false, 1152622014680822353⟩, ⟨false, 1152896962513782127⟩, ⟨false, 1152920569145904941⟩, ⟨false, 1152921504606851533⟩],
    cdfMidTbl := [⟨⟨false, 4709086193925088⟩, ⟨false, 4709086193925091⟩⟩, ⟨⟨false, 36953745094312905⟩, ⟨false, 36953745094312934⟩⟩, ⟨⟨false, 138856712916912537⟩, ⟨false, 138856712916912644⟩⟩, ⟨⟨false, 335661681307123861⟩, ⟨false, 335661681307124540⟩⟩, ⟨⟨false, 594813261820952006⟩, ⟨false, 594813261820953400⟩⟩, ⟨⟨false, 840512699224137629⟩, ⟨false, 840512699224140310⟩⟩, ⟨⟨false, 1013064975873703013⟩, ⟨false, 1013064975873707410⟩⟩, ⟨⟨false, 1103951289528817133⟩, ⟨false, 1103951289528823246⟩⟩, ⟨⟨false, 1139854852365856745⟩, ⟨false, 1139854852365864145⟩⟩, ⟨⟨false, 1150360983984837600⟩, ⟨false, 1150360983984845715⟩⟩, ⟨⟨false, 1152574489577844022⟩, ⟨false, 1152574489577852709⟩⟩, ⟨⟨false, 1152892460193910840⟩, ⟨false, 1152892460193919683⟩⟩, ⟨⟨false, 1152920373644939602⟩, ⟨false, 1152920373644948471⟩⟩, ⟨⟨false, 1152921504606842705⟩, ⟨false, 1152921504606851575⟩⟩] }

private theorem rc0_bn_p34_eq :
    rc0_bn_p34 = buildProbSlabCache spec_bn_p34.n
      spec_bn_p34.rootBoxShift.pL spec_bn_p34.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p34_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_1 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 0
      spec_bn_p34.rootBoxShift t_bn_p34_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_2 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 1
      spec_bn_p34.rootBoxShift t_bn_p34_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_3 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 2
      spec_bn_p34.rootBoxShift t_bn_p34_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_4 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)) .leafJointInward))))

private theorem ok_bn_p34_4 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 3
      spec_bn_p34.rootBoxShift t_bn_p34_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_5 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) (.split 0 .leafJointInward .leafJointInward))))

private theorem ok_bn_p34_5 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_6 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 .leafJointInward (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[(false, ⟨false, 139523493536174383⟩), (false, ⟨false, 129557529712161927⟩), (false, ⟨false, 124574547800155699⟩), (false, ⟨false, 123951675061154920⟩), (false, ⟨false, 123640238691654531⟩), (false, ⟨false, 123562379599279433⟩), (false, ⟨false, 123523450053091884⟩), (true, ⟨false, 139523493536174383⟩), (true, ⟨false, 129557529712161927⟩), (true, ⟨false, 124574547800155699⟩), (true, ⟨false, 123951675061154920⟩), (true, ⟨false, 123640238691654531⟩), (true, ⟨false, 123562379599279433⟩), (true, ⟨false, 123523450053091884⟩)], [], .fast⟩, [], [6], 4, true⟩)))))))

private theorem ok_bn_p34_6 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨492239, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_6 = true := by
  prawitz_kernel_rfl

private def pc_bn_p34_7 : ProbSlabCache :=
  { n := 13, pL := ⟨68, 200⟩, pU := ⟨69, 200⟩,
    massTbl := [(⟨false, 4709086193925088⟩, ⟨false, 5198414458078834⟩), (⟨false, 32244658900387817⟩, ⟨false, 34813624098043102⟩), (⟨false, 101902967822599632⟩, ⟨false, 107605747212133248⟩), (⟨false, 196804968390211324⟩, ⟨false, 203255300289584972⟩), (⟨false, 259151580513828145⟩, ⟨false, 261768189766890235⟩), (⟨false, 242730503238387879⟩, ⟨false, 245699437403186910⟩), (⟨false, 166723982022327444⟩, ⟨false, 172552276649567100⟩), (⟨false, 85888111950894396⟩, ⟨false, 90886313655115836⟩), (⟨false, 33184043253754965⟩, ⟨false, 35903562837040899⟩), (⟨false, 9497116756124855⟩, ⟨false, 10506131618981570⟩), (⟨false, 1956981634595416⟩, ⟨false, 2213505593006994⟩), (⟨false, 274947832959618⟩, ⟨false, 317970616066974⟩), (⟨false, 23606632122788⟩, ⟨false, 27913451028788⟩), (⟨false, 935460946591⟩, ⟨false, 1130961903104⟩)],
    cumHiTbl := [⟨false, 5198414458078834⟩, ⟨false, 40012038556121936⟩, ⟨false, 147617785768255184⟩, ⟨false, 350873086057840156⟩, ⟨false, 612641275824730391⟩, ⟨false, 855371779063119557⟩, ⟨false, 1022095761085448717⟩, ⟨false, 1107983873036344829⟩, ⟨false, 1141167916290101081⟩, ⟨false, 1150665033046226651⟩, ⟨false, 1152622014680822353⟩, ⟨false, 1152896962513782127⟩, ⟨false, 1152920569145904941⟩, ⟨false, 1152921504606851533⟩],
    cdfMidTbl := [⟨⟨false, 4948169670140534⟩, ⟨false, 4948169670140536⟩⟩, ⟨⟨false, 38456497360331745⟩, ⟨false, 38456497360331773⟩⟩, ⟨⟨false, 143185947403438881⟩, ⟨false, 143185947403438987⟩⟩, ⟨⟨false, 343220524355229033⟩, ⟨false, 343220524355229425⟩⟩, ⟨⟨false, 603721827039594633⟩, ⟨false, 603721827039595740⟩⟩, ⟨⟨false, 847978942028052633⟩, ⟨false, 847978942028055027⟩⟩, ⟨⟨false, 1017627736722190821⟩, ⟨false, 1017627736722194931⟩⟩, ⟨⟨false, 1105999922551455873⟩, ⟨false, 1105999922551461699⟩⟩, ⟨⟨false, 1140525557889694632⟩, ⟨false, 1140525557889701745⟩⟩, ⟨⟨false, 1150517133811407017⟩, ⟨false, 1150517133811414845⟩⟩, ⟨⟨false, 1152599028718288521⟩, ⟨false, 1152599028718296635⟩⟩, ⟨⟨false, 1152894797403642195⟩, ⟨false, 1152894797403650387⟩⟩, ⟨⟨false, 1152920475673536641⟩, ⟨false, 1152920475673544859⟩⟩, ⟨⟨false, 1152921504606843321⟩, ⟨false, 1152921504606851540⟩⟩] }

private theorem pc_bn_p34_7_eq :
    pc_bn_p34_7 = buildProbSlabCache spec_bn_p34.n ⟨68, 200⟩ ⟨69, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p34_8 : ProbSlabCache :=
  { n := 13, pL := ⟨69, 200⟩, pU := ⟨70, 200⟩,
    massTbl := [(⟨false, 4262588178714592⟩, ⟨false, 4709086193925091⟩), (⟨false, 29838117251002138⟩, ⟨false, 32244658900387843⟩), (⟨false, 96400071118622310⟩, ⟨false, 101902967822599710⟩), (⟨false, 190328345541895132⟩, ⟨false, 196804968390211896⟩), (⟨false, 256211234383320645⟩, ⟨false, 259151580513828860⟩), (⟨false, 245699437403185623⟩, ⟨false, 248327811786911571⟩), (⟨false, 172552276649565384⟩, ⟨false, 178286634103423560⟩), (⟨false, 90886313655114120⟩, ⟨false, 96000495286459764⟩), (⟨false, 35903562837039612⟩, ⟨false, 38769430788763389⟩), (⟨false, 10506131618980855⟩, ⟨false, 11597692970997705⟩), (⟨false, 2213505593006422⟩, ⟨false, 2497964639907308⟩), (⟨false, 317970616066818⟩, ⟨false, 366833968098312⟩), (⟨false, 27913451028762⟩, ⟨false, 32920997137028⟩), (⟨false, 1130961903103⟩, ⟨false, 1363591597392⟩)],
    cumHiTbl := [⟨false, 4709086193925091⟩, ⟨false, 36953745094312934⟩, ⟨false, 138856712916912644⟩, ⟨false, 335661681307124540⟩, ⟨false, 594813261820953400⟩, ⟨false, 840512699224140310⟩, ⟨false, 1013064975873707410⟩, ⟨false, 1103951289528823246⟩, ⟨false, 1139854852365864145⟩, ⟨false, 1150360983984845715⟩, ⟨false, 1152574489577852709⟩, ⟨false, 1152892460193919683⟩, ⟨false, 1152920373644948471⟩, ⟨false, 1152921504606851575⟩],
    cdfMidTbl := [⟨⟨false, 4480705991847627⟩, ⟨false, 4480705991847629⟩⟩, ⟨⟨false, 35502298816631773⟩, ⟨false, 35502298816631788⟩⟩, ⟨⟨false, 134628767842953523⟩, ⟨false, 134628767842953616⟩⟩, ⟨⟨false, 328197568789627819⟩, ⟨false, 328197568789628198⟩⟩, ⟨⟨false, 585918481927440944⟩, ⟨false, 585918481927442038⟩⟩, ⟨⟨false, 832975081418172260⟩, ⟨false, 832975081418174641⟩⟩, ⟨⟨false, 1008407353853480720⟩, ⟨false, 1008407353853484817⟩⟩, ⟨⟨false, 1101836801625540548⟩, ⟨false, 1101836801625546361⟩⟩, ⟨⟨false, 1139154885649437224⟩, ⟨false, 1139154885649445611⟩⟩, ⟨⟨false, 1150196208934497864⟩, ⟨false, 1150196208934507681⟩⟩, ⟨⟨false, 1152548306921660216⟩, ⟨false, 1152548306921670319⟩⟩, ⟨⟨false, 1152889938708719246⟩, ⟨false, 1152889938708729505⟩⟩, ⟨⟨false, 1152920262347545051⟩, ⟨false, 1152920262347555323⟩⟩, ⟨⟨false, 1152921504606842659⟩, ⟨false, 1152921504606852933⟩⟩] }

private theorem pc_bn_p34_8_eq :
    pc_bn_p34_8 = buildProbSlabCache spec_bn_p34.n ⟨69, 200⟩ ⟨70, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p34_9 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_9 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_7 spec_bn_p34 4
      { pL := ⟨68, 200⟩, pU := ⟨69, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨492239, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_10 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩)))))

private theorem ok_bn_p34_10 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_8 spec_bn_p34 4
      { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨492239, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_10 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_11 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14264197], [0, 0, 0, 13303929], [0, 0, 0, 12343661], [0, 0, 0, 11383393], [0, 0, 0, 10423126]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14212490], [0, 0, 0, 13264690], [0, 0, 0, 12316891], [0, 0, 0, 11369091], [0, 0, 0, 10421292]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))) (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14547746], [0, 0, 0, 13587478], [0, 0, 0, 12627210], [0, 0, 0, 11666942], [0, 0, 0, 10706674]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14492133], [0, 0, 0, 13544334], [0, 0, 0, 12596535], [0, 0, 0, 11648735], [0, 0, 0, 10700936]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))))

private theorem ok_bn_p34_11 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_8 spec_bn_p34 4
      { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨492239, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_12 : SlimCountTreeJ := .split 3 t_bn_p34_10 t_bn_p34_11

private theorem ok_bn_p34_12 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_8 spec_bn_p34 4
      { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨492239, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨492239, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨492239, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_10 ok_bn_p34_11

private def t_bn_p34_13 : SlimCountTreeJ := .split 0 t_bn_p34_9 t_bn_p34_12

private theorem ok_bn_p34_13 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨492239, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_13 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨68, 200⟩, pU := ⟨69, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨492239, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨492239, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p34_7_eq pc_bn_p34_8_eq ok_bn_p34_9 ok_bn_p34_12

private def t_bn_p34_14 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_14 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_7 spec_bn_p34 4
      { pL := ⟨68, 200⟩, pU := ⟨69, 200⟩, lamL := ⟨492239, 16000000⟩, lamU := ⟨984478, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_14 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_15 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 22381207], [0, 0, 0, 21433408], [0, 0, 0, 20485609], [0, 0, 0, 19537809], [0, 0, 0, 18590010]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))))) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) .leafJointInward))) (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12722085], [0, 0, 0, 11410333], [0, 0, 0, 10098582], [0, 0, 0, 8786830], [0, 0, 0, 7475078]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12647829], [0, 0, 0, 11353110], [0, 0, 0, 10058390], [0, 0, 0, 8763671], [0, 0, 0, 7468951]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 139523493536174383⟩), (false, ⟨false, 129557529712161927⟩), (false, ⟨false, 124574547800155699⟩), (false, ⟨false, 124263111430655309⟩), (false, ⟨false, 124107393245905114⟩), (false, ⟨false, 124029534153530017⟩), (false, ⟨false, 123990604607342468⟩), (true, ⟨false, 139523493536174383⟩), (true, ⟨false, 129557529712161927⟩), (true, ⟨false, 124574547800155699⟩), (true, ⟨false, 124263111430655309⟩), (true, ⟨false, 124107393245905114⟩), (true, ⟨false, 124029534153530017⟩), (true, ⟨false, 123990604607342468⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 9527191], [0, 0, 0, 8609745], [0, 0, 0, 7692298], [0, 0, 0, 6774851], [0, 0, 0, 5857405]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p34_15 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_8 spec_bn_p34 4
      { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨492239, 16000000⟩, lamU := ⟨984478, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_16 : SlimCountTreeJ := .split 0 t_bn_p34_14 t_bn_p34_15

private theorem ok_bn_p34_16 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 16000000⟩, lamU := ⟨984478, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_16 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨68, 200⟩, pU := ⟨69, 200⟩, lamL := ⟨492239, 16000000⟩, lamU := ⟨984478, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨492239, 16000000⟩, lamU := ⟨984478, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p34_7_eq pc_bn_p34_8_eq ok_bn_p34_14 ok_bn_p34_15

private def t_bn_p34_17 : SlimCountTreeJ := .split 1 t_bn_p34_13 t_bn_p34_16

private theorem ok_bn_p34_17 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨492239, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨492239, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 16000000⟩, lamU := ⟨984478, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_13 ok_bn_p34_16

private def t_bn_p34_18 : SlimCountTreeJ := .split 3 t_bn_p34_6 t_bn_p34_17

private theorem ok_bn_p34_18 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨492239, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨492239, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨492239, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_6 ok_bn_p34_17

private def t_bn_p34_19 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)))) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p34_19 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 8000000⟩, lamU := ⟨984478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_19 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_20 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9155917], [0, 0, 0, 8241759], [0, 0, 0, 7327601], [0, 0, 0, 6413442], [0, 0, 0, 5499284]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 0 .leafJointInward .leafJointInward)))) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p34_20 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 8000000⟩, lamU := ⟨984478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_21 : SlimCountTreeJ := .split 3 t_bn_p34_19 t_bn_p34_20

private theorem ok_bn_p34_21 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 8000000⟩, lamU := ⟨984478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 8000000⟩, lamU := ⟨984478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 8000000⟩, lamU := ⟨984478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_19 ok_bn_p34_20

private def t_bn_p34_22 : SlimCountTreeJ := .split 1 t_bn_p34_18 t_bn_p34_21

private theorem ok_bn_p34_22 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨492239, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 8000000⟩, lamU := ⟨984478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_18 ok_bn_p34_21

private def t_bn_p34_23 : SlimCountTreeJ := .split 3 t_bn_p34_5 t_bn_p34_22

private theorem ok_bn_p34_23 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_5 ok_bn_p34_22

private def t_bn_p34_24 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_24 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 4000000⟩, lamU := ⟨984478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_24 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_25 : SlimCountTreeJ := .split 1 t_bn_p34_23 t_bn_p34_24

private theorem ok_bn_p34_25 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨492239, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 4000000⟩, lamU := ⟨984478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_23 ok_bn_p34_24

private def t_bn_p34_26 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 .leafJointInward (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[(false, ⟨false, 144334648485697637⟩), (false, ⟨false, 134025030736719234⟩), (false, ⟨false, 128870221862230033⟩), (false, ⟨false, 126292817424985432⟩), (false, ⟨false, 125004115206363132⟩), (false, ⟨false, 124359764097051982⟩), (false, ⟨false, 124037588542396407⟩), (false, ⟨false, 123997316598064460⟩), (true, ⟨false, 144334648485697637⟩), (true, ⟨false, 134025030736719234⟩), (true, ⟨false, 128870221862230033⟩), (true, ⟨false, 126292817424985432⟩), (true, ⟨false, 125004115206363132⟩), (true, ⟨false, 124359764097051982⟩), (true, ⟨false, 124037588542396407⟩), (true, ⟨false, 123997316598064460⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 4252560], [0, 0, 0, 5048296], [0, 0, 0, 6644614], [0, 0, 0, 8240931], [0, 0, 0, 9837249]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p34_26 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨492239, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_26 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_27 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 .leafJointInward (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7816634], [0, 0, 0, 7689430], [0, 0, 0, 9246441], [0, 0, 0, 10803453], [0, 0, 0, 12360465]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4098719], [0, 0, 0, 4026104], [0, 0, 0, 4824263], [0, 0, 0, 5622422], [0, 0, 0, 6420580]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6420580], [0, 0, 0, 7218739], [0, 0, 0, 8016898], [0, 0, 0, 8815057], [0, 0, 0, 9613215]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 .leafJointInward .leafJointInward)))

private theorem ok_bn_p34_27 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 8000000⟩, lamU := ⟨984478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_27 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_28 : SlimCountTreeJ := .split 1 t_bn_p34_26 t_bn_p34_27

private theorem ok_bn_p34_28 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨492239, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 8000000⟩, lamU := ⟨984478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_26 ok_bn_p34_27

private def t_bn_p34_29 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p34_29 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_29 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_30 : SlimCountTreeJ := .split 3 t_bn_p34_28 t_bn_p34_29

private theorem ok_bn_p34_30 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_28 ok_bn_p34_29

private def t_bn_p34_31 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_31 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 4000000⟩, lamU := ⟨984478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_31 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_32 : SlimCountTreeJ := .split 1 t_bn_p34_30 t_bn_p34_31

private theorem ok_bn_p34_32 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨492239, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 4000000⟩, lamU := ⟨984478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_30 ok_bn_p34_31

private def t_bn_p34_33 : SlimCountTreeJ := .split 3 t_bn_p34_25 t_bn_p34_32

private theorem ok_bn_p34_33 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨492239, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_33 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨492239, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨492239, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_25 ok_bn_p34_32

private def t_bn_p34_34 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_34 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 2000000⟩, lamU := ⟨984478, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_35 : SlimCountTreeJ := .split 1 t_bn_p34_33 t_bn_p34_34

private theorem ok_bn_p34_35 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      spec_bn_p34.rootBoxShift t_bn_p34_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨492239, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 2000000⟩, lamU := ⟨984478, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_33 ok_bn_p34_34

private def t_bn_p34_36 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 .leafJointInward .leafJointInward))))

private theorem ok_bn_p34_36 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_36 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_37 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 .leafJointInward (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p34_37 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨492239, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_38 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 .leafJointInward (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14494613], [0, 0, 0, 13696162], [0, 0, 0, 12897710], [0, 0, 0, 12099259], [0, 0, 0, 11300808]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))))) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩)) (.split 0 .leafJointInward .leafJointInward)))

private theorem ok_bn_p34_38 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 8000000⟩, lamU := ⟨984478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_38 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_39 : SlimCountTreeJ := .split 1 t_bn_p34_37 t_bn_p34_38

private theorem ok_bn_p34_39 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨492239, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 8000000⟩, lamU := ⟨984478, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_37 ok_bn_p34_38

private def t_bn_p34_40 : SlimCountTreeJ := .split 3 t_bn_p34_36 t_bn_p34_39

private theorem ok_bn_p34_40 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_40 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_36 ok_bn_p34_39

private def t_bn_p34_41 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_41 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 4000000⟩, lamU := ⟨984478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_41 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_42 : SlimCountTreeJ := .split 1 t_bn_p34_40 t_bn_p34_41

private theorem ok_bn_p34_42 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨492239, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_42 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨492239, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 4000000⟩, lamU := ⟨984478, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_40 ok_bn_p34_41

private def t_bn_p34_43 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward)

private theorem ok_bn_p34_43 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨492239, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_43 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_44 : SlimCountTreeJ := .split 3 t_bn_p34_42 t_bn_p34_43

private theorem ok_bn_p34_44 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨492239, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨492239, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨492239, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_42 ok_bn_p34_43

private def t_bn_p34_45 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_45 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 2000000⟩, lamU := ⟨984478, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ } t_bn_p34_45 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_46 : SlimCountTreeJ := .split 1 t_bn_p34_44 t_bn_p34_45

private theorem ok_bn_p34_46 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      spec_bn_p34.rootBoxShift t_bn_p34_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨492239, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨492239, 2000000⟩, lamU := ⟨984478, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨152613, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_44 ok_bn_p34_45

private def t_bn_p34_47 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_47 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 6
      spec_bn_p34.rootBoxShift t_bn_p34_47 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_48 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_48 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 7
      spec_bn_p34.rootBoxShift t_bn_p34_48 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_49 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_49 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 8
      spec_bn_p34.rootBoxShift t_bn_p34_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_50 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_50 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 9
      spec_bn_p34.rootBoxShift t_bn_p34_50 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_51 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_51 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 10
      spec_bn_p34.rootBoxShift t_bn_p34_51 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_52 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_52 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 11
      spec_bn_p34.rootBoxShift t_bn_p34_52 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_53 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_53 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 12
      spec_bn_p34.rootBoxShift t_bn_p34_53 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_54 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_54 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 13
      spec_bn_p34.rootBoxShift t_bn_p34_54 = true := by
  prawitz_kernel_rfl

private def roots_bn_p34 : List SlimCountTreeJ :=
  [t_bn_p34_1, t_bn_p34_2, t_bn_p34_3, t_bn_p34_4, t_bn_p34_35, t_bn_p34_46, t_bn_p34_47, t_bn_p34_48, t_bn_p34_49, t_bn_p34_50, t_bn_p34_51, t_bn_p34_52, t_bn_p34_53, t_bn_p34_54]

private theorem roots_bn_p34_ok :
    checkJointCountForestFast spec_bn_p34 roots_bn_p34 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p34_eq rc0_bn_p34_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p34_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p34_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p34_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p34_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p34_35
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p34_46
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p34_47
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p34_48
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p34_49
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p34_50
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p34_51
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p34_52
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p34_53
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p34_54
    (by decide)))))))))))))))

theorem bn_p34_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p34 P H) :
    Real.sqrt (spec_bn_p34.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p34.n H - gaussianCDF (H / Real.sqrt (spec_bn_p34.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p34_ok

end BerryEsseen.Data.Finite12To14.N13

end
