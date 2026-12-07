module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p42 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨42, 100⟩, pU := ⟨43, 100⟩,
    lamMax := ⟨307777, 1000000⟩, d0 := ⟨191, 1600⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨21, 10⟩,
    outer0 := ⟨197323, 500000⟩, outer1 := ⟨499223, 1000000⟩,
    hMinus := ⟨61679, 40000⟩, hPlus := ⟨61679, 40000⟩,
    dCap := ⟨499977, 500000⟩,
    bCharge := ⟨29, 1000000⟩, gCharge := ⟨2094087, 250000⟩, hCharge := ⟨162443, 50000⟩,
    gapA := ⟨9254, 15625⟩, gapB := ⟨884327, 1000000⟩,
    quads := [
    { a := ⟨false, 90109, 125000⟩, fPlus := ⟨false, 169159, 500000⟩, fMinus := ⟨false, 544757, 1000000⟩, qBudget := ⟨209457, 500000⟩ },
    { a := ⟨false, 779449, 1000000⟩, fPlus := ⟨false, 169159, 500000⟩, fMinus := ⟨false, 544757, 1000000⟩, qBudget := ⟨100791, 200000⟩ },
    { a := ⟨false, 360563, 500000⟩, fPlus := ⟨false, 42283, 125000⟩, fMinus := ⟨false, 544931, 1000000⟩, qBudget := ⟨419161, 1000000⟩ },
    { a := ⟨false, 389869, 500000⟩, fPlus := ⟨false, 42283, 125000⟩, fMinus := ⟨false, 544931, 1000000⟩, qBudget := ⟨504219, 1000000⟩ },
    { a := ⟨false, 121891, 200000⟩, fPlus := ⟨false, 336249, 1000000⟩, fMinus := ⟨false, 137867, 250000⟩, qBudget := ⟨428491, 1000000⟩ },
    { a := ⟨false, 661087, 1000000⟩, fPlus := ⟨false, 336249, 1000000⟩, fMinus := ⟨false, 137867, 250000⟩, qBudget := ⟨102837, 200000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 7783, 100000⟩, ⟨false, 20581, 100000⟩)),
    useAlloc := false }

private def sqN_b0_p42 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_b0_p42_eq :
    sqN_b0_p42 = sqrtCheckedF (DInterval.ofNat spec_b0_p42.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p42 : ProbSlabCache :=
  { n := 13, pL := ⟨42, 100⟩, pU := ⟨43, 100⟩,
    massTbl := [(⟨false, 772988198764567⟩, ⟨false, 969088982544913⟩), (⟨false, 7580708826480569⟩, ⟨false, 9122803180509005⟩), (⟨false, 34312682056701516⟩, ⟨false, 39637006922211582⟩), (⟨false, 94911687794267916⟩, ⟨false, 105243087345182358⟩), (⟨false, 179000112945330105⟩, ⟨false, 190526278814554540⟩), (⟨false, 243063311262605262⟩, ⟨false, 248341149627246819⟩), (⟨false, 239777661709065480⟩, ⟨false, 244484734135488132⟩), (⟨false, 173632099858288500⟩, ⟨false, 184435852067122656⟩), (⟨false, 94300192164414951⟩, ⟨false, 104351863669557075⟩), (⟨false, 37936858916718190⟩, ⟨false, 43734211869307245⟩), (⟨false, 10988607410359722⟩, ⟨false, 13196990248282412⟩), (⟨false, 2170163845933122⟩, ⟨false, 2715170242469568⟩), (⟨false, 261916326233302⟩, ⟨false, 341381053877760⟩), (⟨false, 14589503583287⟩, ⟨false, 19810236594796⟩)],
    cumHiTbl := [⟨false, 969088982544913⟩, ⟨false, 10091892163053918⟩, ⟨false, 49728899085265500⟩, ⟨false, 154971986430447858⟩, ⟨false, 345498265245002398⟩, ⟨false, 593839414872249217⟩, ⟨false, 833617076581316413⟩, ⟨false, 1007249176439606629⟩, ⟨false, 1101549368604022867⟩, ⟨false, 1139486227520742487⟩, ⟨false, 1150474834931102495⟩, ⟨false, 1152644998777035695⟩, ⟨false, 1152906915103269010⟩, ⟨false, 1152921504606852299⟩],
    cdfMidTbl := [⟨⟨false, 865927876204778⟩, ⟨false, 865927876204779⟩⟩, ⟨⟨false, 9186365295389812⟩, ⟨false, 9186365295389839⟩⟩, ⟨⟨false, 46085696458732174⟩, ⟨false, 46085696458732279⟩⟩, ⟨⟨false, 146088231640544008⟩, ⟨false, 146088231640544399⟩⟩, ⟨⟨false, 330875524911283453⟩, ⟨false, 330875524911284559⟩⟩, ⟨⟨false, 576722967262788304⟩, ⟨false, 576722967262790697⟩⟩, ⟨⟨false, 819007403203402228⟩, ⟨false, 819007403203406337⟩⟩, ⟨⟨false, 998087203681246780⟩, ⟨false, 998087203681252605⟩⟩, ⟨⟨false, 1097359701772225993⟩, ⟨false, 1097359701772233105⟩⟩, ⟨⟨false, 1138123771036637343⟩, ⟨false, 1138123771036645170⟩⟩, ⟨⟨false, 1150175756732202301⟩, ⟨false, 1150175756732210700⟩⟩, ⟨⟨false, 1152605208394154161⟩, ⟨false, 1152605208394162638⟩⟩, ⟨⟨false, 1152904488671351114⟩, ⟨false, 1152904488671359617⟩⟩, ⟨⟨false, 1152921504606843918⟩, ⟨false, 1152921504606852422⟩⟩] }

private theorem rc0_b0_p42_eq :
    rc0_b0_p42 = buildProbSlabCache spec_b0_p42.n
      spec_b0_p42.rootBoxShift.pL spec_b0_p42.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p42_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_1 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 0
      spec_b0_p42.rootBoxShift t_b0_p42_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_2 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 1
      spec_b0_p42.rootBoxShift t_b0_p42_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_3 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 2
      spec_b0_p42.rootBoxShift t_b0_p42_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_4 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 3
      spec_b0_p42.rootBoxShift t_b0_p42_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_5 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 4
      spec_b0_p42.rootBoxShift t_b0_p42_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_6 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p42_6 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))

private theorem ok_b0_p42_7 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_7 = true := by
  prawitz_kernel_rfl

private def pc_b0_p42_8 : ProbSlabCache :=
  { n := 13, pL := ⟨84, 200⟩, pU := ⟨85, 200⟩,
    massTbl := [(⟨false, 865927876204778⟩, ⟨false, 969088982544913⟩), (⟨false, 8320437419185034⟩, ⟨false, 9122803180509005⟩), (⟨false, 36899331163342362⟩, ⟨false, 39637006922211582⟩), (⟨false, 100002535181811834⟩, ⟨false, 105243087345182358⟩), (⟨false, 184787293270739445⟩, ⟨false, 190526278814554540⟩), (⟨false, 245847442351504851⟩, ⟨false, 248341149627246819⟩), (⟨false, 239777661709065480⟩, ⟨false, 242284435940615640⟩), (⟨false, 173632099858288500⟩, ⟨false, 179079800477846268⟩), (⟨false, 94300192164414951⟩, ⟨false, 99272498090980500⟩), (⟨false, 37936858916718190⟩, ⟨false, 40764069264412065⟩), (⟨false, 10988607410359722⟩, ⟨false, 12051985695565530⟩), (⟨false, 2170163845933122⟩, ⟨false, 2429451661951938⟩), (⟨false, 261916326233302⟩, ⟨false, 299280277196979⟩), (⟨false, 14589503583287⟩, ⟨false, 17015935492805⟩)],
    cumHiTbl := [⟨false, 969088982544913⟩, ⟨false, 10091892163053918⟩, ⟨false, 49728899085265500⟩, ⟨false, 154971986430447858⟩, ⟨false, 345498265245002398⟩, ⟨false, 593839414872249217⟩, ⟨false, 833617076581316413⟩, ⟨false, 1007249176439606629⟩, ⟨false, 1101549368604022867⟩, ⟨false, 1139486227520742487⟩, ⟨false, 1150474834931102495⟩, ⟨false, 1152644998777035695⟩, ⟨false, 1152906915103269010⟩, ⟨false, 1152921504606852299⟩],
    cdfMidTbl := [⟨⟨false, 916168996861777⟩, ⟨false, 916168996861779⟩⟩, ⟨⟨false, 9629689715932451⟩, ⟨false, 9629689715932466⟩⟩, ⟨⟨false, 47878650794450459⟩, ⟨false, 47878650794450552⟩⟩, ⟨⟨false, 150483006703490873⟩, ⟨false, 150483006703491252⟩⟩, ⟨⟨false, 338146817835826268⟩, ⟨false, 338146817835827362⟩⟩, ⟨⟨false, 585278122365939986⟩, ⟨false, 585278122365943654⟩⟩, ⟨⟨false, 826347042802242230⟩, ⟨false, 826347042802247614⟩⟩, ⟨⟨false, 1002713482428799982⟩, ⟨false, 1002713482428807082⟩⟩, ⟨⟨false, 1099485976899216461⟩, ⟨false, 1099485976899224848⟩⟩, ⟨⟨false, 1138818712746980391⟩, ⟨false, 1138818712746990208⟩⟩, ⟨⟨false, 1150329071808923275⟩, ⟨false, 1150329071808933664⟩⟩, ⟨⟨false, 1152625707796489195⟩, ⟨false, 1152625707796499740⟩⟩, ⟨⟨false, 1152905744940716204⟩, ⟨false, 1152905744940726775⟩⟩, ⟨⟨false, 1152921504606841534⟩, ⟨false, 1152921504606852106⟩⟩] }

private theorem pc_b0_p42_8_eq :
    pc_b0_p42_8 = buildProbSlabCache spec_b0_p42.n ⟨84, 200⟩ ⟨85, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p42_9 : ProbSlabCache :=
  { n := 13, pL := ⟨85, 200⟩, pU := ⟨86, 200⟩,
    massTbl := [(⟨false, 772988198764567⟩, ⟨false, 865927876204779⟩), (⟨false, 7580708826480569⟩, ⟨false, 8320437419185060⟩), (⟨false, 34312682056701516⟩, ⟨false, 36899331163342440⟩), (⟨false, 94911687794267916⟩, ⟨false, 100002535181812120⟩), (⟨false, 179000112945330105⟩, ⟨false, 184787293270740160⟩), (⟨false, 243063311262605262⟩, ⟨false, 245847442351506138⟩), (⟨false, 242284435940613924⟩, ⟨false, 244484734135488132⟩), (⟨false, 179079800477844552⟩, ⟨false, 184435852067122656⟩), (⟨false, 99272498090979213⟩, ⟨false, 104351863669557075⟩), (⟨false, 40764069264411350⟩, ⟨false, 43734211869307245⟩), (⟨false, 12051985695564958⟩, ⟨false, 13196990248282412⟩), (⟨false, 2429451661951860⟩, ⟨false, 2715170242469568⟩), (⟨false, 299280277196953⟩, ⟨false, 341381053877760⟩), (⟨false, 17015935492804⟩, ⟨false, 19810236594796⟩)],
    cumHiTbl := [⟨false, 865927876204779⟩, ⟨false, 9186365295389839⟩, ⟨false, 46085696458732279⟩, ⟨false, 146088231640544399⟩, ⟨false, 330875524911284559⟩, ⟨false, 576722967262790697⟩, ⟨false, 819007403203406337⟩, ⟨false, 998087203681252605⟩, ⟨false, 1097359701772233105⟩, ⟨false, 1138123771036645170⟩, ⟨false, 1150175756732210700⟩, ⟨false, 1152605208394162638⟩, ⟨false, 1152904488671359617⟩, ⟨false, 1152921504606852422⟩],
    cdfMidTbl := [⟨⟨false, 818240784992583⟩, ⟨false, 818240784992585⟩⟩, ⟨⟨false, 8761250675990440⟩, ⟨false, 8761250675990468⟩⟩, ⟨⟨false, 44348709838277836⟩, ⟨false, 44348709838277942⟩⟩, ⟨⟨false, 141786862217117108⟩, ⟨false, 141786862217117500⟩⟩, ⟨⟨false, 323685596461456363⟩, ⟨false, 323685596461457470⟩⟩, ⟨⟨false, 568176558908650969⟩, ⟨false, 568176558908653363⟩⟩, ⟨⟨false, 811599875231622325⟩, ⟨false, 811599875231626435⟩⟩, ⟨⟨false, 993370124538294637⟩, ⟨false, 993370124538300463⟩⟩, ⟨⟨false, 1095169401715502533⟩, ⟨false, 1095169401715509646⟩⟩, ⟨⟨false, 1137400542902553778⟩, ⟨false, 1137400542902561606⟩⟩, ⟨⟨false, 1150014560619559340⟩, ⟨false, 1150014560619567740⟩⟩, ⟨⟨false, 1152583433620283396⟩, ⟨false, 1152583433620291874⟩⟩, ⟨⟨false, 1152903140522120225⟩, ⟨false, 1152903140522128729⟩⟩, ⟨⟨false, 1152921504606841118⟩, ⟨false, 1152921504606849623⟩⟩] }

private theorem pc_b0_p42_9_eq :
    pc_b0_p42_9 = buildProbSlabCache spec_b0_p42.n ⟨85, 200⟩ ⟨86, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p42_10 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p42_10 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_8 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_10 = true := by
  prawitz_kernel_rfl

private def pc_b0_p42_11 : ProbSlabCache :=
  { n := 13, pL := ⟨168, 400⟩, pU := ⟨169, 400⟩,
    massTbl := [(⟨false, 916168996861777⟩, ⟨false, 969088982544913⟩), (⟨false, 8713520719070674⟩, ⟨false, 9122803180509005⟩), (⟨false, 38248961078518008⟩, ⟨false, 39637006922211582⟩), (⟨false, 102604355909040414⟩, ⟨false, 105243087345182358⟩), (⟨false, 187663811132335395⟩, ⟨false, 190526278814554540⟩), (⟨false, 247131304530113718⟩, ⟨false, 248341149627246819⟩), (⟨false, 239777661709065480⟩, ⟨false, 241068920436303960⟩), (⟨false, 173632099858288500⟩, ⟨false, 176366439626559468⟩), (⟨false, 94300192164414951⟩, ⟨false, 96772494470417766⟩), (⟨false, 37936858916718190⟩, ⟨false, 39332735847765360⟩), (⟨false, 10988607410359722⟩, ⟨false, 11510359061943456⟩), (⟨false, 2170163845933122⟩, ⟨false, 2296635987566076⟩), (⟨false, 261916326233302⟩, ⟨false, 280037144227035⟩), (⟨false, 14589503583287⟩, ⟨false, 15759666125331⟩)],
    cumHiTbl := [⟨false, 969088982544913⟩, ⟨false, 10091892163053918⟩, ⟨false, 49728899085265500⟩, ⟨false, 154971986430447858⟩, ⟨false, 345498265245002398⟩, ⟨false, 593839414872249217⟩, ⟨false, 833617076581316413⟩, ⟨false, 1007249176439606629⟩, ⟨false, 1101549368604022867⟩, ⟨false, 1139486227520742487⟩, ⟨false, 1150474834931102495⟩, ⟨false, 1152644998777035695⟩, ⟨false, 1152906915103269010⟩, ⟨false, 1152921504606852299⟩],
    cdfMidTbl := [⟨⟨false, 942286116153678⟩, ⟨false, 942286116153680⟩⟩, ⟨⟨false, 9858388653668292⟩, ⟨false, 9858388653668307⟩⟩, ⟨⟨false, 48796529757025788⟩, ⟨false, 48796529757025959⟩⟩, ⟨⟨false, 152715672356123328⟩, ⟨false, 152715672356123785⟩⟩, ⟨⟨false, 341812600303724573⟩, ⟨false, 341812600303726460⟩⟩, ⟨⟨false, 589558165083455162⟩, ⟨false, 589558165083458336⟩⟩, ⟨⟨false, 829990865820010346⟩, ⟨false, 829990865820015236⟩⟩, ⟨⟨false, 1004992637198453498⟩, ⟨false, 1004992637198460104⟩⟩, ⟨⟨false, 1100525461638844979⟩, ⟨false, 1100525461638852872⟩⟩, ⟨⟨false, 1139155845411837419⟩, ⟨false, 1139155845411846027⟩⟩, ⟨⟨false, 1150402877231706407⟩, ⟨false, 1150402877231715301⟩⟩, ⟨⟨false, 1152635500277040725⟩, ⟨false, 1152635500277049697⟩⟩, ⟨⟨false, 1152906340437687833⟩, ⟨false, 1152906340437696818⟩⟩, ⟨⟨false, 1152921504606841857⟩, ⟨false, 1152921504606850844⟩⟩] }

private theorem pc_b0_p42_11_eq :
    pc_b0_p42_11 = buildProbSlabCache spec_b0_p42.n ⟨168, 400⟩ ⟨169, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p42_12 : ProbSlabCache :=
  { n := 13, pL := ⟨169, 400⟩, pU := ⟨170, 400⟩,
    massTbl := [(⟨false, 865927876204778⟩, ⟨false, 916168996861779⟩), (⟨false, 8320437419185034⟩, ⟨false, 8713520719070687⟩), (⟨false, 36899331163342362⟩, ⟨false, 38248961078518086⟩), (⟨false, 100002535181811834⟩, ⟨false, 102604355909040700⟩), (⟨false, 184787293270739445⟩, ⟨false, 187663811132336110⟩), (⟨false, 245847442351504851⟩, ⟨false, 247131304530116292⟩), (⟨false, 241068920436302244⟩, ⟨false, 242284435940615640⟩), (⟨false, 176366439626557752⟩, ⟨false, 179079800477846268⟩), (⟨false, 96772494470416479⟩, ⟨false, 99272498090980500⟩), (⟨false, 39332735847763930⟩, ⟨false, 40764069264412065⟩), (⟨false, 11510359061942884⟩, ⟨false, 12051985695565530⟩), (⟨false, 2296635987565920⟩, ⟨false, 2429451661951938⟩), (⟨false, 280037144227009⟩, ⟨false, 299280277196979⟩), (⟨false, 15759666125330⟩, ⟨false, 17015935492805⟩)],
    cumHiTbl := [⟨false, 916168996861779⟩, ⟨false, 9629689715932466⟩, ⟨false, 47878650794450552⟩, ⟨false, 150483006703491252⟩, ⟨false, 338146817835827362⟩, ⟨false, 585278122365943654⟩, ⟨false, 826347042802247614⟩, ⟨false, 1002713482428807082⟩, ⟨false, 1099485976899224848⟩, ⟨false, 1138818712746990208⟩, ⟨false, 1150329071808933664⟩, ⟨false, 1152625707796499740⟩, ⟨false, 1152905744940726775⟩, ⟨false, 1152921504606852106⟩],
    cdfMidTbl := [⟨⟨false, 890721507550530⟩, ⟨false, 890721507550532⟩⟩, ⟨⟨false, 9405709975609499⟩, ⟨false, 9405709975609514⟩⟩, ⟨⟨false, 46975095103661393⟩, ⟨false, 46975095103661564⟩⟩, ⟨⟨false, 148273892748278537⟩, ⟨false, 148273892748278994⟩⟩, ⟨⟨false, 334501074969131167⟩, ⟨false, 334501074969132339⟩⟩, ⟨⟨false, 580999614212436802⟩, ⟨false, 580999614212439261⟩⟩, ⟨⟨false, 822685817548606966⟩, ⟨false, 822685817548611141⟩⟩, ⟨⟨false, 1000411680739412038⟩, ⟨false, 1000411680739417929⟩⟩, ⟨⟨false, 1098430771230219667⟩, ⟨false, 1098430771230226845⟩⟩, ⟨⟨false, 1138474723599927382⟩, ⟨false, 1138474723599935275⟩⟩, ⟨⟨false, 1150253378570279652⟩, ⟨false, 1150253378570287831⟩⟩, ⟨⟨false, 1152615613258674090⟩, ⟨false, 1152615613258682347⟩⟩, ⟨⟨false, 1152905127922219171⟩, ⟨false, 1152905127922227454⟩⟩, ⟨⟨false, 1152921504606841528⟩, ⟨false, 1152921504606849812⟩⟩] }

private theorem pc_b0_p42_12_eq :
    pc_b0_p42_12 = buildProbSlabCache spec_b0_p42.n ⟨169, 400⟩ ⟨170, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p42_13 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p42_13 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_11 spec_b0_p42 5
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_13 = true := by
  prawitz_kernel_rfl

private def pc_b0_p42_14 : ProbSlabCache :=
  { n := 13, pL := ⟨336, 800⟩, pU := ⟨337, 800⟩,
    massTbl := [(⟨false, 942286116153678⟩, ⟨false, 969088982544913⟩), (⟨false, 8916102537514614⟩, ⟨false, 9122803180509005⟩), (⟨false, 38938141103357496⟩, ⟨false, 39637006922211582⟩), (⟨false, 103919142599097540⟩, ⟨false, 105243087345182358⟩), (⟨false, 189096927947601245⟩, ⟨false, 190526278814554540⟩), (⟨false, 247745564779730589⟩, ⟨false, 248341149627246819⟩), (⟨false, 239777661709065480⟩, ⟨false, 240432700736556900⟩), (⟨false, 173632099858288500⟩, ⟨false, 175001771378444868⟩), (⟨false, 94300192164414951⟩, ⟨false, 95532824440392768⟩), (⟨false, 37936858916718190⟩, ⟨false, 38630383772993155⟩), (⟨false, 10988607410359722⟩, ⟨false, 11247031819869274⟩), (⟨false, 2170163845933122⟩, ⟨false, 2232623045334396⟩), (⟨false, 261916326233302⟩, ⟨false, 270840160647121⟩), (⟨false, 14589503583287⟩, ⟨false, 15164169154026⟩)],
    cumHiTbl := [⟨false, 969088982544913⟩, ⟨false, 10091892163053918⟩, ⟨false, 49728899085265500⟩, ⟨false, 154971986430447858⟩, ⟨false, 345498265245002398⟩, ⟨false, 593839414872249217⟩, ⟨false, 833617076581316413⟩, ⟨false, 1007249176439606629⟩, ⟨false, 1101549368604022867⟩, ⟨false, 1139486227520742487⟩, ⟨false, 1150474834931102495⟩, ⟨false, 1152644998777035695⟩, ⟨false, 1152906915103269010⟩, ⟨false, 1152921504606852299⟩],
    cdfMidTbl := [⟨⟨false, 955600809976734⟩, ⟨false, 955600809976737⟩⟩, ⟨⟨false, 9974534452356941⟩, ⟨false, 9974534452356957⟩⟩, ⟨⟨false, 49260892648615049⟩, ⟨false, 49260892648615143⟩⟩, ⟨⟨false, 153840867379610527⟩, ⟨false, 153840867379610907⟩⟩, ⟨⟨false, 343652957438833587⟩, ⟨false, 343652957438834682⟩⟩, ⟨⟨false, 591698659593896256⟩, ⟨false, 591698659593898638⟩⟩, ⟨⟨false, 831806185736084532⟩, ⟨false, 831806185736088630⟩⟩, ⟨⟨false, 1006123731683973876⟩, ⟨false, 1006123731683979690⟩⟩, ⟨⟨false, 1101039353385373089⟩, ⟨false, 1101039353385380190⟩⟩, ⟨⟨false, 1139321873704827214⟩, ⟨false, 1139321873704835030⟩⟩, ⟨⟨false, 1150439084567822880⟩, ⟨false, 1150439084567830982⟩⟩, ⟨⟨false, 1152640285777236216⟩, ⟨false, 1152640285777244474⟩⟩, ⟨⟨false, 1152906630332060954⟩, ⟨false, 1152906630332069225⟩⟩, ⟨⟨false, 1152921504606842884⟩, ⟨false, 1152921504606851157⟩⟩] }

private theorem pc_b0_p42_14_eq :
    pc_b0_p42_14 = buildProbSlabCache spec_b0_p42.n ⟨336, 800⟩ ⟨337, 800⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p42_15 : ProbSlabCache :=
  { n := 13, pL := ⟨337, 800⟩, pU := ⟨338, 800⟩,
    massTbl := [(⟨false, 916168996861777⟩, ⟨false, 942286116153680⟩), (⟨false, 8713520719070674⟩, ⟨false, 8916102537514627⟩), (⟨false, 38248961078518008⟩, ⟨false, 38938141103357652⟩), (⟨false, 102604355909040414⟩, ⟨false, 103919142599097826⟩), (⟨false, 187663811132335395⟩, ⟨false, 189096927947602675⟩), (⟨false, 247131304530113718⟩, ⟨false, 247745564779731876⟩), (⟨false, 240432700736555184⟩, ⟨false, 241068920436303960⟩), (⟨false, 175001771378443152⟩, ⟨false, 176366439626559468⟩), (⟨false, 95532824440391481⟩, ⟨false, 96772494470417766⟩), (⟨false, 38630383772992440⟩, ⟨false, 39332735847765360⟩), (⟨false, 11247031819868988⟩, ⟨false, 11510359061943456⟩), (⟨false, 2232623045334318⟩, ⟨false, 2296635987566076⟩), (⟨false, 270840160647108⟩, ⟨false, 280037144227035⟩), (⟨false, 15164169154024⟩, ⟨false, 15759666125331⟩)],
    cumHiTbl := [⟨false, 942286116153680⟩, ⟨false, 9858388653668307⟩, ⟨false, 48796529757025959⟩, ⟨false, 152715672356123785⟩, ⟨false, 341812600303726460⟩, ⟨false, 589558165083458336⟩, ⟨false, 829990865820015236⟩, ⟨false, 1004992637198460104⟩, ⟨false, 1100525461638852872⟩, ⟨false, 1139155845411846027⟩, ⟨false, 1150402877231715301⟩, ⟨false, 1152635500277049697⟩, ⟨false, 1152906340437696818⟩, ⟨false, 1152921504606850844⟩],
    cdfMidTbl := [⟨⟨false, 929142853607487⟩, ⟨false, 929142853607489⟩⟩, ⟨⟨false, 9743443978370400⟩, ⟨false, 9743443978370428⟩⟩, ⟨⟨false, 48335789443548528⟩, ⟨false, 48335789443548712⟩⟩, ⟨⟨false, 151596389471998106⟩, ⟨false, 151596389471998576⟩⟩, ⟨⟨false, 339977213848224016⟩, ⟨false, 339977213848225201⟩⟩, ⟨⟨false, 587417972353211635⟩, ⟨false, 587417972353214107⟩⟩, ⟨⟨false, 828171142790496283⟩, ⟨false, 828171142790502187⟩⟩, ⟨⟨false, 1003855888785272587⟩, ⟨false, 1003855888785280207⟩⟩, ⟨⟨false, 1100007675444575104⟩, ⟨false, 1100007675444584011⟩⟩, ⟨⟨false, 1138988129495643634⟩, ⟨false, 1138988129495653256⟩⟩, ⟨⟨false, 1150366207975414780⟩, ⟨false, 1150366207975424974⟩⟩, ⟨⟨false, 1152630641284656676⟩, ⟨false, 1152630641284667026⟩⟩, ⟨⟨false, 1152906045335780696⟩, ⟨false, 1152906045335791059⟩⟩, ⟨⟨false, 1152921504606841711⟩, ⟨false, 1152921504606852076⟩⟩] }

private theorem pc_b0_p42_15_eq :
    pc_b0_p42_15 = buildProbSlabCache spec_b0_p42.n ⟨337, 800⟩ ⟨338, 800⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p42_16 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11255333], [0, 0, 0, 11017407], [0, 0, 0, 10779481], [0, 0, 0, 10541555], [0, 0, 0, 10303629]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [12], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14200809], [0, 0, 0, 13250963], [0, 0, 0, 12301117], [0, 0, 0, 11351270], [0, 0, 0, 10401424]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p42_16 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_14 spec_b0_p42 5
      { pL := ⟨336, 800⟩, pU := ⟨337, 800⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_17 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [12], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12231521], [0, 0, 0, 11759529], [0, 0, 0, 11287536], [0, 0, 0, 10815544], [0, 0, 0, 10343552]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14202221], [0, 0, 0, 13257537], [0, 0, 0, 12312854], [0, 0, 0, 11368170], [0, 0, 0, 10423486]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p42_17 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_15 spec_b0_p42 5
      { pL := ⟨337, 800⟩, pU := ⟨338, 800⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_18 : SlimCountTreeJ := .split 0 t_b0_p42_16 t_b0_p42_17

private theorem ok_b0_p42_18 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_11 spec_b0_p42 5
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_18 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨336, 800⟩, pU := ⟨337, 800⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨337, 800⟩, pU := ⟨338, 800⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_14_eq pc_b0_p42_15_eq ok_b0_p42_16 ok_b0_p42_17

private def t_b0_p42_19 : SlimCountTreeJ := .split 3 t_b0_p42_13 t_b0_p42_18

private theorem ok_b0_p42_19 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_11 spec_b0_p42 5
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_13 ok_b0_p42_18

private def t_b0_p42_20 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18166693], [0, 0, 0, 17216846], [0, 0, 0, 16267000], [0, 0, 0, 15317154], [0, 0, 0, 14367308]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18158887], [0, 0, 0, 17214203], [0, 0, 0, 16269519], [0, 0, 0, 15324836], [0, 0, 0, 14380152]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14305216], [0, 0, 0, 13355369], [0, 0, 0, 12405523], [0, 0, 0, 11455677], [0, 0, 0, 10505831]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9770136], [0, 0, 0, 9124904], [0, 0, 0, 8479672], [0, 0, 0, 7834441], [0, 0, 0, 7189209]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩))))

private theorem ok_b0_p42_20 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_11 spec_b0_p42 5
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨307777, 32000000⟩, lamU := ⟨615554, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_21 : SlimCountTreeJ := .split 1 t_b0_p42_19 t_b0_p42_20

private theorem ok_b0_p42_21 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_11 spec_b0_p42 5
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨307777, 32000000⟩, lamU := ⟨615554, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_19 ok_b0_p42_20

private def t_b0_p42_22 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p42_22 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_12 spec_b0_p42 5
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_23 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12242099], [0, 0, 0, 11771404], [0, 0, 0, 11300708], [0, 0, 0, 10830013], [0, 0, 0, 10359317]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 9)⟩, [], [16], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14211021], [0, 0, 0, 13271539], [0, 0, 0, 12332058], [0, 0, 0, 11392576], [0, 0, 0, 10453095]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14221683], [0, 0, 0, 13287443], [0, 0, 0, 12353203], [0, 0, 0, 11418963], [0, 0, 0, 10484723]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p42_23 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_12 spec_b0_p42 5
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_24 : SlimCountTreeJ := .split 3 t_b0_p42_22 t_b0_p42_23

private theorem ok_b0_p42_24 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_12 spec_b0_p42 5
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_22 ok_b0_p42_23

private def t_b0_p42_25 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18152740], [0, 0, 0, 17213259], [0, 0, 0, 16273777], [0, 0, 0, 15334296], [0, 0, 0, 14394815]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18148197], [0, 0, 0, 17213957], [0, 0, 0, 16279717], [0, 0, 0, 15345478], [0, 0, 0, 14411238]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14312452], [0, 0, 0, 13372971], [0, 0, 0, 12433489], [0, 0, 0, 11494008], [0, 0, 0, 10554527]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14322300], [0, 0, 0, 13388060], [0, 0, 0, 12453820], [0, 0, 0, 11519580], [0, 0, 0, 10585340]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p42_25 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_12 spec_b0_p42 5
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨307777, 32000000⟩, lamU := ⟨615554, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_26 : SlimCountTreeJ := .split 1 t_b0_p42_24 t_b0_p42_25

private theorem ok_b0_p42_26 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_12 spec_b0_p42 5
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨307777, 32000000⟩, lamU := ⟨615554, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_24 ok_b0_p42_25

private def t_b0_p42_27 : SlimCountTreeJ := .split 0 t_b0_p42_21 t_b0_p42_26

private theorem ok_b0_p42_27 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_8 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_27 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_11_eq pc_b0_p42_12_eq ok_b0_p42_21 ok_b0_p42_26

private def t_b0_p42_28 : SlimCountTreeJ := .split 3 t_b0_p42_10 t_b0_p42_27

private theorem ok_b0_p42_28 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_8 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_10 ok_b0_p42_27

private def t_b0_p42_29 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 26102071], [0, 0, 0, 24209900], [0, 0, 0, 22317729], [0, 0, 0, 20425558], [0, 0, 0, 18533387]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 26010249], [0, 0, 0, 24139014], [0, 0, 0, 22267778], [0, 0, 0, 20396542], [0, 0, 0, 18525307]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18393981], [0, 0, 0, 16501810], [0, 0, 0, 14609639], [0, 0, 0, 12717468], [0, 0, 0, 10825298]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 107161760846461162⟩), (false, ⟨false, 99507349357428222⟩), (false, ⟨false, 95680143612911752⟩), (false, ⟨false, 94723342176782634⟩), (false, ⟨false, 94484141817750354⟩), (false, ⟨false, 94424341727992284⟩), (false, ⟨false, 94394441683113249⟩), (true, ⟨false, 111437609990828981⟩), (true, ⟨false, 103783198501796041⟩), (true, ⟨false, 101869595629537806⟩), (true, ⟨false, 100912794193408688⟩), (true, ⟨false, 100434393475344129⟩), (true, ⟨false, 100195193116311850⟩), (true, ⟨false, 100165293071432815⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 18937135], [0, 0, 0, 17065900], [0, 0, 0, 15194664], [0, 0, 0, 13323428], [0, 0, 0, 11452193]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩)))))

private theorem ok_b0_p42_29 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_8 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨307777, 16000000⟩, lamU := ⟨615554, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_30 : SlimCountTreeJ := .split 1 t_b0_p42_28 t_b0_p42_29

private theorem ok_b0_p42_30 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_8 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨307777, 16000000⟩, lamU := ⟨615554, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_28 ok_b0_p42_29

private def t_b0_p42_31 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p42_31 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_9 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_31 = true := by
  prawitz_kernel_rfl

private def pc_b0_p42_32 : ProbSlabCache :=
  { n := 13, pL := ⟨170, 400⟩, pU := ⟨171, 400⟩,
    massTbl := [(⟨false, 818240784992583⟩, ⟨false, 865927876204779⟩), (⟨false, 7943009890997857⟩, ⟨false, 8320437419185060⟩), (⟨false, 35587459162287396⟩, ⟨false, 36899331163342440⟩), (⟨false, 97438152378839272⟩, ⟨false, 100002535181812120⟩), (⟨false, 181898734244339255⟩, ⟨false, 184787293270740160⟩), (⟨false, 244490962447194606⟩, ⟨false, 245847442351506138⟩), (⟨false, 242284435940613924⟩, ⟨false, 243423316322973072⟩), (⟨false, 179079800477844552⟩, ⟨false, 181770249306674028⟩), (⟨false, 99272498090979213⟩, ⟨false, 101799277177209183⟩), (⟨false, 40764069264411350⟩, ⟨false, 42231141187051960⟩), (⟨false, 12051985695564958⟩, ⟨false, 12614017717006134⟩), (⟨false, 2429451661951860⟩, ⟨false, 2568873000724134⟩), (⟨false, 299280277196953⟩, ⟨false, 319706901836855⟩), (⟨false, 17015935492804⟩, ⟨false, 18364084720894⟩)],
    cumHiTbl := [⟨false, 865927876204779⟩, ⟨false, 9186365295389839⟩, ⟨false, 46085696458732279⟩, ⟨false, 146088231640544399⟩, ⟨false, 330875524911284559⟩, ⟨false, 576722967262790697⟩, ⟨false, 819007403203406337⟩, ⟨false, 998087203681252605⟩, ⟨false, 1097359701772233105⟩, ⟨false, 1138123771036645170⟩, ⟨false, 1150175756732210700⟩, ⟨false, 1152605208394162638⟩, ⟨false, 1152904488671359617⟩, ⟨false, 1152921504606852422⟩],
    cdfMidTbl := [⟨⟨false, 841772669248082⟩, ⟨false, 841772669248084⟩⟩, ⟨⟨false, 8971572762443616⟩, ⟨false, 8971572762443631⟩⟩, ⟨⟨false, 45210289517733522⟩, ⟨false, 45210289517733615⟩⟩, ⟨⟨false, 143925922450988574⟩, ⟨false, 143925922450988953⟩⟩, ⟨⟨false, 327270316951206239⟩, ⟨false, 327270316951207333⟩⟩, ⟨⟨false, 572448507243653651⟩, ⟨false, 572448507243656032⟩⟩, ⟨⟨false, 815312016001024295⟩, ⟨false, 815312016001028392⟩⟩, ⟨⟨false, 995740025775018563⟩, ⟨false, 995740025775024376⟩⟩, ⟨⟨false, 1096272625992227723⟩, ⟨false, 1096272625992234823⟩⟩, ⟨⟨false, 1137765747117945413⟩, ⟨false, 1137765747117953228⟩⟩, ⟨⟨false, 1150096164811949537⟩, ⟨false, 1150096164811957638⟩⟩, ⟨⟨false, 1152594484736878469⟩, ⟨false, 1152594484736886648⟩⟩, ⟨⟨false, 1152903826455978233⟩, ⟨false, 1152903826455986438⟩⟩, ⟨⟨false, 1152921504606843495⟩, ⟨false, 1152921504606851701⟩⟩] }

private theorem pc_b0_p42_32_eq :
    pc_b0_p42_32 = buildProbSlabCache spec_b0_p42.n ⟨170, 400⟩ ⟨171, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p42_33 : ProbSlabCache :=
  { n := 13, pL := ⟨171, 400⟩, pU := ⟨172, 400⟩,
    massTbl := [(⟨false, 772988198764567⟩, ⟨false, 818240784992585⟩), (⟨false, 7580708826480569⟩, ⟨false, 7943009890997883⟩), (⟨false, 34312682056701516⟩, ⟨false, 35587459162287474⟩), (⟨false, 94911687794267916⟩, ⟨false, 97438152378839558⟩), (⟨false, 179000112945330105⟩, ⟨false, 181898734244339970⟩), (⟨false, 243063311262605262⟩, ⟨false, 244490962447195893⟩), (⟨false, 243423316322971356⟩, ⟨false, 244484734135488132⟩), (⟨false, 181770249306672312⟩, ⟨false, 184435852067122656⟩), (⟨false, 101799277177207896⟩, ⟨false, 104351863669557075⟩), (⟨false, 42231141187051245⟩, ⟨false, 43734211869307245⟩), (⟨false, 12614017717005562⟩, ⟨false, 13196990248282412⟩), (⟨false, 2568873000724056⟩, ⟨false, 2715170242469568⟩), (⟨false, 319706901836829⟩, ⟨false, 341381053877760⟩), (⟨false, 18364084720893⟩, ⟨false, 19810236594796⟩)],
    cumHiTbl := [⟨false, 818240784992585⟩, ⟨false, 8761250675990468⟩, ⟨false, 44348709838277942⟩, ⟨false, 141786862217117500⟩, ⟨false, 323685596461457470⟩, ⟨false, 568176558908653363⟩, ⟨false, 811599875231626435⟩, ⟨false, 993370124538300463⟩, ⟨false, 1095169401715509646⟩, ⟨false, 1137400542902561606⟩, ⟨false, 1150014560619567740⟩, ⟨false, 1152583433620291874⟩, ⟨false, 1152903140522128729⟩, ⟨false, 1152921504606849623⟩],
    cdfMidTbl := [⟨⟨false, 795317447201784⟩, ⟨false, 795317447201785⟩⟩, ⟨⟨false, 8555318534888333⟩, ⟨false, 8555318534888360⟩⟩, ⟨⟨false, 43500793892566517⟩, ⟨false, 43500793892566622⟩⟩, ⟨⟨false, 139670945989225729⟩, ⟨false, 139670945989226120⟩⟩, ⟨⟨false, 320121504901447184⟩, ⟨false, 320121504901448290⟩⟩, ⟨⟨false, 563907445978921265⟩, ⟨false, 563907445978923658⟩⟩, ⟨⟨false, 807871203205976273⟩, ⟨false, 807871203205980382⟩⟩, ⟨⟨false, 990977480512059833⟩, ⟨false, 990977480512065658⟩⟩, ⟨⟨false, 1094049887157551402⟩, ⟨false, 1094049887157558514⟩⟩, ⟨⟨false, 1137028048450285927⟩, ⟨false, 1137028048450294469⟩⟩, ⟨⟨false, 1149930901249767715⟩, ⟨false, 1149930901249776543⟩⟩, ⟨⟨false, 1152572046173313883⟩, ⟨false, 1152572046173322867⟩⟩, ⟨⟨false, 1152902430093363612⟩, ⟨false, 1152902430093372609⟩⟩, ⟨⟨false, 1152921504606842328⟩, ⟨false, 1152921504606851327⟩⟩] }

private theorem pc_b0_p42_33_eq :
    pc_b0_p42_33 = buildProbSlabCache spec_b0_p42.n ⟨171, 400⟩ ⟨172, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p42_34 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14234150], [0, 0, 0, 13305189], [0, 0, 0, 12376229], [0, 0, 0, 11447268], [0, 0, 0, 10518308]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12340342], [0, 0, 0, 11878858], [0, 0, 0, 11417374], [0, 0, 0, 10955890], [0, 0, 0, 10494405]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [12], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 4, true⟩)))))

private theorem ok_b0_p42_34 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_32 spec_b0_p42 5
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_34 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_35 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 108448664658617958⟩), (false, ⟨false, 100702331468716675⟩), (false, ⟨false, 98765748171241354⟩), (false, ⟨false, 97797456522503694⟩), (false, ⟨false, 97676420066411486⟩), (false, ⟨false, 97615901838365382⟩), (false, ⟨false, 97585642724342330⟩), (true, ⟨false, 108448664658617958⟩), (true, ⟨false, 100702331468716675⟩), (true, ⟨false, 98765748171241354⟩), (true, ⟨false, 97797456522503694⟩), (true, ⟨false, 97676420066411486⟩), (true, ⟨false, 97615901838365382⟩), (true, ⟨false, 97585642724342330⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 18824755], [0, 0, 0, 17895794], [0, 0, 0, 16966834], [0, 0, 0, 16037873], [0, 0, 0, 15108913]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18143706], [0, 0, 0, 17220062], [0, 0, 0, 16296418], [0, 0, 0, 15372774], [0, 0, 0, 14449130]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14320707], [0, 0, 0, 13395709], [0, 0, 0, 12470711], [0, 0, 0, 11545712], [0, 0, 0, 10620714]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)))

private theorem ok_b0_p42_35 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_32 spec_b0_p42 5
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨307777, 32000000⟩, lamU := ⟨615554, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_36 : SlimCountTreeJ := .split 1 t_b0_p42_34 t_b0_p42_35

private theorem ok_b0_p42_36 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_32 spec_b0_p42 5
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨307777, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨307777, 32000000⟩, lamU := ⟨615554, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_34 ok_b0_p42_35

private def t_b0_p42_37 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12351204], [0, 0, 0, 11892058], [0, 0, 0, 11432912], [0, 0, 0, 10973766], [0, 0, 0, 10514621]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 12380098], [0, 0, 0, 11923646], [0, 0, 0, 11467194], [0, 0, 0, 11010742], [0, 0, 0, 10554290]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18110220], [0, 0, 0, 17195985], [0, 0, 0, 16281750], [0, 0, 0, 15367515], [0, 0, 0, 14453280]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14345771], [0, 0, 0, 13431537], [0, 0, 0, 12517302], [0, 0, 0, 11603067], [0, 0, 0, 10688832]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p42_37 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_33 spec_b0_p42 5
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_38 : SlimCountTreeJ := .split 0 t_b0_p42_36 t_b0_p42_37

private theorem ok_b0_p42_38 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_9 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_38 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_32_eq pc_b0_p42_33_eq ok_b0_p42_36 ok_b0_p42_37

private def t_b0_p42_39 : SlimCountTreeJ := .split 3 t_b0_p42_31 t_b0_p42_38

private theorem ok_b0_p42_39 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_9 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_31 ok_b0_p42_38

private def t_b0_p42_40 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18219253], [0, 0, 0, 16369257], [0, 0, 0, 14519260], [0, 0, 0, 12669264], [0, 0, 0, 10819267]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18197894], [0, 0, 0, 16369424], [0, 0, 0, 14540955], [0, 0, 0, 12712485], [0, 0, 0, 10884015]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))))

private theorem ok_b0_p42_40 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_9 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨307777, 16000000⟩, lamU := ⟨615554, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_40 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_41 : SlimCountTreeJ := .split 1 t_b0_p42_39 t_b0_p42_40

private theorem ok_b0_p42_41 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_9 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨307777, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨307777, 16000000⟩, lamU := ⟨615554, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_39 ok_b0_p42_40

private def t_b0_p42_42 : SlimCountTreeJ := .split 0 t_b0_p42_30 t_b0_p42_41

private theorem ok_b0_p42_42 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_42 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_8_eq pc_b0_p42_9_eq ok_b0_p42_30 ok_b0_p42_41

private def t_b0_p42_43 : SlimCountTreeJ := .split 3 t_b0_p42_7 t_b0_p42_42

private theorem ok_b0_p42_43 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_7 ok_b0_p42_42

private def t_b0_p42_44 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 71594523762519093⟩), (false, ⟨false, 66480629208053443⟩), (false, ⟨false, 65202155569437030⟩), (false, ⟨false, 64562918750128824⟩), (false, ⟨false, 64243300340474721⟩), (false, ⟨false, 64083491135647669⟩), (false, ⟨false, 64063514985044287⟩), (true, ⟨false, 84254058143451018⟩), (true, ⟨false, 81697110866218193⟩), (true, ⟨false, 80418637227601780⟩), (true, ⟨false, 80099018817947677⟩), (true, ⟨false, 79939209613120625⟩), (true, ⟨false, 79919233462517243⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16695262], [0, 0, 0, 15792852], [0, 0, 0, 14890443], [0, 0, 0, 13988034], [0, 0, 0, 13085625]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))))))

private theorem ok_b0_p42_44 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_8 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨307777, 8000000⟩, lamU := ⟨615554, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_45 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16437407], [0, 0, 0, 15545241], [0, 0, 0, 14653074], [0, 0, 0, 13760907], [0, 0, 0, 12868741]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16363030], [0, 0, 0, 15481245], [0, 0, 0, 14599460], [0, 0, 0, 13717675], [0, 0, 0, 12835890]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))))

private theorem ok_b0_p42_45 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_9 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨307777, 8000000⟩, lamU := ⟨615554, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_46 : SlimCountTreeJ := .split 0 t_b0_p42_44 t_b0_p42_45

private theorem ok_b0_p42_46 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 8000000⟩, lamU := ⟨615554, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_46 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨307777, 8000000⟩, lamU := ⟨615554, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨307777, 8000000⟩, lamU := ⟨615554, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_8_eq pc_b0_p42_9_eq ok_b0_p42_44 ok_b0_p42_45

private def t_b0_p42_47 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 17941967], [0, 0, 0, 15378246], [0, 0, 0, 12814525], [0, 0, 0, 10250804], [0, 0, 0, 7687083]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 18226678], [0, 0, 0, 15662957], [0, 0, 0, 13099236], [0, 0, 0, 10535515], [0, 0, 0, 7971795]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 93478079131139902⟩), (false, ⟨false, 86801073478915623⟩), (false, ⟨false, 83462570652803484⟩), (false, ⟨false, 83253914226171475⟩), (false, ⟨false, 83201750119513472⟩), (true, ⟨false, 101973320623047918⟩), (true, ⟨false, 95296314970823639⟩), (true, ⟨false, 94461689264295604⟩), (true, ⟨false, 94409525157637601⟩), (true, ⟨false, 94383443104308600⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 18266861], [0, 0, 0, 16985001], [0, 0, 0, 15703140], [0, 0, 0, 14421280], [0, 0, 0, 13139420]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 5, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 18020389], [0, 0, 0, 15456668], [0, 0, 0, 12892947], [0, 0, 0, 10329226], [0, 0, 0, 7765505]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 25997294], [0, 0, 0, 22329661], [0, 0, 0, 18662029], [0, 0, 0, 14994397], [0, 0, 0, 11326764]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 18032982], [0, 0, 0, 15527940], [0, 0, 0, 13022898], [0, 0, 0, 10517855], [0, 0, 0, 8012813]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 93502174809709991⟩), (false, ⟨false, 86823448037587849⟩), (false, ⟨false, 83484084651526778⟩), (false, ⟨false, 83431907098619573⟩), (false, ⟨false, 83405818322165971⟩), (true, ⟨false, 101784264076511678⟩), (true, ⟨false, 95105537304389536⟩), (true, ⟨false, 94688116881131902⟩), (true, ⟨false, 94479406669503085⟩), (true, ⟨false, 94375051563688676⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 17979677], [0, 0, 0, 15474635], [0, 0, 0, 12969593], [0, 0, 0, 10464551], [0, 0, 0, 7959508]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 17827588], [0, 0, 0, 15322546], [0, 0, 0, 12817503], [0, 0, 0, 10312461], [0, 0, 0, 7807419]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p42_47 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 8000000⟩, lamU := ⟨615554, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_47 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_48 : SlimCountTreeJ := .split 3 t_b0_p42_46 t_b0_p42_47

private theorem ok_b0_p42_48 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 8000000⟩, lamU := ⟨615554, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_48 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 8000000⟩, lamU := ⟨615554, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 8000000⟩, lamU := ⟨615554, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_46 ok_b0_p42_47

private def t_b0_p42_49 : SlimCountTreeJ := .split 1 t_b0_p42_43 t_b0_p42_48

private theorem ok_b0_p42_49 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_49 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 8000000⟩, lamU := ⟨615554, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_43 ok_b0_p42_48

private def t_b0_p42_50 : SlimCountTreeJ := .split 3 t_b0_p42_6 t_b0_p42_49

private theorem ok_b0_p42_50 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_6 ok_b0_p42_49

private def t_b0_p42_51 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_b0_p42_51 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_52 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.ownSingle 8)⟩, [], [4], 1, true⟩)))))

private theorem ok_b0_p42_52 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_52 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_53 : SlimCountTreeJ := .split 2 t_b0_p42_51 t_b0_p42_52

private theorem ok_b0_p42_53 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_53 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_51 ok_b0_p42_52

private def t_b0_p42_54 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 29155445], [0, 0, 0, 27873585], [0, 0, 0, 26591724], [0, 0, 0, 25309864], [0, 0, 0, 24028004]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 66200032224958249⟩), (false, ⟨false, 66094943631234677⟩), (false, ⟨false, 66068671482803784⟩), (true, ⟨false, 47079689988159943⟩), (true, ⟨false, 43716854989005661⟩), (true, ⟨false, 42035437489428520⟩), (true, ⟨false, 41930348895704948⟩), (true, ⟨false, 41877804598843162⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21056105], [0, 0, 0, 20143599], [0, 0, 0, 19231094], [0, 0, 0, 18318589], [0, 0, 0, 17406084]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20794789], [0, 0, 0, 19892380], [0, 0, 0, 18989970], [0, 0, 0, 18087561], [0, 0, 0, 17185152]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 24266953], [0, 0, 0, 22974575], [0, 0, 0, 21682196], [0, 0, 0, 20389818], [0, 0, 0, 19097440]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 24151270], [0, 0, 0, 22873191], [0, 0, 0, 21595112], [0, 0, 0, 20317033], [0, 0, 0, 19038953]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 28832172], [0, 0, 0, 27579651], [0, 0, 0, 26327130], [0, 0, 0, 25074609], [0, 0, 0, 23822088]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20684691], [0, 0, 0, 19792524], [0, 0, 0, 18900358], [0, 0, 0, 18008191], [0, 0, 0, 17116025]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 29139743], [0, 0, 0, 27890874], [0, 0, 0, 26642004], [0, 0, 0, 25393135], [0, 0, 0, 24144265]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16867971], [0, 0, 0, 15983608], [0, 0, 0, 15099244], [0, 0, 0, 14214881], [0, 0, 0, 13330517]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p42_54 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_55 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 19593938], [0, 0, 0, 17717166], [0, 0, 0, 15840395], [0, 0, 0, 13963623], [0, 0, 0, 12086851]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13269147], [0, 0, 0, 11458989], [0, 0, 0, 9648831], [0, 0, 0, 7838673], [0, 0, 0, 6028515]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 19470192], [0, 0, 0, 17636376], [0, 0, 0, 15802559], [0, 0, 0, 13968743], [0, 0, 0, 12134927]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13120865], [0, 0, 0, 11352138], [0, 0, 0, 9583411], [0, 0, 0, 7814684], [0, 0, 0, 6045957]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_b0_p42_55 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_55 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_56 : SlimCountTreeJ := .split 3 t_b0_p42_54 t_b0_p42_55

private theorem ok_b0_p42_56 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_54 ok_b0_p42_55

private def t_b0_p42_57 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52698949376632439⟩), (false, ⟨false, 46153063419907748⟩), (false, ⟨false, 42880120441545402⟩), (false, ⟨false, 42061884696954815⟩), (false, ⟨false, 42010744962917903⟩), (false, ⟨false, 41985175095899447⟩), (false, ⟨false, 41972390162390219⟩), (false, ⟨false, 41965997695635605⟩), (true, ⟨false, 13091771913449382⟩), (true, ⟨false, 6545885956724691⟩), (true, ⟨false, 3272942978362345⟩), (true, ⟨false, 2454707233771758⟩), (true, ⟨false, 2045589361476465⟩), (true, ⟨false, 1841030425328818⟩), (true, ⟨false, 1738750957254995⟩), (true, ⟨false, 1713181090236539⟩), (true, ⟨false, 1700396156727311⟩)], [(false, ⟨false, 41376292637522468⟩), (false, ⟨false, 41081440108465899⟩), (false, ⟨false, 40934013843937615⟩), (false, ⟨false, 40860300711673473⟩), (false, ⟨false, 40823444145541402⟩), (false, ⟨false, 40805015862475366⟩), (false, ⟨false, 40795801720942348⟩), (false, ⟨false, 40791194650175839⟩), (false, ⟨false, 40788891114792585⟩), (false, ⟨false, 40787739347100958⟩), (false, ⟨false, 40787163463255144⟩), (true, ⟨false, 1275297117545483⟩), (true, ⟨false, 1062747597954569⟩), (true, ⟨false, 956472838159112⟩), (true, ⟨false, 903335458261383⟩), (true, ⟨false, 876766768312519⟩), (false, ⟨false, 40639665213246133⟩), (false, ⟨false, 40565916088241627⟩), (false, ⟨false, 40529041525739374⟩), (false, ⟨false, 40510604244488248⟩), (false, ⟨false, 40501385603862685⟩), (false, ⟨false, 40496776283549903⟩), (false, ⟨false, 40494471623393512⟩), (false, ⟨false, 40493319293315317⟩), (false, ⟨false, 40492743128276219⟩), (false, ⟨false, 40492455045756670⟩), (true, ⟨false, 821968845292986⟩), (true, ⟨false, 794569883783220⟩), (true, ⟨false, 791145013594499⟩), (true, ⟨false, 789432578500138⟩), (true, ⟨false, 788576360952958⟩), (true, ⟨false, 788148252179368⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 6, true⟩)) .leafJointInward)) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49679542060827049⟩), (false, ⟨false, 45906204452061788⟩), (false, ⟨false, 44019535647679158⟩), (false, ⟨false, 43783702047131329⟩), (false, ⟨false, 43665785246857414⟩), (false, ⟨false, 43606826846720457⟩), (false, ⟨false, 43599457046703337⟩), (true, ⟨false, 15093350435061041⟩), (true, ⟨false, 7546675217530520⟩), (true, ⟨false, 7075008016434862⟩), (true, ⟨false, 6957091216160947⟩), (true, ⟨false, 6927612016092468⟩)], [(false, ⟨false, 43036127957894753⟩), (false, ⟨false, 42754463413490461⟩), (false, ⟨false, 42613631141288315⟩), (false, ⟨false, 42543215005187242⟩), (false, ⟨false, 42508006937136706⟩), (false, ⟨false, 42490402903111438⟩), (false, ⟨false, 42481600886098804⟩), (false, ⟨false, 42477199877592487⟩), (false, ⟨false, 42474999373339328⟩), (false, ⟨false, 42444183718075369⟩), (false, ⟨false, 42436479804259379⟩), (false, ⟨false, 42434553825805381⟩)], (.coupledZero 10)⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37897538011019249⟩), (false, ⟨false, 34187518779225437⟩), (false, ⟨false, 33260013971276984⟩), (false, ⟨false, 32796261567302757⟩), (false, ⟨false, 32564385365315644⟩), (false, ⟨false, 32448447264322087⟩), (false, ⟨false, 32419462739073698⟩), (false, ⟨false, 32404970476449503⟩), (false, ⟨false, 32397724345137406⟩), (true, ⟨false, 26875354484868842⟩), (true, ⟨false, 23165335253075030⟩), (true, ⟨false, 21310325637178124⟩), (true, ⟨false, 20382820829229671⟩)], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))))

private theorem ok_b0_p42_57 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_57 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_58 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13832095], [0, 0, 0, 12021937], [0, 0, 0, 10211779], [0, 0, 0, 8401621], [0, 0, 0, 6591463]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) .leafJointInward)) (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13671672], [0, 0, 0, 11902945], [0, 0, 0, 10134218], [0, 0, 0, 8365491], [0, 0, 0, 6596764]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 47411, 0], [0, 0, 555115, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13506598], [0, 0, 0, 11737871], [0, 0, 0, 9969144], [0, 0, 0, 8200417], [0, 0, 0, 6431690]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_b0_p42_58 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_58 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_59 : SlimCountTreeJ := .split 3 t_b0_p42_57 t_b0_p42_58

private theorem ok_b0_p42_59 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_57 ok_b0_p42_58

private def t_b0_p42_60 : SlimCountTreeJ := .split 1 t_b0_p42_56 t_b0_p42_59

private theorem ok_b0_p42_60 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_60 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_56 ok_b0_p42_59

private def t_b0_p42_61 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p42_61 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_8 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1231108, 16000000⟩, lamU := ⟨1538885, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_61 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_62 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p42_62 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_8 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1538885, 16000000⟩, lamU := ⟨1846662, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_63 : SlimCountTreeJ := .split 1 t_b0_p42_61 t_b0_p42_62

private theorem ok_b0_p42_63 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_8 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_63 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1231108, 16000000⟩, lamU := ⟨1538885, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1538885, 16000000⟩, lamU := ⟨1846662, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_61 ok_b0_p42_62

private def t_b0_p42_64 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16584065], [0, 0, 0, 15691898], [0, 0, 0, 14799732], [0, 0, 0, 13907565], [0, 0, 0, 13015399]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16507341], [0, 0, 0, 15625556], [0, 0, 0, 14743771], [0, 0, 0, 13861985], [0, 0, 0, 12980200]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12089471], [0, 0, 0, 11449273], [0, 0, 0, 10809075], [0, 0, 0, 10168877], [0, 0, 0, 9528679]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))))

private theorem ok_b0_p42_64 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_9 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_64 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_65 : SlimCountTreeJ := .split 0 t_b0_p42_63 t_b0_p42_64

private theorem ok_b0_p42_65 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_65 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_8_eq pc_b0_p42_9_eq ok_b0_p42_63 ok_b0_p42_64

private def t_b0_p42_66 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12876547], [0, 0, 0, 11066389], [0, 0, 0, 9256231], [0, 0, 0, 7446073], [0, 0, 0, 5635915]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9459644], [0, 0, 0, 8145425], [0, 0, 0, 6831205], [0, 0, 0, 5516985], [0, 0, 0, 4202765]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 7, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 18036333], [0, 0, 0, 15531291], [0, 0, 0, 13026249], [0, 0, 0, 10521207], [0, 0, 0, 8016165]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12882148], [0, 0, 0, 11113421], [0, 0, 0, 9344694], [0, 0, 0, 7575967], [0, 0, 0, 5807240]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_b0_p42_66 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_66 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_67 : SlimCountTreeJ := .split 3 t_b0_p42_65 t_b0_p42_66

private theorem ok_b0_p42_67 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_67 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_65 ok_b0_p42_66

private def t_b0_p42_68 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 30357733744994068⟩), (false, ⟨false, 29171920698033718⟩), (false, ⟨false, 28579014174553543⟩), (false, ⟨false, 28282560912813456⟩), (false, ⟨false, 28134334281943412⟩), (false, ⟨false, 28097277624225901⟩), (false, ⟨false, 28088013459796523⟩), (true, ⟨false, 43807740425809558⟩), (true, ⟨false, 42621927378849208⟩), (true, ⟨false, 42029020855369033⟩), (true, ⟨false, 41732567593628946⟩), (true, ⟨false, 41584340962758902⟩), (true, ⟨false, 41510227647323880⟩), (true, ⟨false, 41500963482894502⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15233346], [0, 0, 0, 13919126], [0, 0, 0, 12604906], [0, 0, 0, 11290686], [0, 0, 0, 9976466]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14850320], [0, 0, 0, 13566180], [0, 0, 0, 12282040], [0, 0, 0, 10997900], [0, 0, 0, 9713760]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 48834357596539014⟩), (false, ⟨false, 42581354066791228⟩), (false, ⟨false, 39454852301917335⟩), (false, ⟨false, 39406000711841180⟩), (false, ⟨false, 39381574916803102⟩), (true, ⟨false, 62196308495066262⟩), (true, ⟨false, 55943304965318476⟩), (true, ⟨false, 54380054082881529⟩), (true, ⟨false, 53598428641663056⟩), (true, ⟨false, 53207615921053819⟩), (true, ⟨false, 53012209560749201⟩), (true, ⟨false, 52963357970673046⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 9904256], [0, 0, 0, 8590036], [0, 0, 0, 7275816], [0, 0, 0, 5961596], [0, 0, 0, 4647376]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 9592512], [0, 0, 0, 8308372], [0, 0, 0, 7024232], [0, 0, 0, 5740092], [0, 0, 0, 4455952]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_b0_p42_68 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_68 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_69 : SlimCountTreeJ := .split 1 t_b0_p42_67 t_b0_p42_68

private theorem ok_b0_p42_69 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_69 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_67 ok_b0_p42_68

private def t_b0_p42_70 : SlimCountTreeJ := .split 2 t_b0_p42_60 t_b0_p42_69

private theorem ok_b0_p42_70 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_70 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_60 ok_b0_p42_69

private def t_b0_p42_71 : SlimCountTreeJ := .split 3 t_b0_p42_53 t_b0_p42_70

private theorem ok_b0_p42_71 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_71 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_53 ok_b0_p42_70

private def t_b0_p42_72 : SlimCountTreeJ := .split 1 t_b0_p42_50 t_b0_p42_71

private theorem ok_b0_p42_72 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨307777, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_50 ok_b0_p42_71

private def t_b0_p42_73 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5176666], [0, 0, 0, 6590803], [0, 0, 0, 8709706], [0, 0, 0, 10828610], [0, 0, 0, 12947514]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))

private theorem ok_b0_p42_73 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_8 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_73 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_74 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [10], 5, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7294741], [0, 0, 0, 9217609], [0, 0, 0, 12210533], [0, 0, 0, 15203457], [0, 0, 0, 18196381]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)))

private theorem ok_b0_p42_74 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_9 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_74 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_75 : SlimCountTreeJ := .split 0 t_b0_p42_73 t_b0_p42_74

private theorem ok_b0_p42_75 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_75 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_8_eq pc_b0_p42_9_eq ok_b0_p42_73 ok_b0_p42_74

private def t_b0_p42_76 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p42_76 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_76 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_77 : SlimCountTreeJ := .split 3 t_b0_p42_75 t_b0_p42_76

private theorem ok_b0_p42_77 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_77 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_75 ok_b0_p42_76

private def t_b0_p42_78 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7612484], [0, 0, 0, 9803348], [0, 0, 0, 12804344], [0, 0, 0, 15805340], [0, 0, 0, 18806337]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7568922], [0, 0, 0, 9680618], [0, 0, 0, 12673542], [0, 0, 0, 15666466], [0, 0, 0, 18659389]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))

private theorem ok_b0_p42_78 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 8000000⟩, lamU := ⟨615554, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_78 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_79 : SlimCountTreeJ := .split 1 t_b0_p42_77 t_b0_p42_78

private theorem ok_b0_p42_79 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 8000000⟩, lamU := ⟨615554, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_77 ok_b0_p42_78

private def t_b0_p42_80 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p42_80 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_80 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_81 : SlimCountTreeJ := .split 3 t_b0_p42_79 t_b0_p42_80

private theorem ok_b0_p42_81 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_81 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_79 ok_b0_p42_80

private def t_b0_p42_82 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5828921], [0, 0, 0, 7090724], [0, 0, 0, 9209627], [0, 0, 0, 11328531], [0, 0, 0, 13447435]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3254043], [0, 0, 0, 3917217], [0, 0, 0, 5060948], [0, 0, 0, 6204680], [0, 0, 0, 7348411]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3231685], [0, 0, 0, 3871563], [0, 0, 0, 5012218], [0, 0, 0, 6152873], [0, 0, 0, 7293528]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 92264627051174091⟩), (false, ⟨false, 90894909755579487⟩), (false, ⟨false, 90809302424604824⟩), (true, ⟨false, 76704168553297808⟩), (true, ⟨false, 71225299370919393⟩), (true, ⟨false, 69855582075324789⟩), (true, ⟨false, 69513152751426138⟩)], [], .fast⟩, [], [4, 6], 5, true⟩))))

private theorem ok_b0_p42_82 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_82 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_83 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4, 6], 5, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4785567], [0, 0, 0, 4741042], [0, 0, 0, 5510230], [0, 0, 0, 6279419], [0, 0, 0, 7048607]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 58726074402153813⟩), (false, ⟨false, 54053394189953330⟩), (false, ⟨false, 52885224136903209⟩), (false, ⟨false, 52812213508587576⟩), (false, ⟨false, 52775708194429760⟩), (true, ⟨false, 18690720848801929⟩), (true, ⟨false, 14018040636601446⟩), (true, ⟨false, 11681700530501205⟩), (true, ⟨false, 10513530477451084⟩), (true, ⟨false, 9929445450926024⟩), (true, ⟨false, 9783424194294759⟩), (true, ⟨false, 9765171537215850⟩)], [(false, ⟨false, 52377572111896076⟩), (false, ⟨false, 52278038091262655⟩), (false, ⟨false, 52228271080945944⟩), (false, ⟨false, 52203387575787589⟩), (false, ⟨false, 52190945823208411⟩), (false, ⟨false, 52184724946918822⟩), (false, ⟨false, 52181614508774028⟩), (false, ⟨false, 52157891342845469⟩), (false, ⟨false, 52146029759881189⟩), (false, ⟨false, 52140098968399049⟩), (false, ⟨false, 52137133572657979⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩))))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 6, true⟩)) .leafJointInward))

private theorem ok_b0_p42_83 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_8 spec_b0_p42 5
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_83 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_84 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4749463], [0, 0, 0, 4680973], [0, 0, 0, 5448093], [0, 0, 0, 6215212], [0, 0, 0, 6982332]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6982332], [0, 0, 0, 7749451], [0, 0, 0, 8516570], [0, 0, 0, 9283690], [0, 0, 0, 10050809]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5302262], [0, 0, 0, 5872590], [0, 0, 0, 6442917], [0, 0, 0, 7013244], [0, 0, 0, 7583572]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_b0_p42_84 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_9 spec_b0_p42 5
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_84 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_85 : SlimCountTreeJ := .split 0 t_b0_p42_83 t_b0_p42_84

private theorem ok_b0_p42_85 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_85 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_8_eq pc_b0_p42_9_eq ok_b0_p42_83 ok_b0_p42_84

private def t_b0_p42_86 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward)) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 73160536885902103⟩), (false, ⟨false, 66731479342546087⟩), (false, ⟨false, 63516950570868079⟩), (false, ⟨false, 63416496546753141⟩), (false, ⟨false, 63366269534695672⟩), (true, ⟨false, 25716230173424063⟩), (true, ⟨false, 24108965787585059⟩), (true, ⟨false, 23707149691125308⟩), (true, ⟨false, 23682036185096573⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4445394], [0, 0, 0, 5114025], [0, 0, 0, 5782656], [0, 0, 0, 6451287], [0, 0, 0, 7119918]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 6, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p42_86 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_86 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_87 : SlimCountTreeJ := .split 3 t_b0_p42_85 t_b0_p42_86

private theorem ok_b0_p42_87 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_87 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_85 ok_b0_p42_86

private def t_b0_p42_88 : SlimCountTreeJ := .split 1 t_b0_p42_82 t_b0_p42_87

private theorem ok_b0_p42_88 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_88 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_82 ok_b0_p42_87

private def t_b0_p42_89 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3066295], [0, 0, 0, 3981188], [0, 0, 0, 5124919], [0, 0, 0, 6268650], [0, 0, 0, 7412382]⟩) (.active ⟨[0, 0, 0, 148607], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3045847], [0, 0, 0, 3932090], [0, 0, 0, 5072745], [0, 0, 0, 6213400], [0, 0, 0, 7354055]⟩) (.active ⟨[0, 0, 0, 155299], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_b0_p42_89 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_89 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_90 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [2, 3, 4, 6, 8], 7, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 4, true⟩)) .leafJointInward) .leafJointInward)) (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) .leafJointInward)))

private theorem ok_b0_p42_90 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_90 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_91 : SlimCountTreeJ := .split 1 t_b0_p42_89 t_b0_p42_90

private theorem ok_b0_p42_91 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_91 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_89 ok_b0_p42_90

private def t_b0_p42_92 : SlimCountTreeJ := .split 2 t_b0_p42_88 t_b0_p42_91

private theorem ok_b0_p42_92 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_92 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_88 ok_b0_p42_91

private def t_b0_p42_93 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))

private theorem ok_b0_p42_93 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_93 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_94 : SlimCountTreeJ := .split 3 t_b0_p42_92 t_b0_p42_93

private theorem ok_b0_p42_94 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_94 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_92 ok_b0_p42_93

private def t_b0_p42_95 : SlimCountTreeJ := .split 1 t_b0_p42_81 t_b0_p42_94

private theorem ok_b0_p42_95 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨307777, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_95 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_81 ok_b0_p42_94

private def t_b0_p42_96 : SlimCountTreeJ := .split 3 t_b0_p42_72 t_b0_p42_95

private theorem ok_b0_p42_96 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨307777, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_96 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨307777, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨307777, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_72 ok_b0_p42_95

private def t_b0_p42_97 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_b0_p42_97 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 2000000⟩, lamU := ⟨615554, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_97 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_98 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward) (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_b0_p42_98 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 2000000⟩, lamU := ⟨615554, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_98 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_99 : SlimCountTreeJ := .split 3 t_b0_p42_97 t_b0_p42_98

private theorem ok_b0_p42_99 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 2000000⟩, lamU := ⟨615554, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_99 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 2000000⟩, lamU := ⟨615554, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 2000000⟩, lamU := ⟨615554, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_97 ok_b0_p42_98

private def t_b0_p42_100 : SlimCountTreeJ := .split 1 t_b0_p42_96 t_b0_p42_99

private theorem ok_b0_p42_100 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      spec_b0_p42.rootBoxShift t_b0_p42_100 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨307777, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 2000000⟩, lamU := ⟨615554, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_96 ok_b0_p42_99

private def t_b0_p42_101 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p42_101 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_101 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_102 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p42_102 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_102 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_103 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 23508535], [0, 0, 0, 21392864], [0, 0, 0, 19277193], [0, 0, 0, 17161522], [0, 0, 0, 15045850]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 98798931495357186⟩), (false, ⟨false, 97152282637101233⟩), (false, ⟨false, 96328958207973256⟩), (false, ⟨false, 96123127100691262⟩), (false, ⟨false, 96020211547050265⟩), (false, ⟨false, 95968753770229766⟩), (true, ⟨false, 98798931495357186⟩), (true, ⟨false, 97152282637101233⟩), (true, ⟨false, 96328958207973256⟩), (true, ⟨false, 96123127100691262⟩), (true, ⟨false, 96020211547050265⟩), (true, ⟨false, 95968753770229766⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 10980719], [0, 0, 0, 9442592], [0, 0, 0, 7904464], [0, 0, 0, 6366337], [0, 0, 0, 4828209]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14983809], [0, 0, 0, 12868138], [0, 0, 0, 10752467], [0, 0, 0, 8636796], [0, 0, 0, 6521125]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p42_103 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 8000000⟩, lamU := ⟨615554, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_103 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_104 : SlimCountTreeJ := .split 1 t_b0_p42_102 t_b0_p42_103

private theorem ok_b0_p42_104 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_104 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨307777, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 8000000⟩, lamU := ⟨615554, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_102 ok_b0_p42_103

private def t_b0_p42_105 : SlimCountTreeJ := .split 3 t_b0_p42_101 t_b0_p42_104

private theorem ok_b0_p42_105 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_105 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_101 ok_b0_p42_104

private def t_b0_p42_106 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_b0_p42_106 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_106 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_107 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 72806880108655228⟩), (false, ⟨false, 66436765361507024⟩), (false, ⟨false, 63251707987932922⟩), (false, ⟨false, 63052641902084540⟩), (false, ⟨false, 62953108859160349⟩), (false, ⟨false, 62928225598429301⟩), (false, ⟨false, 62915783968063777⟩), (true, ⟨false, 25480458988592813⟩), (true, ⟨false, 23887930301805762⟩), (true, ⟨false, 23489798130108999⟩), (true, ⟨false, 23390265087184808⟩), (true, ⟨false, 23340498565722712⟩), (true, ⟨false, 23315615304991664⟩)], [], .fast⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 23953081], [0, 0, 0, 22414954], [0, 0, 0, 20876826], [0, 0, 0, 19338699], [0, 0, 0, 17800571]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 23795939], [0, 0, 0, 22257811], [0, 0, 0, 20719684], [0, 0, 0, 19181556], [0, 0, 0, 17643429]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward)) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69868376975512667⟩), (false, ⟨false, 63988012750554890⟩), (false, ⟨false, 61047830638076002⟩), (false, ⟨false, 59577739581836558⟩), (false, ⟨false, 59393978199806627⟩), (false, ⟨false, 59302097508791662⟩), (true, ⟨false, 23521456899831106⟩), (true, ⟨false, 20581274787352217⟩), (true, ⟨false, 20213752023292356⟩), (true, ⟨false, 20190781850538614⟩), (true, ⟨false, 20179296764161743⟩)], [(false, ⟨false, 59205551001436093⟩), (false, ⟨false, 59157277747758308⟩), (false, ⟨false, 59133141120919416⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 46358326919126794⟩), (false, ⟨false, 46267856911278998⟩), (false, ⟨false, 46245239409317049⟩), (true, ⟨false, 35270778506301426⟩), (true, ⟨false, 33823258380736704⟩), (true, ⟨false, 33099498317954343⟩), (true, ⟨false, 33076880815992394⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 24118254], [0, 0, 0, 22582224], [0, 0, 0, 21046194], [0, 0, 0, 19510164], [0, 0, 0, 17974134]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 42943231408805987⟩), (false, ⟨false, 38932516372725658⟩), (false, ⟨false, 36927158854685494⟩), (false, ⟨false, 35924480095665412⟩), (false, ⟨false, 35799145250787901⟩), (false, ⟨false, 35783478395178212⟩), (false, ⟨false, 35775644967373367⟩), (true, ⟨false, 30084017294963840⟩), (true, ⟨false, 22062587222803183⟩), (true, ⟨false, 21937252377925672⟩), (true, ⟨false, 21921585522315983⟩)], [], (.coupledZero 12)⟩, [], [4], 1, true⟩))))))

private theorem ok_b0_p42_107 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_107 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_108 : SlimCountTreeJ := .split 1 t_b0_p42_106 t_b0_p42_107

private theorem ok_b0_p42_108 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_108 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_106 ok_b0_p42_107

private def t_b0_p42_109 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_b0_p42_109 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_109 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_110 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) .leafJointInward))

private theorem ok_b0_p42_110 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_110 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_111 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) .leafJointInward))

private theorem ok_b0_p42_111 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_111 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_112 : SlimCountTreeJ := .split 3 t_b0_p42_110 t_b0_p42_111

private theorem ok_b0_p42_112 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_112 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_110 ok_b0_p42_111

private def t_b0_p42_113 : SlimCountTreeJ := .split 1 t_b0_p42_109 t_b0_p42_112

private theorem ok_b0_p42_113 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_113 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_109 ok_b0_p42_112

private def t_b0_p42_114 : SlimCountTreeJ := .split 2 t_b0_p42_108 t_b0_p42_113

private theorem ok_b0_p42_114 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_114 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_108 ok_b0_p42_113

private def t_b0_p42_115 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17352552], [0, 0, 0, 15814425], [0, 0, 0, 14276297], [0, 0, 0, 12738170], [0, 0, 0, 11200042]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17689992], [0, 0, 0, 16151865], [0, 0, 0, 14613737], [0, 0, 0, 13075610], [0, 0, 0, 11537482]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17740121], [0, 0, 0, 16204091], [0, 0, 0, 14668061], [0, 0, 0, 13132031], [0, 0, 0, 11596001]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))))

private theorem ok_b0_p42_115 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_115 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_116 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17151761], [0, 0, 0, 15613633], [0, 0, 0, 14075506], [0, 0, 0, 12537378], [0, 0, 0, 10999251]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12848109], [0, 0, 0, 11704563], [0, 0, 0, 10561017], [0, 0, 0, 9417471], [0, 0, 0, 8273925]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17197516], [0, 0, 0, 15661486], [0, 0, 0, 14125456], [0, 0, 0, 12589426], [0, 0, 0, 11053396]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12891608], [0, 0, 0, 12318940], [0, 0, 0, 11746272], [0, 0, 0, 11173605], [0, 0, 0, 10600937]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15269807], [0, 0, 0, 13163709], [0, 0, 0, 11057611], [0, 0, 0, 8951513], [0, 0, 0, 6845415]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))

private theorem ok_b0_p42_116 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_116 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_117 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 44825483591193254⟩), (false, ⟨false, 39240625729003095⟩), (false, ⟨false, 36448196797908016⟩), (false, ⟨false, 35051982332360476⟩), (false, ⟨false, 34877455524167033⟩), (false, ⟨false, 34855639673142852⟩), (false, ⟨false, 34844731747630762⟩), (true, ⟨false, 58187434489720502⟩), (true, ⟨false, 52602576627530343⟩), (true, ⟨false, 49810147696435264⟩), (true, ⟨false, 48413933230887724⟩), (true, ⟨false, 48326669826791002⟩), (true, ⟨false, 48304853975766821⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13229167], [0, 0, 0, 12085621], [0, 0, 0, 10942075], [0, 0, 0, 9798529], [0, 0, 0, 8654983]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) .leafJointInward) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11342730], [0, 0, 0, 9813650], [0, 0, 0, 8284570], [0, 0, 0, 6755491], [0, 0, 0, 5226411]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))

private theorem ok_b0_p42_117 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_117 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_118 : SlimCountTreeJ := .split 1 t_b0_p42_116 t_b0_p42_117

private theorem ok_b0_p42_118 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_118 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨615554, 8000000⟩, lamU := ⟨923331, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨923331, 8000000⟩, lamU := ⟨1231108, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_116 ok_b0_p42_117

private def t_b0_p42_119 : SlimCountTreeJ := .split 2 t_b0_p42_115 t_b0_p42_118

private theorem ok_b0_p42_119 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_119 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_115 ok_b0_p42_118

private def t_b0_p42_120 : SlimCountTreeJ := .split 3 t_b0_p42_114 t_b0_p42_119

private theorem ok_b0_p42_120 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_120 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_114 ok_b0_p42_119

private def t_b0_p42_121 : SlimCountTreeJ := .split 1 t_b0_p42_105 t_b0_p42_120

private theorem ok_b0_p42_121 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨307777, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_121 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨307777, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 4000000⟩, lamU := ⟨615554, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_105 ok_b0_p42_120

private def t_b0_p42_122 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) (.split 3 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_b0_p42_122 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨307777, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_122 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_123 : SlimCountTreeJ := .split 3 t_b0_p42_121 t_b0_p42_122

private theorem ok_b0_p42_123 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨307777, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_123 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨307777, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨307777, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_121 ok_b0_p42_122

private def t_b0_p42_124 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward) (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16388548], [0, 0, 0, 14282450], [0, 0, 0, 12176352], [0, 0, 0, 10070254], [0, 0, 0, 7964156]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_b0_p42_124 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 2000000⟩, lamU := ⟨615554, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_124 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_125 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) .leafJointInward) .leafJointInward)

private theorem ok_b0_p42_125 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 2000000⟩, lamU := ⟨615554, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_125 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_126 : SlimCountTreeJ := .split 3 t_b0_p42_124 t_b0_p42_125

private theorem ok_b0_p42_126 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 2000000⟩, lamU := ⟨615554, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ } t_b0_p42_126 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 2000000⟩, lamU := ⟨615554, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 2000000⟩, lamU := ⟨615554, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_124 ok_b0_p42_125

private def t_b0_p42_127 : SlimCountTreeJ := .split 1 t_b0_p42_123 t_b0_p42_126

private theorem ok_b0_p42_127 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      spec_b0_p42.rootBoxShift t_b0_p42_127 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨307777, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨307777, 2000000⟩, lamU := ⟨615554, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1600⟩, a0U := ⟨191, 1600⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_123 ok_b0_p42_126

private def t_b0_p42_128 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_128 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 7
      spec_b0_p42.rootBoxShift t_b0_p42_128 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_129 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_129 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 8
      spec_b0_p42.rootBoxShift t_b0_p42_129 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_130 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_130 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 9
      spec_b0_p42.rootBoxShift t_b0_p42_130 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_131 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_131 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 10
      spec_b0_p42.rootBoxShift t_b0_p42_131 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_132 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_132 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 11
      spec_b0_p42.rootBoxShift t_b0_p42_132 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_133 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_133 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 12
      spec_b0_p42.rootBoxShift t_b0_p42_133 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_134 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_134 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 13
      spec_b0_p42.rootBoxShift t_b0_p42_134 = true := by
  prawitz_kernel_rfl

private def roots_b0_p42 : List SlimCountTreeJ :=
  [t_b0_p42_1, t_b0_p42_2, t_b0_p42_3, t_b0_p42_4, t_b0_p42_5, t_b0_p42_100, t_b0_p42_127, t_b0_p42_128, t_b0_p42_129, t_b0_p42_130, t_b0_p42_131, t_b0_p42_132, t_b0_p42_133, t_b0_p42_134]

private theorem roots_b0_p42_ok :
    checkJointCountForestFast spec_b0_p42 roots_b0_p42 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p42_eq rc0_b0_p42_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p42_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p42_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p42_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p42_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p42_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p42_100
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p42_127
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p42_128
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p42_129
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p42_130
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p42_131
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p42_132
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p42_133
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p42_134
    (by decide)))))))))))))))

theorem b0_p42_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p42 P H) :
    Real.sqrt (spec_b0_p42.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p42.n H - gaussianCDF (H / Real.sqrt (spec_b0_p42.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p42_ok

end BerryEsseen.Data.Finite12To14.N13

end
