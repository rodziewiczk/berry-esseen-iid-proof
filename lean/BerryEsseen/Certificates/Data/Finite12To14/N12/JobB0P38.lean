module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p38 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨38, 100⟩, pU := ⟨39, 100⟩,
    lamMax := ⟨37977, 100000⟩, d0 := ⟨2192, 15625⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨3, 2⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨379629, 1000000⟩, outer1 := ⟨504123, 1000000⟩,
    hMinus := ⟨866911, 500000⟩, hPlus := ⟨1606577, 1000000⟩,
    dCap := ⟨279569, 250000⟩,
    bCharge := ⟨4701, 250000⟩, gCharge := ⟨1959317, 250000⟩, hCharge := ⟨1447549, 500000⟩,
    gapA := ⟨9639, 20000⟩, gapB := ⟨115771, 125000⟩,
    quads := [
    { a := ⟨false, 165489, 200000⟩, fPlus := ⟨false, 7399, 20000⟩, fMinus := ⟨false, 14169, 20000⟩, qBudget := ⟨426103, 1000000⟩ },
    { a := ⟨false, 6901, 8000⟩, fPlus := ⟨false, 7399, 20000⟩, fMinus := ⟨false, 14169, 20000⟩, qBudget := ⟨236507, 500000⟩ },
    { a := ⟨false, 413881, 500000⟩, fPlus := ⟨false, 46233, 125000⟩, fMinus := ⟨false, 354357, 500000⟩, qBudget := ⟨213179, 500000⟩ },
    { a := ⟨false, 431481, 500000⟩, fPlus := ⟨false, 46233, 125000⟩, fMinus := ⟨false, 354357, 500000⟩, qBudget := ⟨236639, 500000⟩ },
    { a := ⟨false, 362181, 500000⟩, fPlus := ⟨false, 7333, 20000⟩, fMinus := ⟨false, 718681, 1000000⟩, qBudget := ⟨435971, 1000000⟩ },
    { a := ⟨false, 47257, 62500⟩, fPlus := ⟨false, 7333, 20000⟩, fMinus := ⟨false, 718681, 1000000⟩, qBudget := ⟨120811, 250000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 131707, 1000000⟩, ⟨false, 253257, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p38 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_b0_p38_eq :
    sqN_b0_p38 = sqrtCheckedF (DInterval.ofNat spec_b0_p38.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p38 : ProbSlabCache :=
  { n := 12, pL := ⟨38, 100⟩, pU := ⟨39, 100⟩,
    massTbl := [(⟨false, 3060256013198813⟩, ⟨false, 3719632329966848⟩), (⟨false, 23478685478312196⟩, ⟨false, 27357295846207788⟩), (⟨false, 82560295657343724⟩, ⟨false, 92220561804152100⟩), (⟨false, 175948171073027540⟩, ⟨false, 188407599384826800⟩), (⟨false, 253105770682920870⟩, ⟨false, 259820157216172410⟩), (⟨false, 254791379979729648⟩, ⟨false, 258914755583840664⟩), (⟨false, 182189535146795484⟩, ⟨false, 193124940640406544⟩), (⟨false, 95712474685413168⟩, ⟨false, 105834276603875952⟩), (⟨false, 36664052802880140⟩, ⟨false, 42290335938024405⟩), (⟨false, 9987340548454720⟩, ⟨false, 12016926058892260⟩), (⟨false, 1836381971812608⟩, ⟨false, 2304885817853124⟩), (⟨false, 204640806243036⟩, ⟨false, 267930095070864⟩), (⟨false, 10452084189833⟩, ⟨false, 14274964081644⟩)],
    cumHiTbl := [⟨false, 3719632329966848⟩, ⟨false, 31076928176174636⟩, ⟨false, 123297489980326736⟩, ⟨false, 311705089365153536⟩, ⟨false, 571525246581325946⟩, ⟨false, 826316626561056386⟩, ⟨false, 1008506161707853718⟩, ⟨false, 1104218636393267678⟩, ⟨false, 1140882689196148313⟩, ⟨false, 1150870029744603253⟩, ⟨false, 1152706411716415993⟩, ⟨false, 1152911052522659065⟩, ⟨false, 1152921504606848899⟩],
    cdfMidTbl := [⟨⟨false, 3375212565051251⟩, ⟨false, 3375212565051252⟩⟩, ⟨⟨false, 28730467931777711⟩, ⟨false, 28730467931777736⟩⟩, ⟨⟨false, 116030879702579765⟩, ⟨false, 116030879702579922⟩⟩, ⟨⟨false, 298202470660621945⟩, ⟨false, 298202470660622322⟩⟩, ⟨⟨false, 554797821339327610⟩, ⟨false, 554797821339328482⟩⟩, ⟨⟨false, 811810400230518634⟩, ⟨false, 811810400230520298⟩⟩, ⟨⟨false, 999520129258096006⟩, ⟨false, 999520129258098594⟩⟩, ⟨⟨false, 1100242422882649486⟩, ⟨false, 1100242422882652866⟩⟩, ⟨⟨false, 1139651043863800996⟩, ⟨false, 1139651043863804871⟩⟩, ⟨⟨false, 1150615682763705796⟩, ⟨false, 1150615682763709891⟩⟩, ⟨⟨false, 1152674895435151330⟩, ⟨false, 1152674895435155491⟩⟩, ⟨⟨false, 1152909277365234550⟩, ⟨false, 1152909277365238735⟩⟩, ⟨⟨false, 1152921504606844583⟩, ⟨false, 1152921504606848769⟩⟩] }

private theorem rc0_b0_p38_eq :
    rc0_b0_p38 = buildProbSlabCache spec_b0_p38.n
      spec_b0_p38.rootBoxShift.pL spec_b0_p38.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p38_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_1 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 0
      spec_b0_p38.rootBoxShift t_b0_p38_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_2 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 1
      spec_b0_p38.rootBoxShift t_b0_p38_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_3 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 2
      spec_b0_p38.rootBoxShift t_b0_p38_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_4 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 3
      spec_b0_p38.rootBoxShift t_b0_p38_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_5 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_b0_p38_5 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_6 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_b0_p38_6 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨37977, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_6 = true := by
  prawitz_kernel_rfl

private def pc_b0_p38_7 : ProbSlabCache :=
  { n := 12, pL := ⟨76, 200⟩, pU := ⟨77, 200⟩,
    massTbl := [(⟨false, 3375212565051251⟩, ⟨false, 3719632329966848⟩), (⟨false, 25355255366726460⟩, ⟨false, 27357295846207788⟩), (⟨false, 87300411770802054⟩, ⟨false, 92220561804152100⟩), (⟨false, 182171590958042180⟩, ⟨false, 188407599384826800⟩), (⟨false, 256595350678705665⟩, ⟨false, 259820157216172410⟩), (⟨false, 254791379979729648⟩, ⟨false, 257012578891191816⟩), (⟨false, 182189535146795484⟩, ⟨false, 187709729027578296⟩), (⟨false, 95712474685413168⟩, ⟨false, 100722293624554272⟩), (⟨false, 36664052802880140⟩, ⟨false, 39408620981152005⟩), (⟨false, 9987340548454720⟩, ⟨false, 10964638899905020⟩), (⟨false, 1836381971812608⟩, ⟨false, 2059212671445600⟩), (⟨false, 204640806243036⟩, ⟨false, 234381930083244⟩), (⟨false, 10452084189833⟩, ⟨false, 12227241610034⟩)],
    cumHiTbl := [⟨false, 3719632329966848⟩, ⟨false, 31076928176174636⟩, ⟨false, 123297489980326736⟩, ⟨false, 311705089365153536⟩, ⟨false, 571525246581325946⟩, ⟨false, 826316626561056386⟩, ⟨false, 1008506161707853718⟩, ⟨false, 1104218636393267678⟩, ⟨false, 1140882689196148313⟩, ⟨false, 1150870029744603253⟩, ⟨false, 1152706411716415993⟩, ⟨false, 1152911052522659065⟩, ⟨false, 1152921504606848899⟩],
    cdfMidTbl := [⟨⟨false, 3543588495261442⟩, ⟨false, 3543588495261443⟩⟩, ⟨⟨false, 29883784759633930⟩, ⟨false, 29883784759633955⟩⟩, ⟨⟨false, 119621740858700524⟩, ⟨false, 119621740858700615⟩⟩, ⟨⟨false, 304910638067299444⟩, ⟨false, 304910638067299975⟩⟩, ⟨⟨false, 563152350067543339⟩, ⟨false, 563152350067544365⟩⟩, ⟨⟨false, 819093933458878147⟩, ⟨false, 819093933458879965⟩⟩, ⟨⟨false, 1004055765990672619⟩, ⟨false, 1004055765990675361⟩⟩, ⟨⟨false, 1102259908422243883⟩, ⟨false, 1102259908422247417⟩⟩, ⟨⟨false, 1140279224697624268⟩, ⟨false, 1140279224697628297⟩⟩, ⟨⟨false, 1150746081000158108⟩, ⟨false, 1150746081000162357⟩⟩, ⟨⟨false, 1152691136483098568⟩, ⟨false, 1152691136483102949⟩⟩, ⟨⟨false, 1152910196835612284⟩, ⟨false, 1152910196835616689⟩⟩, ⟨⟨false, 1152921504606845280⟩, ⟨false, 1152921504606849686⟩⟩] }

private theorem pc_b0_p38_7_eq :
    pc_b0_p38_7 = buildProbSlabCache spec_b0_p38.n ⟨76, 200⟩ ⟨77, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p38_8 : ProbSlabCache :=
  { n := 12, pL := ⟨77, 200⟩, pU := ⟨78, 200⟩,
    massTbl := [(⟨false, 3060256013198813⟩, ⟨false, 3375212565051252⟩), (⟨false, 23478685478312196⟩, ⟨false, 25355255366726484⟩), (⟨false, 82560295657343724⟩, ⟨false, 87300411770802186⟩), (⟨false, 175948171073027540⟩, ⟨false, 182171590958042400⟩), (⟨false, 253105770682920870⟩, ⟨false, 256595350678706160⟩), (⟨false, 257012578891191024⟩, ⟨false, 258914755583840664⟩), (⟨false, 187709729027577372⟩, ⟨false, 193124940640406544⟩), (⟨false, 100722293624553480⟩, ⟨false, 105834276603875952⟩), (⟨false, 39408620981151510⟩, ⟨false, 42290335938024405⟩), (⟨false, 10964638899904800⟩, ⟨false, 12016926058892260⟩), (⟨false, 2059212671445534⟩, ⟨false, 2304885817853124⟩), (⟨false, 234381930083220⟩, ⟨false, 267930095070864⟩), (⟨false, 12227241610033⟩, ⟨false, 14274964081644⟩)],
    cumHiTbl := [⟨false, 3375212565051252⟩, ⟨false, 28730467931777736⟩, ⟨false, 116030879702579922⟩, ⟨false, 298202470660622322⟩, ⟨false, 554797821339328482⟩, ⟨false, 811810400230520298⟩, ⟨false, 999520129258098594⟩, ⟨false, 1100242422882652866⟩, ⟨false, 1139651043863804871⟩, ⟨false, 1150615682763709891⟩, ⟨false, 1152674895435155491⟩, ⟨false, 1152909277365238735⟩, ⟨false, 1152921504606848769⟩],
    cdfMidTbl := [⟨⟨false, 3214199700417740⟩, ⟨false, 3214199700417742⟩⟩, ⟨⟨false, 27615879058691192⟩, ⟨false, 27615879058691218⟩⟩, ⟨⟨false, 112523763356356940⟩, ⟨false, 112523763356357098⟩⟩, ⟨⟨false, 291581206433066940⟩, ⟨false, 291581206433067538⟩⟩, ⟨⟨false, 546463995302465520⟩, ⟨false, 546463995302466613⟩⟩, ⟨⟨false, 804467797913121864⟩, ⟨false, 804467797913123749⟩⟩, ⟨⟨false, 994899176030510580⟩, ⟨false, 994899176030513389⟩⟩, ⟨⟨false, 1098165171161222796⟩, ⟨false, 1098165171161226397⟩⟩, ⟨⟨false, 1138997388623621466⟩, ⟨false, 1138997388623626057⟩⟩, ⟨⟨false, 1150478556345474966⟩, ⟨false, 1150478556345479997⟩⟩, ⟨⟨false, 1152657635117173674⟩, ⟨false, 1152657635117178837⟩⟩, ⟨⟨false, 1152908289818185398⟩, ⟨false, 1152908289818190585⟩⟩, ⟨⟨false, 1152921504606844179⟩, ⟨false, 1152921504606849367⟩⟩] }

private theorem pc_b0_p38_8_eq :
    pc_b0_p38_8 = buildProbSlabCache spec_b0_p38.n ⟨77, 200⟩ ⟨78, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p38_9 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))

private theorem ok_b0_p38_9 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_7 spec_b0_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨37977, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_10 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11758881], [0, 0, 0, 10915313], [0, 0, 0, 10071745], [0, 0, 0, 9228176], [0, 0, 0, 8384608]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11735737], [0, 0, 0, 10897519], [0, 0, 0, 10059302], [0, 0, 0, 9221085], [0, 0, 0, 8382868]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15321101], [0, 0, 0, 13641918], [0, 0, 0, 11962735], [0, 0, 0, 10283552], [0, 0, 0, 8604370]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15225279], [0, 0, 0, 13567671], [0, 0, 0, 11910063], [0, 0, 0, 10252455], [0, 0, 0, 8594847]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p38_10 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_7 spec_b0_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨37977, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_11 : SlimCountTreeJ := .split 3 t_b0_p38_9 t_b0_p38_10

private theorem ok_b0_p38_11 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_7 spec_b0_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨37977, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨37977, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨37977, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_9 ok_b0_p38_10

private def t_b0_p38_12 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132677891668091286⟩), (false, ⟨false, 123200899406084765⟩), (false, ⟨false, 118462403275081505⟩), (false, ⟨false, 116093155209579875⟩), (false, ⟨false, 115500843193204467⟩), (false, ⟨false, 115204687185016763⟩), (false, ⟨false, 115056609180922911⟩), (false, ⟨false, 115019589679899448⟩), (true, ⟨false, 132677891668091286⟩), (true, ⟨false, 123200899406084765⟩), (true, ⟨false, 118462403275081505⟩), (true, ⟨false, 116093155209579875⟩), (true, ⟨false, 115500843193204467⟩), (true, ⟨false, 115204687185016763⟩), (true, ⟨false, 115056609180922911⟩), (true, ⟨false, 115019589679899448⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 23068633], [0, 0, 0, 21389450], [0, 0, 0, 19710267], [0, 0, 0, 18031085], [0, 0, 0, 16351902]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 15294675], [0, 0, 0, 14147770], [0, 0, 0, 13000866], [0, 0, 0, 11853961], [0, 0, 0, 10707057]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 22030969], [0, 0, 0, 20373361], [0, 0, 0, 18715753], [0, 0, 0, 17058145], [0, 0, 0, 15400538]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 22206106], [0, 0, 0, 20548498], [0, 0, 0, 18890890], [0, 0, 0, 17233282], [0, 0, 0, 15575674]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15498713], [0, 0, 0, 13819530], [0, 0, 0, 12140348], [0, 0, 0, 10461165], [0, 0, 0, 8781982]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p38_12 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_7 spec_b0_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨37977, 1600000⟩, lamU := ⟨75954, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_13 : SlimCountTreeJ := .split 1 t_b0_p38_11 t_b0_p38_12

private theorem ok_b0_p38_13 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_7 spec_b0_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨37977, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨37977, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨37977, 1600000⟩, lamU := ⟨75954, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_11 ok_b0_p38_12

private def t_b0_p38_14 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15124704], [0, 0, 0, 13488816], [0, 0, 0, 11852929], [0, 0, 0, 10217041], [0, 0, 0, 8581153]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 121305496301112129⟩), (false, ⟨false, 116251100621899123⟩), (false, ⟨false, 114987501702095871⟩), (false, ⟨false, 114829551837120464⟩), (true, ⟨false, 121305496301112129⟩), (true, ⟨false, 116251100621899123⟩), (true, ⟨false, 114987501702095871⟩), (true, ⟨false, 114829551837120464⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 8666299], [0, 0, 0, 8112252], [0, 0, 0, 7558205], [0, 0, 0, 7004158], [0, 0, 0, 6450111]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11602152], [0, 0, 0, 10796430], [0, 0, 0, 9990708], [0, 0, 0, 9184985], [0, 0, 0, 8379263]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15019512], [0, 0, 0, 13405476], [0, 0, 0, 11791441], [0, 0, 0, 10177405], [0, 0, 0, 8563370]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p38_14 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_8 spec_b0_p38 4
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨37977, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_15 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21841147], [0, 0, 0, 20205259], [0, 0, 0, 18569372], [0, 0, 0, 16933484], [0, 0, 0, 15297597]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 22013920], [0, 0, 0, 20378033], [0, 0, 0, 18742145], [0, 0, 0, 17106258], [0, 0, 0, 15470370]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21646171], [0, 0, 0, 20032135], [0, 0, 0, 18418100], [0, 0, 0, 16804064], [0, 0, 0, 15190029]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21816570], [0, 0, 0, 20202535], [0, 0, 0, 18588499], [0, 0, 0, 16974464], [0, 0, 0, 15360428]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩)))))

private theorem ok_b0_p38_15 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_8 spec_b0_p38 4
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨37977, 1600000⟩, lamU := ⟨75954, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_16 : SlimCountTreeJ := .split 1 t_b0_p38_14 t_b0_p38_15

private theorem ok_b0_p38_16 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_8 spec_b0_p38 4
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨37977, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨37977, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨37977, 1600000⟩, lamU := ⟨75954, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_14 ok_b0_p38_15

private def t_b0_p38_17 : SlimCountTreeJ := .split 0 t_b0_p38_13 t_b0_p38_16

private theorem ok_b0_p38_17 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨37977, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_17 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨37977, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨37977, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p38_7_eq pc_b0_p38_8_eq ok_b0_p38_13 ok_b0_p38_16

private def t_b0_p38_18 : SlimCountTreeJ := .split 3 t_b0_p38_6 t_b0_p38_17

private theorem ok_b0_p38_18 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨37977, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨37977, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨37977, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_6 ok_b0_p38_17

private def t_b0_p38_19 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) .leafJointInward))) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 102371081333462497⟩), (false, ⟨false, 101463480590549430⟩), (false, ⟨false, 101350030497685296⟩), (false, ⟨false, 101321667974469262⟩), (true, ⟨false, 87129671319654423⟩), (true, ⟨false, 79868865376349887⟩), (true, ⟨false, 79641965190621620⟩), (true, ⟨false, 79585240144189553⟩), (true, ⟨false, 79556877620973519⟩)], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20399915], [0, 0, 0, 19264047], [0, 0, 0, 18128178], [0, 0, 0, 16992310], [0, 0, 0, 15856441]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) .leafJointInward))

private theorem ok_b0_p38_19 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_7 spec_b0_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_20 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩))) .leafJointInward))

private theorem ok_b0_p38_20 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_8 spec_b0_p38 4
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_21 : SlimCountTreeJ := .split 0 t_b0_p38_19 t_b0_p38_20

private theorem ok_b0_p38_21 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_21 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p38_7_eq pc_b0_p38_8_eq ok_b0_p38_19 ok_b0_p38_20

private def t_b0_p38_22 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11195706], [0, 0, 0, 9591708], [0, 0, 0, 7987710], [0, 0, 0, 6383712], [0, 0, 0, 4779714]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))

private theorem ok_b0_p38_22 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_7 spec_b0_p38 4
      { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_23 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 22043805], [0, 0, 0, 20429769], [0, 0, 0, 18815734], [0, 0, 0, 17201698], [0, 0, 0, 15587663]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 123832704318218422⟩), (false, ⟨false, 119410107735424907⟩), (false, ⟨false, 118857283162575717⟩), (false, ⟨false, 118822731626772642⟩), (true, ⟨false, 123832704318218422⟩), (true, ⟨false, 119410107735424907⟩), (true, ⟨false, 118857283162575717⟩), (true, ⟨false, 118822731626772642⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 7820298], [0, 0, 0, 7031386], [0, 0, 0, 6242474], [0, 0, 0, 5453562], [0, 0, 0, 4664650]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩) (.leaf ⟨⟨[(false, ⟨false, 123832704318218422⟩), (false, ⟨false, 119410107735424907⟩), (true, ⟨false, 123832704318218422⟩), (true, ⟨false, 119410107735424907⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 10984890], [0, 0, 0, 9882482], [0, 0, 0, 8780074], [0, 0, 0, 7677666], [0, 0, 0, 6575258]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 15575749], [0, 0, 0, 13363820], [0, 0, 0, 11151892], [0, 0, 0, 8939964], [0, 0, 0, 6728036]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward))

private theorem ok_b0_p38_23 :
    checkJointSubtreeFast sqN_b0_p38 pc_b0_p38_8 spec_b0_p38 4
      { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_24 : SlimCountTreeJ := .split 0 t_b0_p38_22 t_b0_p38_23

private theorem ok_b0_p38_24 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_24 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨76, 200⟩, pU := ⟨77, 200⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨77, 200⟩, pU := ⟨78, 200⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p38_7_eq pc_b0_p38_8_eq ok_b0_p38_22 ok_b0_p38_23

private def t_b0_p38_25 : SlimCountTreeJ := .split 3 t_b0_p38_21 t_b0_p38_24

private theorem ok_b0_p38_25 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_21 ok_b0_p38_24

private def t_b0_p38_26 : SlimCountTreeJ := .split 1 t_b0_p38_18 t_b0_p38_25

private theorem ok_b0_p38_26 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨37977, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_18 ok_b0_p38_25

private def t_b0_p38_27 : SlimCountTreeJ := .split 3 t_b0_p38_5 t_b0_p38_26

private theorem ok_b0_p38_27 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_5 ok_b0_p38_26

private def t_b0_p38_28 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_28 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_29 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward))

private theorem ok_b0_p38_29 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_30 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) .leafJointInward))

private theorem ok_b0_p38_30 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_31 : SlimCountTreeJ := .split 3 t_b0_p38_29 t_b0_p38_30

private theorem ok_b0_p38_31 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_29 ok_b0_p38_30

private def t_b0_p38_32 : SlimCountTreeJ := .split 3 t_b0_p38_28 t_b0_p38_31

private theorem ok_b0_p38_32 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_28 ok_b0_p38_31

private def t_b0_p38_33 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.split 3 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15974142], [0, 0, 0, 15583700], [0, 0, 0, 15193258], [0, 0, 0, 14802816], [0, 0, 0, 14412373]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 108705412674172069⟩), (false, ⟨false, 102405359229273707⟩), (false, ⟨false, 99255332506824526⟩), (false, ⟨false, 97680319145599935⟩), (false, ⟨false, 97286565805293787⟩), (false, ⟨false, 97237346637755518⟩), (false, ⟨false, 97212737053986384⟩), (true, ⟨false, 75600641338780346⟩), (true, ⟨false, 69300587893881983⟩), (true, ⟨false, 69202149558805446⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14681923], [0, 0, 0, 13901038], [0, 0, 0, 13120154], [0, 0, 0, 12339269], [0, 0, 0, 11558385]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11215951], [0, 0, 0, 9654182], [0, 0, 0, 8092413], [0, 0, 0, 6530644], [0, 0, 0, 4968875]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_b0_p38_33 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_34 : SlimCountTreeJ := .split 3 t_b0_p38_32 t_b0_p38_33

private theorem ok_b0_p38_34 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_32 ok_b0_p38_33

private def t_b0_p38_35 : SlimCountTreeJ := .split 1 t_b0_p38_27 t_b0_p38_34

private theorem ok_b0_p38_35 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨37977, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_27 ok_b0_p38_34

private def t_b0_p38_36 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 121305496301112129⟩), (false, ⟨false, 116251100621899123⟩), (false, ⟨false, 114987501702095871⟩), (false, ⟨false, 114908526769608167⟩), (false, ⟨false, 114869039303364315⟩), (true, ⟨false, 121305496301112129⟩), (true, ⟨false, 116251100621899123⟩), (true, ⟨false, 114987501702095871⟩), (true, ⟨false, 114908526769608167⟩), (true, ⟨false, 114869039303364315⟩)], [], .fast⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4271713], [0, 0, 0, 5555173], [0, 0, 0, 7542312], [0, 0, 0, 9529452], [0, 0, 0, 11516591]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 6023789], [0, 0, 0, 7750637], [0, 0, 0, 10549403], [0, 0, 0, 13348170], [0, 0, 0, 16146936]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p38_36 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨37977, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_36 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_37 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4441011], [0, 0, 0, 5742526], [0, 0, 0, 7729665], [0, 0, 0, 9716804], [0, 0, 0, 11703943]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 6769493], [0, 0, 0, 6991002], [0, 0, 0, 8398191], [0, 0, 0, 9805380], [0, 0, 0, 11212569]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) .leafJointInward)) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4417910], [0, 0, 0, 5658670], [0, 0, 0, 7634786], [0, 0, 0, 9610901], [0, 0, 0, 11587017]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩))) .leafJointInward))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_b0_p38_37 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_38 : SlimCountTreeJ := .split 1 t_b0_p38_36 t_b0_p38_37

private theorem ok_b0_p38_38 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨37977, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_36 ok_b0_p38_37

private def t_b0_p38_39 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p38_39 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_39 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_40 : SlimCountTreeJ := .split 3 t_b0_p38_38 t_b0_p38_39

private theorem ok_b0_p38_40 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_40 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_38 ok_b0_p38_39

private def t_b0_p38_41 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 3 (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2035252], [0, 0, 0, 2470093], [0, 0, 0, 3279510], [0, 0, 0, 4088927], [0, 0, 0, 4898344]⟩) (.active ⟨[0, 0, 0, 1286559], [0, 0, 0, 851717], [0, 0, 0, 42300], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩)) .leafJointInward) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward))

private theorem ok_b0_p38_41 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_41 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_42 : SlimCountTreeJ := .split 1 t_b0_p38_40 t_b0_p38_41

private theorem ok_b0_p38_42 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨37977, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_42 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_40 ok_b0_p38_41

private def t_b0_p38_43 : SlimCountTreeJ := .split 3 t_b0_p38_35 t_b0_p38_42

private theorem ok_b0_p38_43 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨37977, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨37977, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨37977, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_35 ok_b0_p38_42

private def t_b0_p38_44 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p38_44 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 200000⟩, lamU := ⟨75954, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_45 : SlimCountTreeJ := .split 1 t_b0_p38_43 t_b0_p38_44

private theorem ok_b0_p38_45 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 4
      spec_b0_p38.rootBoxShift t_b0_p38_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨37977, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 200000⟩, lamU := ⟨75954, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_43 ok_b0_p38_44

private def t_b0_p38_46 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 123832704318218422⟩), (false, ⟨false, 121621406026821664⟩), (false, ⟨false, 121483199883609366⟩), (false, ⟨false, 121414096812003217⟩), (true, ⟨false, 123832704318218422⟩), (true, ⟨false, 121621406026821664⟩), (true, ⟨false, 121483199883609366⟩), (true, ⟨false, 121414096812003217⟩)], [], .fast⟩, [], [6], 5, true⟩)))))

private theorem ok_b0_p38_46 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_46 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_47 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩)) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 121305496301112129⟩), (false, ⟨false, 118778298461505626⟩), (false, ⟨false, 117514699541702374⟩), (false, ⟨false, 116882900081800748⟩), (false, ⟨false, 116567000351849935⟩), (false, ⟨false, 116409050486874529⟩), (true, ⟨false, 121305496301112129⟩), (true, ⟨false, 118778298461505626⟩), (true, ⟨false, 117514699541702374⟩), (true, ⟨false, 116882900081800748⟩), (true, ⟨false, 116567000351849935⟩), (true, ⟨false, 116409050486874529⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 19462935], [0, 0, 0, 16655347], [0, 0, 0, 13847759], [0, 0, 0, 11040171], [0, 0, 0, 8232583]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 18876314], [0, 0, 0, 16068726], [0, 0, 0, 13261138], [0, 0, 0, 10453550], [0, 0, 0, 7645962]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p38_47 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨37977, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_47 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_48 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 123832704318218422⟩), (false, ⟨false, 119410107735424907⟩), (false, ⟨false, 118304458589726528⟩), (false, ⟨false, 118235355518120379⟩), (false, ⟨false, 118200803982317304⟩), (true, ⟨false, 123832704318218422⟩), (true, ⟨false, 119410107735424907⟩), (true, ⟨false, 118304458589726528⟩), (true, ⟨false, 118235355518120379⟩), (true, ⟨false, 118200803982317304⟩)], [], .fast⟩, [], [8], 4, true⟩)))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) .leafJointInward)))

private theorem ok_b0_p38_48 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_48 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_49 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13685689], [0, 0, 0, 11694788], [0, 0, 0, 9703887], [0, 0, 0, 7712985], [0, 0, 0, 5722084]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13537006], [0, 0, 0, 11554661], [0, 0, 0, 9572317], [0, 0, 0, 7589972], [0, 0, 0, 5607628]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13745791], [0, 0, 0, 11763446], [0, 0, 0, 9781102], [0, 0, 0, 7798757], [0, 0, 0, 5816413]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_b0_p38_49 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_49 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_50 : SlimCountTreeJ := .split 3 t_b0_p38_48 t_b0_p38_49

private theorem ok_b0_p38_50 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_48 ok_b0_p38_49

private def t_b0_p38_51 : SlimCountTreeJ := .split 1 t_b0_p38_47 t_b0_p38_50

private theorem ok_b0_p38_51 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨37977, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 800000⟩, lamU := ⟨75954, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_47 ok_b0_p38_50

private def t_b0_p38_52 : SlimCountTreeJ := .split 3 t_b0_p38_46 t_b0_p38_51

private theorem ok_b0_p38_52 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_46 ok_b0_p38_51

private def t_b0_p38_53 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_b0_p38_53 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_53 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_54 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 22165721], [0, 0, 0, 20183377], [0, 0, 0, 18201032], [0, 0, 0, 16218688], [0, 0, 0, 14236343]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) .leafJointInward) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14303222], [0, 0, 0, 12320878], [0, 0, 0, 10338533], [0, 0, 0, 8356188], [0, 0, 0, 6373844]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward))) .leafJointInward)

private theorem ok_b0_p38_54 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_55 : SlimCountTreeJ := .split 3 t_b0_p38_53 t_b0_p38_54

private theorem ok_b0_p38_55 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_55 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_53 ok_b0_p38_54

private def t_b0_p38_56 : SlimCountTreeJ := .split 1 t_b0_p38_52 t_b0_p38_55

private theorem ok_b0_p38_56 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨37977, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨37977, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 400000⟩, lamU := ⟨75954, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_52 ok_b0_p38_55

private def t_b0_p38_57 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2490638], [0, 0, 0, 2212178], [0, 0, 0, 2922236], [0, 0, 0, 3632295], [0, 0, 0, 4342353]⟩) (.active ⟨[0, 0, 0, 791791], [0, 0, 0, 1070251], [0, 0, 0, 360193], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_b0_p38_57 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨37977, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_57 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_58 : SlimCountTreeJ := .split 3 t_b0_p38_56 t_b0_p38_57

private theorem ok_b0_p38_58 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨37977, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_58 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨37977, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨37977, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_56 ok_b0_p38_57

private def t_b0_p38_59 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p38_59 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 200000⟩, lamU := ⟨75954, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ } t_b0_p38_59 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_60 : SlimCountTreeJ := .split 1 t_b0_p38_58 t_b0_p38_59

private theorem ok_b0_p38_60 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 5
      spec_b0_p38.rootBoxShift t_b0_p38_60 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨37977, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨37977, 200000⟩, lamU := ⟨75954, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2192, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_58 ok_b0_p38_59

private def t_b0_p38_61 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_b0_p38_61 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 6
      spec_b0_p38.rootBoxShift t_b0_p38_61 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_62 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_62 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 7
      spec_b0_p38.rootBoxShift t_b0_p38_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_63 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_63 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 8
      spec_b0_p38.rootBoxShift t_b0_p38_63 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_64 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_64 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 9
      spec_b0_p38.rootBoxShift t_b0_p38_64 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_65 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_65 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 10
      spec_b0_p38.rootBoxShift t_b0_p38_65 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_66 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_66 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 11
      spec_b0_p38.rootBoxShift t_b0_p38_66 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_67 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p38_67 :
    checkJointSubtreeFast sqN_b0_p38 rc0_b0_p38 spec_b0_p38 12
      spec_b0_p38.rootBoxShift t_b0_p38_67 = true := by
  prawitz_kernel_rfl

private def roots_b0_p38 : List SlimCountTreeJ :=
  [t_b0_p38_1, t_b0_p38_2, t_b0_p38_3, t_b0_p38_4, t_b0_p38_45, t_b0_p38_60, t_b0_p38_61, t_b0_p38_62, t_b0_p38_63, t_b0_p38_64, t_b0_p38_65, t_b0_p38_66, t_b0_p38_67]

private theorem roots_b0_p38_ok :
    checkJointCountForestFast spec_b0_p38 roots_b0_p38 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p38_eq rc0_b0_p38_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p38_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p38_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p38_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p38_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p38_45
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p38_60
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p38_61
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p38_62
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p38_63
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p38_64
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p38_65
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p38_66
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p38_67
    (by decide))))))))))))))

theorem b0_p38_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p38 P H) :
    Real.sqrt (spec_b0_p38.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p38.n H - gaussianCDF (H / Real.sqrt (spec_b0_p38.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p38_ok

end BerryEsseen.Data.Finite12To14.N12

end
