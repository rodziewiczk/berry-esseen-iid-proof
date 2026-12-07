module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p37 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨37, 100⟩, pU := ⟨38, 100⟩,
    lamMax := ⟨46249, 125000⟩, d0 := ⟨4203, 31250⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨3, 2⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨7703, 20000⟩, outer1 := ⟨487553, 1000000⟩,
    hMinus := ⟨862809, 500000⟩, hPlus := ⟨1606577, 1000000⟩,
    dCap := ⟨279569, 250000⟩,
    bCharge := ⟨34367, 1000000⟩, gCharge := ⟨8059037, 1000000⟩, hCharge := ⟨366193, 125000⟩,
    gapA := ⟨9639, 20000⟩, gapB := ⟨962957, 1000000⟩,
    quads := [
    { a := ⟨false, 417207, 500000⟩, fPlus := ⟨false, 22079, 62500⟩, fMinus := ⟨false, 724251, 1000000⟩, qBudget := ⟨110557, 250000⟩ },
    { a := ⟨false, 858441, 1000000⟩, fPlus := ⟨false, 22079, 62500⟩, fMinus := ⟨false, 724251, 1000000⟩, qBudget := ⟨236507, 500000⟩ },
    { a := ⟨false, 52171, 62500⟩, fPlus := ⟨false, 176581, 500000⟩, fMinus := ⟨false, 181133, 250000⟩, qBudget := ⟨221243, 500000⟩ },
    { a := ⟨false, 858777, 1000000⟩, fPlus := ⟨false, 176581, 500000⟩, fMinus := ⟨false, 181133, 250000⟩, qBudget := ⟨236639, 500000⟩ },
    { a := ⟨false, 29203, 40000⟩, fPlus := ⟨false, 13973, 40000⟩, fMinus := ⟨false, 147023, 200000⟩, qBudget := ⟨452221, 1000000⟩ },
    { a := ⟨false, 751873, 1000000⟩, fPlus := ⟨false, 13973, 40000⟩, fMinus := ⟨false, 147023, 200000⟩, qBudget := ⟨120811, 250000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 38173, 250000⟩, ⟨false, 253257, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p37 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_b0_p37_eq :
    sqN_b0_p37 = sqrtCheckedF (DInterval.ofNat spec_b0_p37.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p37 : ProbSlabCache :=
  { n := 12, pL := ⟨37, 100⟩, pU := ⟨38, 100⟩,
    massTbl := [(⟨false, 3719632329966847⟩, ⟨false, 4506987289461336⟩), (⟨false, 27357295846207776⟩, ⟨false, 31763529468584664⟩), (⟨false, 92220561804151968⟩, ⟨false, 102601242013602816⟩), (⟨false, 188407599384826580⟩, ⟨false, 200859574312344200⟩), (⟨false, 259820157216171915⟩, ⟨false, 265421580341312340⟩), (⟨false, 249412024701676584⟩, ⟨false, 254791379979730440⟩), (⟨false, 170893424332629768⟩, ⟨false, 182189535146797332⟩), (⟨false, 86027982317106192⟩, ⟨false, 95712474685413960⟩), (⟨false, 31577731604493030⟩, ⟨false, 36664052802880635⟩), (⟨false, 8242511953201020⟩, ⟨false, 9987340548454940⟩), (⟨false, 1452252106040142⟩, ⟨false, 1836381971812740⟩), (⟨false, 155074539461712⟩, ⟨false, 204640806243072⟩), (⟨false, 7589626931327⟩, ⟨false, 10452084189834⟩)],
    cumHiTbl := [⟨false, 4506987289461336⟩, ⟨false, 36270516758046000⟩, ⟨false, 138871758771648816⟩, ⟨false, 339731333083993016⟩, ⟨false, 605152913425305356⟩, ⟨false, 854564938126982732⟩, ⟨false, 1025458362459613424⟩, ⟨false, 1111486344776720408⟩, ⟨false, 1143064076381213933⟩, ⟨false, 1151306588334415173⟩, ⟨false, 1152758840440455447⟩, ⟨false, 1152913914979917183⟩, ⟨false, 1152921504606848511⟩],
    cdfMidTbl := [⟨⟨false, 4095999999999999⟩, ⟨false, 4096000000000001⟩⟩, ⟨⟨false, 33587199999999987⟩, ⟨false, 33587200000000013⟩⟩, ⟨⟨false, 130908159999999921⟩, ⟨false, 130908160000000079⟩⟩, ⟨⟨false, 325550079999999701⟩, ⟨false, 325550080000000299⟩⟩, ⟨⟨false, 588316671999999206⟩, ⟨false, 588316672000000794⟩⟩, ⟨⟨false, 840572600319998414⟩, ⟨false, 840572600320001586⟩⟩, ⟨⟨false, 1017151750143997490⟩, ⟨false, 1017151750144002510⟩⟩, ⟨⟨false, 1107963884339196698⟩, ⟨false, 1107963884339203302⟩⟩, ⟨⟨false, 1142018434662396203⟩, ⟨false, 1142018434662403797⟩⟩, ⟨⟨false, 1151099648081915983⟩, ⟨false, 1151099648081924017⟩⟩, ⟨⟨false, 1152734266497429517⟩, ⟨false, 1152734266497437683⟩⟩, ⟨⟨false, 1152912588506394625⟩, ⟨false, 1152912588506402815⟩⟩, ⟨⟨false, 1152921504606842880⟩, ⟨false, 1152921504606851072⟩⟩] }

private theorem rc0_b0_p37_eq :
    rc0_b0_p37 = buildProbSlabCache spec_b0_p37.n
      spec_b0_p37.rootBoxShift.pL spec_b0_p37.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p37_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_1 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 0
      spec_b0_p37.rootBoxShift t_b0_p37_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_2 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 1
      spec_b0_p37.rootBoxShift t_b0_p37_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_3 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 2
      spec_b0_p37.rootBoxShift t_b0_p37_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_4 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 3
      spec_b0_p37.rootBoxShift t_b0_p37_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_5 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩)))))

private theorem ok_b0_p37_5 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_6 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_b0_p37_6 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨46249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_6 = true := by
  prawitz_kernel_rfl

private def pc_b0_p37_7 : ProbSlabCache :=
  { n := 12, pL := ⟨74, 200⟩, pU := ⟨75, 200⟩,
    massTbl := [(⟨false, 4096000000000000⟩, ⟨false, 4506987289461336⟩), (⟨false, 29491200000000000⟩, ⟨false, 31763529468584664⟩), (⟨false, 97320960000000000⟩, ⟨false, 102601242013602816⟩), (⟨false, 194641920000000000⟩, ⟨false, 200859574312344200⟩), (⟨false, 262766592000000000⟩, ⟨false, 265421580341312340⟩), (⟨false, 249412024701676584⟩, ⟨false, 252255928320000000⟩), (⟨false, 170893424332629768⟩, ⟨false, 176579149824000000⟩), (⟨false, 86027982317106192⟩, ⟨false, 90812134195200000⟩), (⟨false, 31577731604493030⟩, ⟨false, 34054550323200000⟩), (⟨false, 8242511953201020⟩, ⟨false, 9081213419520000⟩), (⟨false, 1452252106040142⟩, ⟨false, 1634618415513600⟩), (⟨false, 155074539461712⟩, ⟨false, 178322008965120⟩), (⟨false, 7589626931327⟩, ⟨false, 8916100448256⟩)],
    cumHiTbl := [⟨false, 4506987289461336⟩, ⟨false, 36270516758046000⟩, ⟨false, 138871758771648816⟩, ⟨false, 339731333083993016⟩, ⟨false, 605152913425305356⟩, ⟨false, 854564938126982732⟩, ⟨false, 1025458362459613424⟩, ⟨false, 1111486344776720408⟩, ⟨false, 1143064076381213933⟩, ⟨false, 1151306588334415173⟩, ⟨false, 1152758840440455447⟩, ⟨false, 1152913914979917183⟩, ⟨false, 1152921504606848511⟩],
    cdfMidTbl := [⟨⟨false, 4296991570062564⟩, ⟨false, 4296991570062565⟩⟩, ⟨⟨false, 34906636698635724⟩, ⟨false, 34906636698635749⟩⟩, ⟨⟨false, 134845298781765990⟩, ⟨false, 134845298781766081⟩⟩, ⟨⟨false, 332599092279593370⟩, ⟨false, 332599092279593901⟩⟩, ⟨⟨false, 596730404112847125⟩, ⟨false, 596730404112848151⟩⟩, ⟨⟨false, 847602534555267909⟩, ⟨false, 847602534555269727⟩⟩, ⟨⟨false, 1021347310153836237⟩, ⟨false, 1021347310153838979⟩⟩, ⟨⟨false, 1109752449246107205⟩, ⟨false, 1109752449246110739⟩⟩, ⟨⟨false, 1142552164696177785⟩, ⟨false, 1142552164696181814⟩⟩, ⟨⟨false, 1151205830215541045⟩, ⟨false, 1151205830215545514⟩⟩, ⟨⟨false, 1152746941166598965⟩, ⟨false, 1152746941166603500⟩⟩, ⟨⟨false, 1152913276213109369⟩, ⟨false, 1152913276213113928⟩⟩, ⟨⟨false, 1152921504606844446⟩, ⟨false, 1152921504606849006⟩⟩] }

private theorem pc_b0_p37_7_eq :
    pc_b0_p37_7 = buildProbSlabCache spec_b0_p37.n ⟨74, 200⟩ ⟨75, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p37_8 : ProbSlabCache :=
  { n := 12, pL := ⟨75, 200⟩, pU := ⟨76, 200⟩,
    massTbl := [(⟨false, 3719632329966847⟩, ⟨false, 4096000000000000⟩), (⟨false, 27357295846207776⟩, ⟨false, 29491200000000000⟩), (⟨false, 92220561804151968⟩, ⟨false, 97320960000000000⟩), (⟨false, 188407599384826580⟩, ⟨false, 194641920000000000⟩), (⟨false, 259820157216171915⟩, ⟨false, 262766592000000000⟩), (⟨false, 252255928320000000⟩, ⟨false, 254791379979730440⟩), (⟨false, 176579149824000000⟩, ⟨false, 182189535146797332⟩), (⟨false, 90812134195200000⟩, ⟨false, 95712474685413960⟩), (⟨false, 34054550323200000⟩, ⟨false, 36664052802880635⟩), (⟨false, 9081213419520000⟩, ⟨false, 9987340548454940⟩), (⟨false, 1634618415513600⟩, ⟨false, 1836381971812740⟩), (⟨false, 178322008965120⟩, ⟨false, 204640806243072⟩), (⟨false, 8916100448256⟩, ⟨false, 10452084189834⟩)],
    cumHiTbl := [⟨false, 4096000000000000⟩, ⟨false, 33587200000000000⟩, ⟨false, 130908160000000000⟩, ⟨false, 325550080000000000⟩, ⟨false, 588316672000000000⟩, ⟨false, 840572600320000000⟩, ⟨false, 1017151750144000000⟩, ⟨false, 1107963884339200000⟩, ⟨false, 1142018434662400000⟩, ⟨false, 1151099648081920000⟩, ⟨false, 1152734266497433600⟩, ⟨false, 1152912588506398720⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 3903660220058680⟩, ⟨false, 3903660220058681⟩⟩, ⟨⟨false, 32311018929883288⟩, ⟨false, 32311018929883301⟩⟩, ⟨⟨false, 127059257518274170⟩, ⟨false, 127059257518274249⟩⟩, ⟨⟨false, 318585148105249070⟩, ⟨false, 318585148105249369⟩⟩, ⟨⟨false, 579914149418199575⟩, ⟨false, 579914149418200369⟩⟩, ⟨⟨false, 833476746676065911⟩, ⟨false, 833476746676068289⟩⟩, ⟨⟨false, 1012871435632936991⟩, ⟨false, 1012871435632940293⟩⟩, ⟨⟨false, 1106119621631172743⟩, ⟨false, 1106119621631176837⟩⟩, ⟨⟨false, 1141462182087331028⟩, ⟨false, 1141462182087335617⟩⟩, ⟨⟨false, 1150987798560119708⟩, ⟨false, 1150987798560124737⟩⟩, ⟨⟨false, 1152720772159386068⟩, ⟨false, 1152720772159391163⟩⟩, ⟨⟨false, 1152911848474456688⟩, ⟨false, 1152911848474461807⟩⟩, ⟨⟨false, 1152921504606844795⟩, ⟨false, 1152921504606849915⟩⟩] }

private theorem pc_b0_p37_8_eq :
    pc_b0_p37_8 = buildProbSlabCache spec_b0_p37.n ⟨75, 200⟩ ⟨76, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p37_9 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 0 .leafJointInward (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 10284136], [0, 0, 0, 9846534], [0, 0, 0, 9408933], [0, 0, 0, 8971331], [0, 0, 0, 8533730]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩))) .leafJointInward) (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 10277545], [0, 0, 0, 9842549], [0, 0, 0, 9407554], [0, 0, 0, 8972558], [0, 0, 0, 8537563]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))))) (.slim (.leaf ⟨⟨[(false, ⟨false, 112663201199804935⟩), (false, ⟨false, 112076413693555950⟩), (false, ⟨false, 111929716816993704⟩), (false, ⟨false, 111893042597853142⟩), (true, ⟨false, 112663201199804935⟩), (true, ⟨false, 112076413693555950⟩), (true, ⟨false, 111929716816993704⟩), (true, ⟨false, 111893042597853142⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 16658928], [0, 0, 0, 14916036], [0, 0, 0, 13173145], [0, 0, 0, 11430253], [0, 0, 0, 9687361]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))))) .leafJointInward)

private theorem ok_b0_p37_9 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_7 spec_b0_p37 4
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨46249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_10 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))

private theorem ok_b0_p37_10 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_8 spec_b0_p37 4
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨46249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_10 = true := by
  prawitz_kernel_rfl

private def pc_b0_p37_11 : ProbSlabCache :=
  { n := 12, pL := ⟨150, 400⟩, pU := ⟨151, 400⟩,
    massTbl := [(⟨false, 3903660220058680⟩, ⟨false, 4096000000000000⟩), (⟨false, 28407358709824608⟩, ⟨false, 29491200000000000⟩), (⟨false, 94748238588390882⟩, ⟨false, 97320960000000000⟩), (⟨false, 191525890586974900⟩, ⟨false, 194641920000000000⟩), (⟨false, 261329001312950505⟩, ⟨false, 262766592000000000⟩), (⟨false, 252255928320000000⟩, ⟨false, 253562597257867920⟩), (⟨false, 176579149824000000⟩, ⟨false, 179394688956872004⟩), (⟨false, 90812134195200000⟩, ⟨false, 93248185998236544⟩), (⟨false, 34054550323200000⟩, ⟨false, 35342560456158780⟩), (⟨false, 9081213419520000⟩, ⟨false, 9525616472789120⟩), (⟨false, 1634618415513600⟩, ⟨false, 1732973599266426⟩), (⟨false, 178322008965120⟩, ⟨false, 191076315070644⟩), (⟨false, 8916100448256⟩, ⟨false, 9656132388108⟩)],
    cumHiTbl := [⟨false, 4096000000000000⟩, ⟨false, 33587200000000000⟩, ⟨false, 130908160000000000⟩, ⟨false, 325550080000000000⟩, ⟨false, 588316672000000000⟩, ⟨false, 840572600320000000⟩, ⟨false, 1017151750144000000⟩, ⟨false, 1107963884339200000⟩, ⟨false, 1142018434662400000⟩, ⟨false, 1151099648081920000⟩, ⟨false, 1152734266497433600⟩, ⟨false, 1152912588506398720⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 3998770167376752⟩, ⟨false, 3998770167376754⟩⟩, ⟨⟨false, 32943775867907460⟩, ⟨false, 32943775867907486⟩⟩, ⟨⟨false, 128972747686000818⟩, ⟨false, 128972747686000910⟩⟩, ⟨⟨false, 322057053078426298⟩, ⟨false, 322057053078426610⟩⟩, ⟨⟨false, 584113858342995448⟩, ⟨false, 584113858342996750⟩⟩, ⟨⟨false, 837032811079301128⟩, ⟨false, 837032811079303222⟩⟩, ⟨⟨false, 1015022200997602936⟩, ⟨false, 1015022200997605954⟩⟩, ⟨⟨false, 1107048779352155800⟩, ⟨false, 1107048779352159610⟩⟩, ⟨⟨false, 1141743168235823500⟩, ⟨false, 1141743168235827805⟩⟩, ⟨⟨false, 1151044447286354660⟩, ⟨false, 1151044447286359185⟩⟩, ⟨⟨false, 1152727624637583044⟩, ⟨false, 1152727624637587635⟩⟩, ⟨⟨false, 1152912225250707368⟩, ⟨false, 1152912225250711983⟩⟩, ⟨⟨false, 1152921504606844713⟩, ⟨false, 1152921504606849329⟩⟩] }

private theorem pc_b0_p37_11_eq :
    pc_b0_p37_11 = buildProbSlabCache spec_b0_p37.n ⟨150, 400⟩ ⟨151, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p37_12 : ProbSlabCache :=
  { n := 12, pL := ⟨151, 400⟩, pU := ⟨152, 400⟩,
    massTbl := [(⟨false, 3719632329966847⟩, ⟨false, 3903660220058681⟩), (⟨false, 27357295846207776⟩, ⟨false, 28407358709824620⟩), (⟨false, 92220561804151968⟩, ⟨false, 94748238588390948⟩), (⟨false, 188407599384826580⟩, ⟨false, 191525890586975120⟩), (⟨false, 259820157216171915⟩, ⟨false, 261329001312951000⟩), (⟨false, 253562597257866336⟩, ⟨false, 254791379979730440⟩), (⟨false, 179394688956871080⟩, ⟨false, 182189535146797332⟩), (⟨false, 93248185998235752⟩, ⟨false, 95712474685413960⟩), (⟨false, 35342560456158285⟩, ⟨false, 36664052802880635⟩), (⟨false, 9525616472788680⟩, ⟨false, 9987340548454940⟩), (⟨false, 1732973599266360⟩, ⟨false, 1836381971812740⟩), (⟨false, 191076315070620⟩, ⟨false, 204640806243072⟩), (⟨false, 9656132388107⟩, ⟨false, 10452084189834⟩)],
    cumHiTbl := [⟨false, 3903660220058681⟩, ⟨false, 32311018929883301⟩, ⟨false, 127059257518274249⟩, ⟨false, 318585148105249369⟩, ⟨false, 579914149418200369⟩, ⟨false, 833476746676068289⟩, ⟨false, 1012871435632940293⟩, ⟨false, 1106119621631176837⟩, ⟨false, 1141462182087335617⟩, ⟨false, 1150987798560124737⟩, ⟨false, 1152720772159391163⟩, ⟨false, 1152911848474461807⟩, ⟨false, 1152921504606849915⟩],
    cdfMidTbl := [⟨⟨false, 3810628056696001⟩, ⟨false, 3810628056696002⟩⟩, ⟨⟨false, 31688784221981029⟩, ⟨false, 31688784221981042⟩⟩, ⟨⟨false, 125167551323485033⟩, ⟨false, 125167551323485112⟩⟩, ⟨⟨false, 315134462334589733⟩, ⟨false, 315134462334590032⟩⟩, ⟨⟨false, 575717845799017658⟩, ⟨false, 575717845799018452⟩⟩, ⟨⟨false, 829904615021461034⟩, ⟨false, 829904615021462620⟩⟩, ⟨⟨false, 1010699429750100530⟩, ⟨false, 1010699429750103040⟩⟩, ⟨⟨false, 1105176283207032410⟩, ⟨false, 1105176283207035712⟩⟩, ⟨⟨false, 1141175386071029375⟩, ⟨false, 1141175386071033172⟩⟩, ⟨⟨false, 1150929670146854015⟩, ⟨false, 1150929670146858252⟩⟩, ⟨⟨false, 1152713703190098401⟩, ⟨false, 1152713703190102704⟩⟩, ⟨⟨false, 1152911457721689041⟩, ⟨false, 1152911457721693368⟩⟩, ⟨⟨false, 1152921504606845306⟩, ⟨false, 1152921504606849634⟩⟩] }

private theorem pc_b0_p37_12_eq :
    pc_b0_p37_12 = buildProbSlabCache spec_b0_p37.n ⟨151, 400⟩ ⟨152, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p37_13 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 10269788], [0, 0, 0, 9837411], [0, 0, 0, 9405034], [0, 0, 0, 8972657], [0, 0, 0, 8540280]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 10260875], [0, 0, 0, 9831129], [0, 0, 0, 9401383], [0, 0, 0, 8971637], [0, 0, 0, 8541891]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 131440401399772424⟩), (false, ⟨false, 122051801299788679⟩), (false, ⟨false, 117357501249796807⟩), (false, ⟨false, 115010351224800871⟩), (false, ⟨false, 113836776212302903⟩), (false, ⟨false, 113249988706053919⟩), (false, ⟨false, 112956594952929427⟩), (false, ⟨false, 112809898076367181⟩), (false, ⟨false, 112736549638086058⟩), (false, ⟨false, 112699875418945496⟩), (true, ⟨false, 131440401399772424⟩), (true, ⟨false, 122051801299788679⟩), (true, ⟨false, 117357501249796807⟩), (true, ⟨false, 115010351224800871⟩), (true, ⟨false, 113836776212302903⟩), (true, ⟨false, 113249988706053919⟩), (true, ⟨false, 112956594952929427⟩), (true, ⟨false, 112809898076367181⟩), (true, ⟨false, 112736549638086058⟩), (true, ⟨false, 112699875418945496⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 16545844], [0, 0, 0, 14824005], [0, 0, 0, 13102166], [0, 0, 0, 11380327], [0, 0, 0, 9658488]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p37_13 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_11 spec_b0_p37 4
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨46249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_14 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11959229], [0, 0, 0, 11105023], [0, 0, 0, 10250817], [0, 0, 0, 9396611], [0, 0, 0, 8542404]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 11937421], [0, 0, 0, 11088522], [0, 0, 0, 10239624], [0, 0, 0, 9390726], [0, 0, 0, 8541828]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15561571], [0, 0, 0, 13860973], [0, 0, 0, 12160375], [0, 0, 0, 10459777], [0, 0, 0, 8759179]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)))

private theorem ok_b0_p37_14 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_12 spec_b0_p37 4
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨46249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_15 : SlimCountTreeJ := .split 0 t_b0_p37_13 t_b0_p37_14

private theorem ok_b0_p37_15 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_8 spec_b0_p37 4
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨46249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_15 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨46249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨46249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p37_11_eq pc_b0_p37_12_eq ok_b0_p37_13 ok_b0_p37_14

private def t_b0_p37_16 : SlimCountTreeJ := .split 3 t_b0_p37_10 t_b0_p37_15

private theorem ok_b0_p37_16 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_8 spec_b0_p37 4
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨46249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨46249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨46249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_10 ok_b0_p37_15

private def t_b0_p37_17 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 127200388451392669⟩), (false, ⟨false, 118114646419150335⟩), (false, ⟨false, 113571775403029168⟩), (false, ⟨false, 113500793043402274⟩), (true, ⟨false, 127200388451392669⟩), (true, ⟨false, 118114646419150335⟩), (true, ⟨false, 113571775403029168⟩), (true, ⟨false, 113500793043402274⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 23473989], [0, 0, 0, 21752150], [0, 0, 0, 20030311], [0, 0, 0, 18308472], [0, 0, 0, 16586633]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 22888016], [0, 0, 0, 21166177], [0, 0, 0, 19444338], [0, 0, 0, 17722499], [0, 0, 0, 16000660]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 127200388451392669⟩), (false, ⟨false, 118114646419150335⟩), (false, ⟨false, 115843210911089751⟩), (false, ⟨false, 114707493157059459⟩), (false, ⟨false, 114423563718551886⟩), (false, ⟨false, 114281598999298099⟩), (false, ⟨false, 114246107819484652⟩), (true, ⟨false, 127200388451392669⟩), (true, ⟨false, 118114646419150335⟩), (true, ⟨false, 115843210911089751⟩), (true, ⟨false, 114707493157059459⟩), (true, ⟨false, 114423563718551886⟩), (true, ⟨false, 114281598999298099⟩), (true, ⟨false, 114246107819484652⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 23272021], [0, 0, 0, 21571424], [0, 0, 0, 19870826], [0, 0, 0, 18170228], [0, 0, 0, 16469630]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 22710792], [0, 0, 0, 21010194], [0, 0, 0, 19309596], [0, 0, 0, 17608998], [0, 0, 0, 15908400]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15825064], [0, 0, 0, 14103225], [0, 0, 0, 12381386], [0, 0, 0, 10659547], [0, 0, 0, 8937708]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 15735045], [0, 0, 0, 14034447], [0, 0, 0, 12333849], [0, 0, 0, 10633251], [0, 0, 0, 8932654]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)))))

private theorem ok_b0_p37_17 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_8 spec_b0_p37 4
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨46249, 2000000⟩, lamU := ⟨92498, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_18 : SlimCountTreeJ := .split 1 t_b0_p37_16 t_b0_p37_17

private theorem ok_b0_p37_18 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_8 spec_b0_p37 4
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨46249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨46249, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨46249, 2000000⟩, lamU := ⟨92498, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_16 ok_b0_p37_17

private def t_b0_p37_19 : SlimCountTreeJ := .split 0 t_b0_p37_9 t_b0_p37_18

private theorem ok_b0_p37_19 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨46249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_19 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨46249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨46249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p37_7_eq pc_b0_p37_8_eq ok_b0_p37_9 ok_b0_p37_18

private def t_b0_p37_20 : SlimCountTreeJ := .split 3 t_b0_p37_6 t_b0_p37_19

private theorem ok_b0_p37_20 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨46249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨46249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨46249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_6 ok_b0_p37_19

private def t_b0_p37_21 : SlimCountTreeJ :=
  (.split 0 .leafJointInward (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward))) .leafJointInward))

private theorem ok_b0_p37_21 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 1000000⟩, lamU := ⟨92498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_22 : SlimCountTreeJ :=
  (.split 0 .leafJointInward (.split 1 (.split 3 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward))) .leafJointInward))

private theorem ok_b0_p37_22 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 1000000⟩, lamU := ⟨92498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_23 : SlimCountTreeJ := .split 3 t_b0_p37_21 t_b0_p37_22

private theorem ok_b0_p37_23 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 1000000⟩, lamU := ⟨92498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 1000000⟩, lamU := ⟨92498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 1000000⟩, lamU := ⟨92498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_21 ok_b0_p37_22

private def t_b0_p37_24 : SlimCountTreeJ := .split 1 t_b0_p37_20 t_b0_p37_23

private theorem ok_b0_p37_24 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨46249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 1000000⟩, lamU := ⟨92498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_20 ok_b0_p37_23

private def t_b0_p37_25 : SlimCountTreeJ := .split 3 t_b0_p37_5 t_b0_p37_24

private theorem ok_b0_p37_25 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_5 ok_b0_p37_24

private def t_b0_p37_26 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p37_26 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 500000⟩, lamU := ⟨92498, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_27 : SlimCountTreeJ := .split 1 t_b0_p37_25 t_b0_p37_26

private theorem ok_b0_p37_27 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨46249, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 500000⟩, lamU := ⟨92498, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_25 ok_b0_p37_26

private def t_b0_p37_28 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.split 0 .leafJointInward (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward) (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4350608], [0, 0, 0, 5715138], [0, 0, 0, 7711090], [0, 0, 0, 9707041], [0, 0, 0, 11702992]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p37_28 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨46249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_29 : SlimCountTreeJ :=
  (.split 3 (.split 0 .leafJointInward (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 4518192], [0, 0, 0, 5896428], [0, 0, 0, 7892380], [0, 0, 0, 9888331], [0, 0, 0, 11884282]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_b0_p37_29 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 1000000⟩, lamU := ⟨92498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_30 : SlimCountTreeJ := .split 1 t_b0_p37_28 t_b0_p37_29

private theorem ok_b0_p37_30 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨46249, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 1000000⟩, lamU := ⟨92498, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_28 ok_b0_p37_29

private def t_b0_p37_31 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p37_31 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_32 : SlimCountTreeJ := .split 3 t_b0_p37_30 t_b0_p37_31

private theorem ok_b0_p37_32 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_30 ok_b0_p37_31

private def t_b0_p37_33 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p37_33 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 500000⟩, lamU := ⟨92498, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_34 : SlimCountTreeJ := .split 1 t_b0_p37_32 t_b0_p37_33

private theorem ok_b0_p37_34 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨46249, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 500000⟩, lamU := ⟨92498, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_32 ok_b0_p37_33

private def t_b0_p37_35 : SlimCountTreeJ := .split 3 t_b0_p37_27 t_b0_p37_34

private theorem ok_b0_p37_35 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨46249, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨46249, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨46249, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_27 ok_b0_p37_34

private def t_b0_p37_36 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p37_36 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 250000⟩, lamU := ⟨92498, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_36 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_37 : SlimCountTreeJ := .split 1 t_b0_p37_35 t_b0_p37_36

private theorem ok_b0_p37_37 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      spec_b0_p37.rootBoxShift t_b0_p37_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨46249, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 250000⟩, lamU := ⟨92498, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_35 ok_b0_p37_36

private def t_b0_p37_38 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p37_38 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_39 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 13139066], [0, 0, 0, 11137879], [0, 0, 0, 9136693], [0, 0, 0, 7135506], [0, 0, 0, 5134320]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))) (.split 3 (.split 0 .leafJointInward (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) .leafJointInward)) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[(false, ⟨false, 118620117450358575⟩), (false, ⟨false, 118553923188388508⟩), (true, ⟨false, 118620117450358575⟩), (true, ⟨false, 118553923188388508⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 7437154], [0, 0, 0, 6359117], [0, 0, 0, 5281080], [0, 0, 0, 4203043], [0, 0, 0, 3125006]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 289006]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p37_39 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_39 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_40 : SlimCountTreeJ := .split 3 t_b0_p37_38 t_b0_p37_39

private theorem ok_b0_p37_40 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_40 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_38 ok_b0_p37_39

private def t_b0_p37_41 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p37_41 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 500000⟩, lamU := ⟨92498, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_41 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_42 : SlimCountTreeJ := .split 1 t_b0_p37_40 t_b0_p37_41

private theorem ok_b0_p37_42 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨46249, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_42 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨46249, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 500000⟩, lamU := ⟨92498, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_40 ok_b0_p37_41

private def t_b0_p37_43 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_b0_p37_43 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨46249, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_44 : SlimCountTreeJ := .split 3 t_b0_p37_42 t_b0_p37_43

private theorem ok_b0_p37_44 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨46249, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨46249, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨46249, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_42 ok_b0_p37_43

private def t_b0_p37_45 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p37_45 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 250000⟩, lamU := ⟨92498, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ } t_b0_p37_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_46 : SlimCountTreeJ := .split 1 t_b0_p37_44 t_b0_p37_45

private theorem ok_b0_p37_46 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      spec_b0_p37.rootBoxShift t_b0_p37_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨46249, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨46249, 250000⟩, lamU := ⟨92498, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 31250⟩, a0U := ⟨4203, 31250⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_44 ok_b0_p37_45

private def t_b0_p37_47 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_47 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 6
      spec_b0_p37.rootBoxShift t_b0_p37_47 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_48 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_48 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 7
      spec_b0_p37.rootBoxShift t_b0_p37_48 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_49 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_49 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 8
      spec_b0_p37.rootBoxShift t_b0_p37_49 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_50 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_50 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 9
      spec_b0_p37.rootBoxShift t_b0_p37_50 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_51 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_51 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 10
      spec_b0_p37.rootBoxShift t_b0_p37_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_52 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_52 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 11
      spec_b0_p37.rootBoxShift t_b0_p37_52 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_53 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_53 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 12
      spec_b0_p37.rootBoxShift t_b0_p37_53 = true := by
  prawitz_kernel_rfl

private def roots_b0_p37 : List SlimCountTreeJ :=
  [t_b0_p37_1, t_b0_p37_2, t_b0_p37_3, t_b0_p37_4, t_b0_p37_37, t_b0_p37_46, t_b0_p37_47, t_b0_p37_48, t_b0_p37_49, t_b0_p37_50, t_b0_p37_51, t_b0_p37_52, t_b0_p37_53]

private theorem roots_b0_p37_ok :
    checkJointCountForestFast spec_b0_p37 roots_b0_p37 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p37_eq rc0_b0_p37_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p37_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p37_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p37_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p37_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p37_37
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p37_46
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p37_47
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p37_48
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p37_49
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p37_50
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p37_51
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p37_52
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p37_53
    (by decide))))))))))))))

theorem b0_p37_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p37 P H) :
    Real.sqrt (spec_b0_p37.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p37.n H - gaussianCDF (H / Real.sqrt (spec_b0_p37.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p37_ok

end BerryEsseen.Data.Finite12To14.N12

end
