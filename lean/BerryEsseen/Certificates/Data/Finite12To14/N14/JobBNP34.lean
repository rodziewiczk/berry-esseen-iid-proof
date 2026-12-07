module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p34 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨34, 100⟩, pU := ⟨35, 100⟩,
    lamMax := ⟨111023, 250000⟩, d0 := ⟨128477, 1000000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨3, 2⟩, rPos := ⟨12, 5⟩,
    outer0 := ⟨101191, 250000⟩, outer1 := ⟨270811, 500000⟩,
    hMinus := ⟨461763, 250000⟩, hPlus := ⟨867119, 500000⟩,
    dCap := ⟨1172829, 1000000⟩,
    bCharge := ⟨54311, 500000⟩, gCharge := ⟨8283289, 1000000⟩, hCharge := ⟨599091, 250000⟩,
    gapA := ⟨27961, 62500⟩, gapB := ⟨1048599, 1000000⟩,
    quads := [
    { a := ⟨false, 1011883, 1000000⟩, fPlus := ⟨false, 7551, 20000⟩, fMinus := ⟨false, 841841, 1000000⟩, qBudget := ⟨4729, 10000⟩ },
    { a := ⟨false, 65713, 62500⟩, fPlus := ⟨false, 7551, 20000⟩, fMinus := ⟨false, 841841, 1000000⟩, qBudget := ⟨129811, 250000⟩ },
    { a := ⟨false, 202459, 200000⟩, fPlus := ⟨false, 47177, 125000⟩, fMinus := ⟨false, 842197, 1000000⟩, qBudget := ⟨473167, 1000000⟩ },
    { a := ⟨false, 262961, 250000⟩, fPlus := ⟨false, 47177, 125000⟩, fMinus := ⟨false, 842197, 1000000⟩, qBudget := ⟨3247, 6250⟩ },
    { a := ⟨false, 468361, 500000⟩, fPlus := ⟨false, 374369, 1000000⟩, fMinus := ⟨false, 106287, 125000⟩, qBudget := ⟨119809, 250000⟩ },
    { a := ⟨false, 30433, 31250⟩, fPlus := ⟨false, 374369, 1000000⟩, fMinus := ⟨false, 106287, 125000⟩, qBudget := ⟨525799, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 199693, 1000000⟩, ⟨false, 307221, 1000000⟩)),
    useAlloc := false }

private def sqN_bn_p34 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_bn_p34_eq :
    sqN_bn_p34 = sqrtCheckedF (DInterval.ofNat spec_bn_p34.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p34 : ProbSlabCache :=
  { n := 14, pL := ⟨34, 100⟩, pU := ⟨35, 100⟩,
    massTbl := [(⟨false, 2770682316164485⟩, ⟨false, 3430953542332031⟩), (⟨false, 20886682075701498⟩, ⟨false, 24744452820455256⟩), (⟨false, 73103387264955229⟩, ⟨false, 82856425353342641⟩), (⟨false, 157453449493749500⟩, ⟨false, 170734452243251624⟩), (⟨false, 233152223288820836⟩, ⟨false, 241873807344606437⟩), (⟨false, 249203316658077782⟩, ⟨false, 251087009695656134⟩), (⟨false, 192566199235785375⟩, ⟨false, 202801046292645801⟩), (⟨false, 113372307775182456⟩, ⟨false, 124800643872398208⟩), (⟨false, 51103426610780544⟩, ⟨false, 58800303362956155⟩), (⟨false, 17550671765318692⟩, ⟨false, 21107801207216724⟩), (⟨false, 4520627575914450⟩, ⟨false, 5682869555789426⟩), (⟨false, 846839325515820⟩, ⟨false, 1112729703231692⟩), (⟨false, 109062640407266⟩, ⟨false, 149790536973532⟩), (⟨false, 8643659146500⟩, ⟨false, 12408683536270⟩), (⟨false, 318056721840⟩, ⟨false, 477257059088⟩)],
    cumHiTbl := [⟨false, 3430953542332031⟩, ⟨false, 28175406362787287⟩, ⟨false, 111031831716129928⟩, ⟨false, 281766283959381552⟩, ⟨false, 523640091303987989⟩, ⟨false, 772843407962067773⟩, ⟨false, 965409607197856151⟩, ⟨false, 1078781914973042039⟩, ⟨false, 1129885341583825586⟩, ⟨false, 1147436013349146280⟩, ⟨false, 1151956640925062732⟩, ⟨false, 1152803480250578916⟩, ⟨false, 1152912542890986364⟩, ⟨false, 1152921186550132878⟩, ⟨false, 1152921504606854720⟩],
    cdfMidTbl := [⟨⟨false, 3084451457020933⟩, ⟨false, 3084451457020934⟩⟩, ⟨⟨false, 25829337773679103⟩, ⟨false, 25829337773679132⟩⟩, ⟨⟨false, 103700189018115626⟩, ⟨false, 103700189018115746⟩⟩, ⟨⟨false, 267763967212500786⟩, ⟨false, 267763967212501270⟩⟩, ⟨⟨false, 505405966543681230⟩, ⟨false, 505405966543682715⟩⟩, ⟨⟨false, 755746393320039148⟩, ⟨false, 755746393320042635⟩⟩, ⟨⟨false, 953534440429602058⟩, ⟨false, 953534440429608548⟩⟩, ⟨⟨false, 1072595511317800354⟩, ⟨false, 1072595511317810276⟩⟩, ⟨⟨false, 1127468123187073552⟩, ⟨false, 1127468123187086477⟩⟩, ⟨⟨false, 1146736368576284370⟩, ⟨false, 1146736368576299297⟩⟩, ⟨⟨false, 1151810830148251157⟩, ⟨false, 1151810830148268086⟩⟩, ⟨⟨false, 1152782760331361953⟩, ⟨false, 1152782760331379610⟩⟩, ⟨⟨false, 1152910743504328784⟩, ⟨false, 1152910743504346623⟩⟩, ⟨⟨false, 1152921114424980232⟩, ⟨false, 1152921114424998099⟩⟩, ⟨⟨false, 1152921504606836802⟩, ⟨false, 1152921504606854670⟩⟩] }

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
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_4 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 3
      spec_bn_p34.rootBoxShift t_bn_p34_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_5 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨111023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_6 : SlimCountTreeJ :=
  (.split 3 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 0 .leafJointInward (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8742922], [0, 0, 0, 7864915], [0, 0, 0, 6986907], [0, 0, 0, 6108899], [0, 0, 0, 5230892]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12409444], [0, 0, 0, 11186773], [0, 0, 0, 9964103], [0, 0, 0, 8741432], [0, 0, 0, 7518762]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12539150], [0, 0, 0, 11312081], [0, 0, 0, 10085013], [0, 0, 0, 8857944], [0, 0, 0, 7630875]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))))

private theorem ok_bn_p34_6 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨111023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_7 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_8 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_8 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨128477, 2000000⟩ } t_bn_p34_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_9 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupled 10 ⟨[7643702, 0, 0], [7522795, 0, 0], [7401888, 0, 0], [7280981, 0, 0], [7160075, 0, 0]⟩)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupled 10 ⟨[7767972, 0, 0], [7647066, 0, 0], [7526159, 0, 0], [7405252, 0, 0], [7284345, 0, 0]⟩)⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p34_9 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 4000000⟩, a0U := ⟨128477, 4000000⟩ } t_bn_p34_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_10 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20169434], [0, 0, 0, 19860444], [0, 0, 0, 19551454], [0, 0, 0, 19242464], [0, 0, 0, 18933474]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupled 10 ⟨[7892243, 0, 0], [7771336, 0, 0], [7650429, 0, 0], [7529522, 0, 0], [7408615, 0, 0]⟩)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20487019], [0, 0, 0, 20178029], [0, 0, 0, 19869039], [0, 0, 0, 19560049], [0, 0, 0, 19251059]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupled 10 ⟨[0, 0, 3707440], [0, 0, 3651523], [0, 0, 3595607], [0, 0, 3539690], [0, 0, 3483774]⟩)⟩, [], [4], 1, true⟩))))))

private theorem ok_bn_p34_10 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨128477, 4000000⟩, a0U := ⟨256954, 4000000⟩ } t_bn_p34_10 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_11 : SlimCountTreeJ := .split 4 t_bn_p34_9 t_bn_p34_10

private theorem ok_bn_p34_11 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨128477, 2000000⟩ } t_bn_p34_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 4000000⟩, a0U := ⟨128477, 4000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨128477, 4000000⟩, a0U := ⟨256954, 4000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_9 ok_bn_p34_10

private def t_bn_p34_12 : SlimCountTreeJ := .split 3 t_bn_p34_8 t_bn_p34_11

private theorem ok_bn_p34_12 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨128477, 2000000⟩ } t_bn_p34_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨10, 32⟩, uShiftU := ⟨11, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨128477, 2000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨11, 32⟩, uShiftU := ⟨12, 32⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨128477, 2000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_8 ok_bn_p34_11

private def t_bn_p34_13 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 101824698795079905⟩), (false, ⟨false, 99512882869337097⟩), (false, ⟨false, 98356974906465693⟩), (false, ⟨false, 97779020925029991⟩), (false, ⟨false, 97490043934312140⟩), (false, ⟨false, 97345555438953214⟩), (false, ⟨false, 97273311191273751⟩), (false, ⟨false, 97237189067434020⟩), (false, ⟨false, 97232673801954053⟩), (true, ⟨false, 9247263702971231⟩), (true, ⟨false, 4623631851485615⟩), (true, ⟨false, 4334654860767764⟩), (true, ⟨false, 4262410613088301⟩), (true, ⟨false, 4244349551168435⟩)], [(false, ⟨false, 97230400736177761⟩), (true, ⟨false, 4243313333016294⟩)], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20804604], [0, 0, 0, 20495614], [0, 0, 0, 20186624], [0, 0, 0, 19877634], [0, 0, 0, 19568644]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))))

private theorem ok_bn_p34_13 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨128477, 2000000⟩, a0U := ⟨256954, 2000000⟩ } t_bn_p34_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_14 : SlimCountTreeJ := .split 4 t_bn_p34_12 t_bn_p34_13

private theorem ok_bn_p34_14 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 2000000⟩, a0U := ⟨128477, 2000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨128477, 2000000⟩, a0U := ⟨256954, 2000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_12 ok_bn_p34_13

private def t_bn_p34_15 : SlimCountTreeJ := .split 3 t_bn_p34_7 t_bn_p34_14

private theorem ok_bn_p34_15 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_7 ok_bn_p34_14

private def t_bn_p34_16 : SlimCountTreeJ :=
  (.split 0 .leafJointInward (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 9096612], [0, 0, 0, 8233325], [0, 0, 0, 7370038], [0, 0, 0, 6506751], [0, 0, 0, 5643464]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))) .leafJointInward))

private theorem ok_bn_p34_16 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_17 : SlimCountTreeJ := .split 3 t_bn_p34_15 t_bn_p34_16

private theorem ok_bn_p34_17 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_15 ok_bn_p34_16

private def t_bn_p34_18 : SlimCountTreeJ := .split 1 t_bn_p34_6 t_bn_p34_17

private theorem ok_bn_p34_18 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨111023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨111023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_6 ok_bn_p34_17

private def t_bn_p34_19 : SlimCountTreeJ := .split 3 t_bn_p34_5 t_bn_p34_18

private theorem ok_bn_p34_19 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨111023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨111023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨111023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_5 ok_bn_p34_18

private def t_bn_p34_20 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_20 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 1000000⟩, lamU := ⟨222046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_21 : SlimCountTreeJ := .split 1 t_bn_p34_19 t_bn_p34_20

private theorem ok_bn_p34_21 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨111023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨111023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 1000000⟩, lamU := ⟨222046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_19 ok_bn_p34_20

private def t_bn_p34_22 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 0 .leafJointInward (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩)))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 0 .leafJointInward (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3997335], [0, 0, 0, 4419671], [0, 0, 0, 5257163], [0, 0, 0, 6094654], [0, 0, 0, 6932146]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) .leafJointInward)) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward)

private theorem ok_bn_p34_22 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨111023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_22 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_23 : SlimCountTreeJ := .split 3 t_bn_p34_21 t_bn_p34_22

private theorem ok_bn_p34_23 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨111023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨111023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨111023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_21 ok_bn_p34_22

private def t_bn_p34_24 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_24 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 500000⟩, lamU := ⟨222046, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_24 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_25 : SlimCountTreeJ := .split 1 t_bn_p34_23 t_bn_p34_24

private theorem ok_bn_p34_25 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      spec_bn_p34.rootBoxShift t_bn_p34_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨111023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 500000⟩, lamU := ⟨222046, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_23 ok_bn_p34_24

private def t_bn_p34_26 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 .leafJointInward (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward))))

private theorem ok_bn_p34_26 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨111023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_26 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_27 : SlimCountTreeJ :=
  (.split 0 .leafJointInward (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p34_27 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨111023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_27 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_28 : SlimCountTreeJ :=
  (.split 0 .leafJointInward (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))))) (.split 3 (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)) .leafJointInward) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23360752], [0, 0, 0, 21716977], [0, 0, 0, 20073202], [0, 0, 0, 18429427], [0, 0, 0, 16785652]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))) (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11799707], [0, 0, 0, 10636878], [0, 0, 0, 9474048], [0, 0, 0, 8311219], [0, 0, 0, 7148389]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p34_28 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨111023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_29 : SlimCountTreeJ := .split 3 t_bn_p34_27 t_bn_p34_28

private theorem ok_bn_p34_29 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨111023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨111023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨111023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_27 ok_bn_p34_28

private def t_bn_p34_30 : SlimCountTreeJ :=
  (.split 3 (.split 0 .leafJointInward (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) .leafJointInward))) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.split 3 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12040909], [0, 0, 0, 10878080], [0, 0, 0, 9715250], [0, 0, 0, 8552421], [0, 0, 0, 7389591]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) .leafJointInward)))

private theorem ok_bn_p34_30 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_30 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_31 : SlimCountTreeJ := .split 1 t_bn_p34_29 t_bn_p34_30

private theorem ok_bn_p34_31 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨111023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨111023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 2000000⟩, lamU := ⟨222046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_29 ok_bn_p34_30

private def t_bn_p34_32 : SlimCountTreeJ := .split 3 t_bn_p34_26 t_bn_p34_31

private theorem ok_bn_p34_32 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨111023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨111023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨111023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_26 ok_bn_p34_31

private def t_bn_p34_33 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_33 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 1000000⟩, lamU := ⟨222046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_34 : SlimCountTreeJ := .split 1 t_bn_p34_32 t_bn_p34_33

private theorem ok_bn_p34_34 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨111023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨111023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 1000000⟩, lamU := ⟨222046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_32 ok_bn_p34_33

private def t_bn_p34_35 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[(false, ⟨false, 111092387545557580⟩), (false, ⟨false, 110513781360424467⟩), (false, ⟨false, 110369129814141189⟩), (false, ⟨false, 110332966927570369⟩), (true, ⟨false, 111092387545557580⟩), (true, ⟨false, 110513781360424467⟩), (true, ⟨false, 110369129814141189⟩), (true, ⟨false, 110332966927570369⟩)], [], .fast⟩, [], [6], 4, true⟩))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 0 .leafJointInward (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))) .leafJointInward)

private theorem ok_bn_p34_35 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨111023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_35 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_36 : SlimCountTreeJ := .split 3 t_bn_p34_34 t_bn_p34_35

private theorem ok_bn_p34_36 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨111023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨111023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨111023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_34 ok_bn_p34_35

private def t_bn_p34_37 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_37 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 500000⟩, lamU := ⟨222046, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ } t_bn_p34_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_38 : SlimCountTreeJ := .split 1 t_bn_p34_36 t_bn_p34_37

private theorem ok_bn_p34_38 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      spec_bn_p34.rootBoxShift t_bn_p34_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨111023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨111023, 500000⟩, lamU := ⟨222046, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨128477, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_36 ok_bn_p34_37

private def t_bn_p34_39 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_bn_p34_39 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 6
      spec_bn_p34.rootBoxShift t_bn_p34_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_40 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_40 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 7
      spec_bn_p34.rootBoxShift t_bn_p34_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_41 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_41 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 8
      spec_bn_p34.rootBoxShift t_bn_p34_41 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_42 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_42 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 9
      spec_bn_p34.rootBoxShift t_bn_p34_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_43 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_43 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 10
      spec_bn_p34.rootBoxShift t_bn_p34_43 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_44 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_44 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 11
      spec_bn_p34.rootBoxShift t_bn_p34_44 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_45 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_45 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 12
      spec_bn_p34.rootBoxShift t_bn_p34_45 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_46 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_46 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 13
      spec_bn_p34.rootBoxShift t_bn_p34_46 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_47 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_47 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 14
      spec_bn_p34.rootBoxShift t_bn_p34_47 = true := by
  prawitz_kernel_rfl

private def roots_bn_p34 : List SlimCountTreeJ :=
  [t_bn_p34_1, t_bn_p34_2, t_bn_p34_3, t_bn_p34_4, t_bn_p34_25, t_bn_p34_38, t_bn_p34_39, t_bn_p34_40, t_bn_p34_41, t_bn_p34_42, t_bn_p34_43, t_bn_p34_44, t_bn_p34_45, t_bn_p34_46, t_bn_p34_47]

private theorem roots_bn_p34_ok :
    checkJointCountForestFast spec_bn_p34 roots_bn_p34 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p34_eq rc0_bn_p34_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p34_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p34_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p34_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p34_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p34_25
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p34_38
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p34_39
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p34_40
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p34_41
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p34_42
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p34_43
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p34_44
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p34_45
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p34_46
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_bn_p34_47
    (by decide))))))))))))))))

theorem bn_p34_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p34 P H) :
    Real.sqrt (spec_bn_p34.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p34.n H - gaussianCDF (H / Real.sqrt (spec_bn_p34.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p34_ok

end BerryEsseen.Data.Finite12To14.N14

end
