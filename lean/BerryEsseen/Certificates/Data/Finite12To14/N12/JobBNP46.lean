module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p46 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨46, 100⟩, pU := ⟨47, 100⟩,
    lamMax := ⟨64877, 200000⟩, d0 := ⟨123457, 1000000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨9, 5⟩, rPos := ⟨21, 10⟩,
    outer0 := ⟨93221, 200000⟩, outer1 := ⟨68807, 125000⟩,
    hMinus := ⟨1711497, 1000000⟩, hPlus := ⟨1676061, 1000000⟩,
    dCap := ⟨1044499, 1000000⟩,
    bCharge := ⟨953, 25000⟩, gCharge := ⟨1018963, 125000⟩, hCharge := ⟨3102421, 1000000⟩,
    gapA := ⟨65487, 100000⟩, gapB := ⟨789631, 1000000⟩,
    quads := [
    { a := ⟨false, 690011, 1000000⟩, fPlus := ⟨false, 3307, 8000⟩, fMinus := ⟨false, 467123, 1000000⟩, qBudget := ⟨492261, 1000000⟩ },
    { a := ⟨false, 367071, 500000⟩, fPlus := ⟨false, 3307, 8000⟩, fMinus := ⟨false, 467123, 1000000⟩, qBudget := ⟨552697, 1000000⟩ },
    { a := ⟨false, 345119, 500000⟩, fPlus := ⟨false, 51673, 125000⟩, fMinus := ⟨false, 233619, 500000⟩, qBudget := ⟨19701, 40000⟩ },
    { a := ⟨false, 367197, 500000⟩, fPlus := ⟨false, 51673, 125000⟩, fMinus := ⟨false, 233619, 500000⟩, qBudget := ⟨552973, 1000000⟩ },
    { a := ⟨false, 155829, 250000⟩, fPlus := ⟨false, 103397, 250000⟩, fMinus := ⟨false, 234923, 500000⟩, qBudget := ⟨498531, 1000000⟩ },
    { a := ⟨false, 132957, 200000⟩, fPlus := ⟨false, 103397, 250000⟩, fMinus := ⟨false, 234923, 500000⟩, qBudget := ⟨139813, 250000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 189, 62500⟩, ⟨false, 1347, 10000⟩)),
    useAlloc := false }

private def sqN_bn_p46 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_bn_p46_eq :
    sqN_bn_p46 = sqrtCheckedF (DInterval.ofNat spec_bn_p46.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p46 : ProbSlabCache :=
  { n := 12, pL := ⟨46, 100⟩, pU := ⟨47, 100⟩,
    massTbl := [(⟨false, 566382955047175⟩, ⟨false, 708801874985092⟩), (⟨false, 6027169559369928⟩, ⟨false, 7245530277625392⟩), (⟨false, 29396666624474094⟩, ⟨false, 33946651115541186⟩), (⟨false, 86895807003162520⟩, ⟨false, 96391725389808420⟩), (⟨false, 173381728124234520⟩, ⟨false, 184750806997132695⟩), (⟨false, 246005772734763360⟩, ⟨false, 251808507314610840⟩), (⟨false, 250254133812667908⟩, ⟨false, 254515406382821892⟩), (⟨false, 182725240561630272⟩, ⟨false, 193459149865110096⟩), (⟨false, 97284271595312340⟩, ⟨false, 107223821269577595⟩), (⟨false, 36831905295344500⟩, ⟨false, 42260122429099740⟩), (⟨false, 9412598019921360⟩, ⟨false, 11242787287741614⟩), (⟨false, 1457843464364928⟩, ⟨false, 1812730711917180⟩), (⟨false, 103488887902448⟩, ⟨false, 133959659528471⟩)],
    cumHiTbl := [⟨false, 708801874985092⟩, ⟨false, 7954332152610484⟩, ⟨false, 41900983268151670⟩, ⟨false, 138292708657960090⟩, ⟨false, 323043515655092785⟩, ⟨false, 574852022969703625⟩, ⟨false, 825106156782372457⟩, ⟨false, 1007831397344003521⟩, ⟨false, 1105115668939316356⟩, ⟨false, 1141947574234661296⟩, ⟨false, 1151360172254582788⟩, ⟨false, 1152818015718947740⟩, ⟨false, 1152921504606850190⟩],
    cdfMidTbl := [⟨⟨false, 633935575050683⟩, ⟨false, 633935575050684⟩⟩, ⟨⟨false, 7245824376513875⟩, ⟨false, 7245824376513900⟩⟩, ⟨⟨false, 38853124581639311⟩, ⟨false, 38853124581639402⟩⟩, ⟨⟨false, 130425676577797071⟩, ⟨false, 130425676577797382⟩⟩, ⟨⟨false, 309505643916077541⟩, ⟨false, 309505643916078347⟩⟩, ⟨⟨false, 558543953635107141⟩, ⟨false, 558543953635108739⟩⟩, ⟨⟨false, 811073454611879853⟩, ⟨false, 811073454611882375⟩⟩, ⟨⟨false, 999206247061865709⟩, ⟨false, 999206247061869023⟩⟩, ⟨⟨false, 1101404551371729174⟩, ⟨false, 1101404551371732983⟩⟩, ⟨⟨false, 1140883024064635894⟩, ⟨false, 1140883024064640143⟩⟩, ⟨⟨false, 1151176943579889136⟩, ⟨false, 1151176943579893451⟩⟩, ⟨⟨false, 1152803680223760928⟩, ⟨false, 1152803680223765267⟩⟩, ⟨⟨false, 1152921504606845100⟩, ⟨false, 1152921504606849440⟩⟩] }

private theorem rc0_bn_p46_eq :
    rc0_bn_p46 = buildProbSlabCache spec_bn_p46.n
      spec_bn_p46.rootBoxShift.pL spec_bn_p46.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p46_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p46_1 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 0
      spec_bn_p46.rootBoxShift t_bn_p46_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p46_2 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 1
      spec_bn_p46.rootBoxShift t_bn_p46_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p46_3 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 2
      spec_bn_p46.rootBoxShift t_bn_p46_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p46_4 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 3
      spec_bn_p46.rootBoxShift t_bn_p46_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p46_5 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 4
      spec_bn_p46.rootBoxShift t_bn_p46_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_6 : SlimCountTreeJ :=
  .leafRhoVarEmpty

private theorem ok_bn_p46_6 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨64877, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩))

private theorem ok_bn_p46_7 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_8 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leafRhoFloor ⟨99582216, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.leafRhoFloor ⟨103508802, 1000000000⟩ ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.split 0 (.leafRhoFloor ⟨99582216, 1000000000⟩ ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩) (.leafRhoFloor ⟨103508802, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 7, true⟩)))

private theorem ok_bn_p46_8 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 1600000⟩, lamU := ⟨194631, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_9 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 43448203393143539⟩), (false, ⟨false, 40762728250574780⟩), (false, ⟨false, 40594886054164232⟩), (false, ⟨false, 40552925505061595⟩), (false, ⟨false, 40542435367785935⟩), (false, ⟨false, 40537190299148105⟩), (true, ⟨false, 10741900570275034⟩), (true, ⟨false, 10070531784632844⟩), (true, ⟨false, 9986610686427570⟩), (true, ⟨false, 9944650137324933⟩), (true, ⟨false, 9923669862773614⟩), (true, ⟨false, 9913179725497955⟩), (true, ⟨false, 9907934656860125⟩)], [(false, ⟨false, 40330911584125962⟩), (false, ⟨false, 40227772226614891⟩), (false, ⟨false, 40176202547859355⟩), (false, ⟨false, 40150417708481587⟩), (false, ⟨false, 40137525288792703⟩), (false, ⟨false, 40131079078948261⟩), (false, ⟨false, 40127855974026040⟩), (false, ⟨false, 40102870615752026⟩), (false, ⟨false, 40096624276183522⟩), (false, ⟨false, 40093501106399270⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 40113964613454075⟩), (false, ⟨false, 37408013920932776⟩), (false, ⟨false, 36731526247802451⟩), (false, ⟨false, 36393282411237289⟩), (false, ⟨false, 36224160492954708⟩), (false, ⟨false, 36139599533813417⟩), (false, ⟨false, 36097319054242772⟩), (false, ⟨false, 36076178814457449⟩), (false, ⟨false, 36070893754511118⟩), (true, ⟨false, 10823802770085194⟩), (true, ⟨false, 9470827423824544⟩), (true, ⟨false, 9386266464683253⟩), (true, ⟨false, 9343985985112607⟩), (true, ⟨false, 9333415865219945⟩)], [(false, ⟨false, 35880383859258229⟩), (false, ⟨false, 35785128911631785⟩), (false, ⟨false, 35737501437818563⟩), (false, ⟨false, 35713687700911952⟩), (false, ⟨false, 35701780832458646⟩), (false, ⟨false, 35695827398231993⟩), (false, ⟨false, 35692850681118667⟩), (false, ⟨false, 35669775309589775⟩), (false, ⟨false, 35658237623825329⟩), (false, ⟨false, 35652468780943106⟩), (false, ⟨false, 35649584359501995⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p46_9 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨194631, 1600000⟩, lamU := ⟨259508, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_10 : SlimCountTreeJ := .split 1 t_bn_p46_8 t_bn_p46_9

private theorem ok_bn_p46_10 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 1600000⟩, lamU := ⟨194631, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨194631, 1600000⟩, lamU := ⟨259508, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_8 ok_bn_p46_9

private def t_bn_p46_11 : SlimCountTreeJ := .split 3 t_bn_p46_7 t_bn_p46_10

private theorem ok_bn_p46_11 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_7 ok_bn_p46_10

private def t_bn_p46_12 : SlimCountTreeJ := .split 1 t_bn_p46_6 t_bn_p46_11

private theorem ok_bn_p46_12 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨64877, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨64877, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_6 ok_bn_p46_11

private def t_bn_p46_13 : SlimCountTreeJ :=
  .leafRhoVarEmpty

private theorem ok_bn_p46_13 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨64877, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_14 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.leafRhoFloor ⟨99582216, 1000000000⟩ ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.slim (.split 2 (.split 3 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 62382247634590202⟩), (false, ⟨false, 59599965816062187⟩), (false, ⟨false, 58208824906798179⟩), (false, ⟨false, 58165351753383678⟩), (false, ⟨false, 58143615176676428⟩), (true, ⟨false, 33387381822336180⟩), (true, ⟨false, 30605100003808165⟩), (true, ⟨false, 29213959094544157⟩), (true, ⟨false, 29127012787715156⟩)], [(false, ⟨false, 58008016297764402⟩), (false, ⟨false, 57940216858308389⟩)], (.coupledZero 14)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [3], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p46_14 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_14 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_15 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p46_15 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_16 : SlimCountTreeJ := .split 3 t_bn_p46_14 t_bn_p46_15

private theorem ok_bn_p46_16 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_14 ok_bn_p46_15

private def t_bn_p46_17 : SlimCountTreeJ := .split 1 t_bn_p46_13 t_bn_p46_16

private theorem ok_bn_p46_17 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨64877, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨64877, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_13 ok_bn_p46_16

private def t_bn_p46_18 : SlimCountTreeJ := .split 3 t_bn_p46_12 t_bn_p46_17

private theorem ok_bn_p46_18 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨64877, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨64877, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨64877, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_12 ok_bn_p46_17

private def t_bn_p46_19 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p46_19 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 400000⟩, lamU := ⟨129754, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_19 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_20 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56023600684418081⟩), (false, ⟨false, 54233042028743928⟩), (false, ⟨false, 54121132112764293⟩), (false, ⟨false, 54065177154774475⟩), (false, ⟨false, 54058182785025747⟩), (true, ⟨false, 21486703868089838⟩), (true, ⟨false, 17905586556741531⟩)], [(false, ⟨false, 53877695259400389⟩), (false, ⟨false, 53787451496587710⟩), (false, ⟨false, 53742329615181370⟩), (false, ⟨false, 53731049144829785⟩)], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [6], 4, true⟩))) .leafJointInward) (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12123143390872697⟩), (false, ⟨false, 6061571695436348⟩), (false, ⟨false, 5303875233506804⟩), (false, ⟨false, 4925027002542032⟩), (false, ⟨false, 4877670973671435⟩), (false, ⟨false, 4865831966453786⟩), (false, ⟨false, 4859912462844961⟩), (true, ⟨false, 58037364329858834⟩), (true, ⟨false, 55006578482140659⟩), (true, ⟨false, 53491185558281572⟩), (true, ⟨false, 52733489096352028⟩), (true, ⟨false, 52354640865387256⟩), (true, ⟨false, 52259928807646063⟩), (true, ⟨false, 52212572778775466⟩), (true, ⟨false, 52200733771557817⟩)], [(true, ⟨false, 51414919667486357⟩), (true, ⟨false, 51022012615450627⟩), (true, ⟨false, 50923785852441694⟩), (true, ⟨false, 50874672470937228⟩), (true, ⟨false, 50850115780184995⟩), (true, ⟨false, 50837837434808878⟩), (true, ⟨false, 50831698262120820⟩), (true, ⟨false, 50828628675776791⟩), (true, ⟨false, 50827093882604776⟩), (false, ⟨false, 4708040198381055⟩), (false, ⟨false, 4689056165323066⟩), (false, ⟨false, 4679564148794072⟩), (false, ⟨false, 4674818140529575⟩), (false, ⟨false, 4673631638463450⟩), (true, ⟨false, 50807902972668765⟩), (true, ⟨false, 50798307517700760⟩), (true, ⟨false, 50793509790216757⟩), (true, ⟨false, 50791110926474756⟩), (true, ⟨false, 50789911494603755⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [6], 4, true⟩)))) .leafJointInward))

private theorem ok_bn_p46_20 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_21 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4], 4, true⟩))) .leafJointInward))

private theorem ok_bn_p46_21 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_22 : SlimCountTreeJ := .split 3 t_bn_p46_20 t_bn_p46_21

private theorem ok_bn_p46_22 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_20 ok_bn_p46_21

private def t_bn_p46_23 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p46_23 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨194631, 800000⟩, lamU := ⟨259508, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_24 : SlimCountTreeJ := .split 1 t_bn_p46_22 t_bn_p46_23

private theorem ok_bn_p46_24 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 400000⟩, lamU := ⟨129754, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨194631, 800000⟩, lamU := ⟨259508, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_22 ok_bn_p46_23

private def t_bn_p46_25 : SlimCountTreeJ := .split 3 t_bn_p46_19 t_bn_p46_24

private theorem ok_bn_p46_25 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 400000⟩, lamU := ⟨129754, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 400000⟩, lamU := ⟨129754, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 400000⟩, lamU := ⟨129754, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_19 ok_bn_p46_24

private def t_bn_p46_26 : SlimCountTreeJ := .split 1 t_bn_p46_18 t_bn_p46_25

private theorem ok_bn_p46_26 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 5
      spec_bn_p46.rootBoxShift t_bn_p46_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨64877, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 400000⟩, lamU := ⟨129754, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_18 ok_bn_p46_25

private def t_bn_p46_27 : SlimCountTreeJ :=
  .leafRhoVarEmpty

private theorem ok_bn_p46_27 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨64877, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_27 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_28 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p46_28 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 1600000⟩, lamU := ⟨194631, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_29 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70068686000281701⟩), (false, ⟨false, 67053634895598293⟩), (false, ⟨false, 65546109343256589⟩), (false, ⟨false, 64792346567085737⟩), (false, ⟨false, 64415465179000311⟩), (false, ⟨false, 64227024484957598⟩), (false, ⟨false, 64132804137936242⟩), (false, ⟨false, 64109249051180903⟩), (true, ⟨false, 36180613256200890⟩), (true, ⟨false, 30150511046834075⟩), (true, ⟨false, 30056290699812718⟩), (true, ⟨false, 30009180526302040⟩), (true, ⟨false, 29997402982924370⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p46_29 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨194631, 1600000⟩, lamU := ⟨259508, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_29 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_30 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 31401987694024252⟩), (false, ⟨false, 22534831981444873⟩), (false, ⟨false, 21426437517372450⟩), (false, ⟨false, 20872240285336239⟩), (false, ⟨false, 20595141669318133⟩), (false, ⟨false, 20560504342315869⟩), (false, ⟨false, 20551845010565303⟩), (true, ⟨false, 44859792939692690⟩), (true, ⟨false, 35992637227113311⟩), (true, ⟨false, 33775848298968466⟩), (true, ⟨false, 33637298990959413⟩), (true, ⟨false, 33628639659208847⟩)], [], (.ownSingle 7)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 31734637647928521⟩), (false, ⟨false, 22831811457642759⟩), (false, ⟨false, 20606104910071318⟩), (false, ⟨false, 20049678273178458⟩), (false, ⟨false, 19910571613955243⟩), (false, ⟨false, 19893183281552341⟩), (false, ⟨false, 19884489115350890⟩), (true, ⟨false, 44364150561719995⟩), (true, ⟨false, 35461324371434233⟩), (true, ⟨false, 33235617823862792⟩), (true, ⟨false, 32679191186969932⟩), (true, ⟨false, 32400977868523502⟩), (true, ⟨false, 32261871209300287⟩), (true, ⟨false, 32227094544494483⟩), (true, ⟨false, 32209706212091581⟩), (true, ⟨false, 32201012045890130⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))))

private theorem ok_bn_p46_30 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨194631, 1600000⟩, lamU := ⟨259508, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_30 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_31 : SlimCountTreeJ := .split 2 t_bn_p46_29 t_bn_p46_30

private theorem ok_bn_p46_31 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨194631, 1600000⟩, lamU := ⟨259508, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨194631, 1600000⟩, lamU := ⟨259508, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨194631, 1600000⟩, lamU := ⟨259508, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_29 ok_bn_p46_30

private def t_bn_p46_32 : SlimCountTreeJ := .split 1 t_bn_p46_28 t_bn_p46_31

private theorem ok_bn_p46_32 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 1600000⟩, lamU := ⟨194631, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨194631, 1600000⟩, lamU := ⟨259508, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_28 ok_bn_p46_31

private def t_bn_p46_33 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.leafRhoFloor ⟨99582216, 1000000000⟩ ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩) (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 31816133859962734⟩), (false, ⟨false, 22872559563659866⟩), (false, ⟨false, 20636665989584149⟩), (false, ⟨false, 20077692596065219⟩), (false, ⟨false, 20042756758970285⟩), (false, ⟨false, 20034022799696551⟩), (true, ⟨false, 44445646773754208⟩), (true, ⟨false, 35502072477451340⟩), (true, ⟨false, 33266178903375623⟩), (true, ⟨false, 32707205509856693⟩), (true, ⟨false, 32427718813097228⟩), (true, ⟨false, 32357847138907362⟩), (true, ⟨false, 32349113179633628⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p46_33 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_34 : SlimCountTreeJ := .split 3 t_bn_p46_32 t_bn_p46_33

private theorem ok_bn_p46_34 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_32 ok_bn_p46_33

private def t_bn_p46_35 : SlimCountTreeJ := .split 1 t_bn_p46_27 t_bn_p46_34

private theorem ok_bn_p46_35 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨64877, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨64877, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 800000⟩, lamU := ⟨129754, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_27 ok_bn_p46_34

private def t_bn_p46_36 : SlimCountTreeJ :=
  (.split 1 .leafRhoVarEmpty (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.leafRhoFloor ⟨99582216, 1000000000⟩ ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p46_36 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨64877, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_36 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_37 : SlimCountTreeJ := .split 3 t_bn_p46_35 t_bn_p46_36

private theorem ok_bn_p46_37 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨64877, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨64877, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨64877, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_35 ok_bn_p46_36

private def t_bn_p46_38 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 62723762050893554⟩), (false, ⟨false, 60488580487066036⟩), (false, ⟨false, 59370989705152277⟩), (false, ⟨false, 59091592009673837⟩), (false, ⟨false, 59021742585804227⟩), (false, ⟨false, 58986817873869422⟩), (false, ⟨false, 58978086695885720⟩), (true, ⟨false, 26822178765930208⟩), (true, ⟨false, 22351815638275173⟩), (true, ⟨false, 21793020247318293⟩), (true, ⟨false, 21758095535383488⟩), (true, ⟨false, 21740633179416085⟩), (true, ⟨false, 21731902001432384⟩)], [(false, ⟨false, 58762876801053083⟩), (false, ⟨false, 58655271853636765⟩), (false, ⟨false, 58601469379928606⟩), (false, ⟨false, 58574568143074526⟩), (false, ⟨false, 58561117524647486⟩), (false, ⟨false, 58554392215433966⟩), (false, ⟨false, 58501417270007939⟩), (false, ⟨false, 58488173533651432⟩), (false, ⟨false, 58481551665473178⟩)], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) .leafJointInward)

private theorem ok_bn_p46_38 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_38 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_39 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9331883069074088⟩), (false, ⟨false, 4665941534537044⟩), (false, ⟨false, 2332970767268522⟩), (false, ⟨false, 1166485383634261⟩), (false, ⟨false, 583242691817130⟩), (false, ⟨false, 291621345908565⟩), (false, ⟨false, 218716009431423⟩), (false, ⟨false, 182263341192852⟩), (false, ⟨false, 164037007073567⟩), (true, ⟨false, 55246104008060225⟩), (true, ⟨false, 50580162473523181⟩), (true, ⟨false, 48247191706254659⟩), (true, ⟨false, 47080706322620398⟩), (true, ⟨false, 46497463630803267⟩), (true, ⟨false, 46205842284894702⟩), (true, ⟨false, 46132936948417560⟩)], [(false, ⟨false, 82018503536783⟩), (false, ⟨false, 41009251768391⟩), (false, ⟨false, 20504625884195⟩), (false, ⟨false, 10252312942097⟩), (false, ⟨false, 5126156471048⟩), (false, ⟨false, 2563078235524⟩), (false, ⟨false, 1281539117762⟩), (false, ⟨false, 640769558881⟩), (false, ⟨false, 320384779440⟩), (false, ⟨false, 160192389720⟩), (false, ⟨false, 80096194860⟩), (false, ⟨false, 40048097430⟩), (true, ⟨false, 46023578943701848⟩), (true, ⟨false, 45968899941343992⟩), (true, ⟨false, 45941560440165064⟩), (true, ⟨false, 45927890689575600⟩), (true, ⟨false, 45921055814280868⟩), (true, ⟨false, 45917638376633502⟩), (true, ⟨false, 45915929657809819⟩), (true, ⟨false, 45915075298397978⟩), (true, ⟨false, 45914648118692057⟩), (true, ⟨false, 45914434528839097⟩), (true, ⟨false, 45914327733912617⟩), (true, ⟨false, 45914274336449377⟩), (false, ⟨false, 20024048715⟩), (false, ⟨false, 10012024357⟩), (false, ⟨false, 5006012178⟩), (false, ⟨false, 2503006089⟩), (false, ⟨false, 1251503044⟩), (false, ⟨false, 625751522⟩), (false, ⟨false, 312875761⟩), (false, ⟨false, 156437880⟩), (false, ⟨false, 78218940⟩), (false, ⟨false, 39109470⟩), (false, ⟨false, 19554735⟩), (false, ⟨false, 9777367⟩), (true, ⟨false, 45914247637717757⟩), (true, ⟨false, 45914234288351947⟩), (true, ⟨false, 45914227613669042⟩), (true, ⟨false, 45914224276327589⟩), (true, ⟨false, 45914222607656863⟩), (true, ⟨false, 45914221773321500⟩), (true, ⟨false, 45914221356153818⟩), (true, ⟨false, 45914221147569977⟩), (true, ⟨false, 45914221043278057⟩), (true, ⟨false, 45914220991132097⟩), (true, ⟨false, 45914220965059117⟩), (true, ⟨false, 45914220952022627⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 11906646507947999⟩), (false, ⟨false, 5953323253973999⟩), (false, ⟨false, 4464992440480499⟩), (false, ⟨false, 4092909737107124⟩), (false, ⟨false, 4069654568146288⟩), (true, ⟨false, 57080803551116795⟩), (true, ⟨false, 51127480297142795⟩), (true, ⟨false, 50755397593769420⟩), (true, ⟨false, 50569356242082732⟩), (true, ⟨false, 50522845904161060⟩), (true, ⟨false, 50499590735200224⟩), (true, ⟨false, 50487963150719806⟩), (true, ⟨false, 50482149358479597⟩)], [(false, ⟨false, 4037860391832645⟩), (false, ⟨false, 4021963303675823⟩), (true, ⟨false, 49818650319065746⟩), (true, ⟨false, 49486900799358821⟩), (true, ⟨false, 49321026039505358⟩), (true, ⟨false, 49238088659578627⟩), (true, ⟨false, 49196619969615261⟩), (true, ⟨false, 49175885624633578⟩), (true, ⟨false, 49165518452142737⟩), (true, ⟨false, 49160334865897316⟩), (true, ⟨false, 49157743072774606⟩), (true, ⟨false, 49156447176213251⟩), (false, ⟨false, 3770590597196084⟩), (false, ⟨false, 3739169008886116⟩), (false, ⟨false, 3723458214731132⟩), (false, ⟨false, 3715602817653640⟩), (false, ⟨false, 3713638968384267⟩), (false, ⟨false, 3712657043749580⟩), (true, ⟨false, 49094223892884431⟩), (true, ⟨false, 49063112251220021⟩), (true, ⟨false, 49047556430387816⟩), (true, ⟨false, 49039778519971713⟩), (true, ⟨false, 49035889564763662⟩), (true, ⟨false, 49033945087159636⟩), (true, ⟨false, 49032972848357623⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10725799546622432⟩), (false, ⟨false, 5362899773311216⟩), (false, ⟨false, 2681449886655608⟩), (false, ⟨false, 2513859268739632⟩), (false, ⟨false, 2503384855119883⟩), (true, ⟨false, 56640020485608569⟩), (true, ⟨false, 51277120712297353⟩), (true, ⟨false, 49936395768969549⟩), (true, ⟨false, 49266033297305647⟩), (true, ⟨false, 49224135642826653⟩), (true, ⟨false, 49203186815587156⟩), (true, ⟨false, 49192712401967407⟩)], [(false, ⟨false, 2190461748229897⟩), (false, ⟨false, 2112230971507400⟩), (false, ⟨false, 2102452124417088⟩), (false, ⟨false, 2097562700871932⟩), (true, ⟨false, 48373089536222089⟩), (true, ⟨false, 47963278103349430⟩), (true, ⟨false, 47860825245131265⟩), (true, ⟨false, 47809598816022183⟩), (true, ⟨false, 47783985601467642⟩), (true, ⟨false, 47771178994190371⟩), (true, ⟨false, 47764775690551736⟩), (true, ⟨false, 47761574038732418⟩), (true, ⟨false, 47759973212822759⟩), (true, ⟨false, 47759172799867930⟩), (false, ⟨false, 1835367363262940⟩), (false, ⟨false, 1769818528860692⟩), (false, ⟨false, 1753431320260130⟩), (false, ⟨false, 1749334518109989⟩), (false, ⟨false, 1747286117034919⟩), (false, ⟨false, 1746261916497384⟩), (true, ⟨false, 47744759113454790⟩), (true, ⟨false, 47737552270248220⟩), (true, ⟨false, 47733948848644935⟩), (true, ⟨false, 47732147137843293⟩), (true, ⟨false, 47731246282442472⟩), (true, ⟨false, 47730795854742061⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 11009984067689896⟩), (false, ⟨false, 5504992033844948⟩), (false, ⟨false, 2752496016922474⟩), (false, ⟨false, 2580465015864819⟩), (false, ⟨false, 2569713078298715⟩), (false, ⟨false, 2564337109515663⟩), (true, ⟨false, 56184141110858692⟩), (true, ⟨false, 50679149077013744⟩), (true, ⟨false, 49302901068552507⟩), (true, ⟨false, 48614777064321888⟩), (true, ⟨false, 48571769314057474⟩), (true, ⟨false, 48550265438925267⟩), (true, ⟨false, 48544889470142215⟩)], [(false, ⟨false, 2243794970826205⟩), (false, ⟨false, 2163659436153840⟩), (false, ⟨false, 2161155200695328⟩), (false, ⟨false, 2159903082966072⟩), (true, ⟨false, 47702206363398860⟩), (true, ⟨false, 47280864810027182⟩), (true, ⟨false, 47175529421684262⟩), (true, ⟨false, 47122861727512802⟩), (true, ⟨false, 47096527880427072⟩), (true, ⟨false, 47083360956884207⟩), (true, ⟨false, 47076777495112775⟩), (true, ⟨false, 47073485764227059⟩), (true, ⟨false, 47071839898784201⟩), (true, ⟨false, 47071016966062772⟩), (false, ⟨false, 1889915197595313⟩), (false, ⟨false, 1822418226252623⟩), (false, ⟨false, 1805543983416950⟩), (false, ⟨false, 1797106861999114⟩), (false, ⟨false, 1794997581644655⟩), (false, ⟨false, 1794470261556040⟩), (true, ⟨false, 47056197747915162⟩), (true, ⟨false, 47048788138841357⟩), (true, ⟨false, 47045083334304455⟩), (true, ⟨false, 47043230932036004⟩), (true, ⟨false, 47042304730901778⟩), (true, ⟨false, 47041841630334665⟩)], .emptyVarId⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_bn_p46_39 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_40 : SlimCountTreeJ := .split 2 t_bn_p46_38 t_bn_p46_39

private theorem ok_bn_p46_40 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_40 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_38 ok_bn_p46_39

private def t_bn_p46_41 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10725799546622432⟩), (false, ⟨false, 5362899773311216⟩), (false, ⟨false, 2681449886655608⟩), (false, ⟨false, 2513859268739632⟩), (false, ⟨false, 2503384855119883⟩), (true, ⟨false, 56640020485608569⟩), (true, ⟨false, 51277120712297353⟩), (true, ⟨false, 49936395768969549⟩), (true, ⟨false, 49266033297305647⟩), (true, ⟨false, 49224135642826653⟩), (true, ⟨false, 49203186815587156⟩), (true, ⟨false, 49192712401967407⟩)], [(false, ⟨false, 2190461748229897⟩), (false, ⟨false, 2112230971507400⟩), (false, ⟨false, 2102452124417088⟩), (false, ⟨false, 2097562700871932⟩), (true, ⟨false, 48373089536222089⟩), (true, ⟨false, 47963278103349430⟩), (true, ⟨false, 47860825245131265⟩), (true, ⟨false, 47809598816022183⟩), (true, ⟨false, 47783985601467642⟩), (true, ⟨false, 47771178994190371⟩), (true, ⟨false, 47764775690551736⟩), (true, ⟨false, 47761574038732418⟩), (true, ⟨false, 47759973212822759⟩), (true, ⟨false, 47759172799867930⟩), (false, ⟨false, 1835367363262940⟩), (false, ⟨false, 1769818528860692⟩), (false, ⟨false, 1753431320260130⟩), (false, ⟨false, 1749334518109989⟩), (false, ⟨false, 1747286117034919⟩), (false, ⟨false, 1746261916497384⟩), (true, ⟨false, 47744759113454790⟩), (true, ⟨false, 47737552270248220⟩), (true, ⟨false, 47733948848644935⟩), (true, ⟨false, 47732147137843293⟩), (true, ⟨false, 47731246282442472⟩), (true, ⟨false, 47730795854742061⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 11095831494531102⟩), (false, ⟨false, 5547915747265551⟩), (false, ⟨false, 2773957873632775⟩), (false, ⟨false, 2730614781857262⟩), (false, ⟨false, 2708943235969506⟩), (true, ⟨false, 56269988537699898⟩), (true, ⟨false, 50722072790434347⟩), (true, ⟨false, 49335093853617959⟩), (true, ⟨false, 48988349119413862⟩), (true, ⟨false, 48814976752311813⟩), (true, ⟨false, 48728290568760789⟩)], [(false, ⟨false, 2370325331473317⟩), (false, ⟨false, 2349161712442305⟩), (false, ⟨false, 2338579902926799⟩), (true, ⟨false, 47839757187362790⟩), (true, ⟨false, 47395490496663791⟩), (true, ⟨false, 47284423823989041⟩), (true, ⟨false, 47256657155820353⟩), (true, ⟨false, 47242773821736009⟩), (true, ⟨false, 47235832154693837⟩), (true, ⟨false, 47232361321172751⟩), (true, ⟨false, 47230625904412208⟩), (true, ⟨false, 47229758196031937⟩), (false, ⟨false, 2046257415060949⟩), (false, ⟨false, 1973176793094486⟩), (false, ⟨false, 1970893023658034⟩), (false, ⟨false, 1969751138939808⟩), (false, ⟨false, 1969180196580695⟩), (true, ⟨false, 47227750773031094⟩), (true, ⟨false, 47226747061530672⟩), (true, ⟨false, 47226245205780461⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩))) .leafJointInward))

private theorem ok_bn_p46_41 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_41 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_42 : SlimCountTreeJ := .split 3 t_bn_p46_40 t_bn_p46_41

private theorem ok_bn_p46_42 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_42 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_40 ok_bn_p46_41

private def t_bn_p46_43 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p46_43 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨194631, 800000⟩, lamU := ⟨259508, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_43 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_44 : SlimCountTreeJ := .split 1 t_bn_p46_42 t_bn_p46_43

private theorem ok_bn_p46_44 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 400000⟩, lamU := ⟨129754, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨129754, 800000⟩, lamU := ⟨194631, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨194631, 800000⟩, lamU := ⟨259508, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_42 ok_bn_p46_43

private def t_bn_p46_45 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 2, true⟩) (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_bn_p46_45 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 400000⟩, lamU := ⟨129754, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_45 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_46 : SlimCountTreeJ := .split 3 t_bn_p46_44 t_bn_p46_45

private theorem ok_bn_p46_46 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 400000⟩, lamU := ⟨129754, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ } t_bn_p46_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 400000⟩, lamU := ⟨129754, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 400000⟩, lamU := ⟨129754, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_44 ok_bn_p46_45

private def t_bn_p46_47 : SlimCountTreeJ := .split 1 t_bn_p46_37 t_bn_p46_46

private theorem ok_bn_p46_47 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 6
      spec_bn_p46.rootBoxShift t_bn_p46_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨64877, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨64877, 400000⟩, lamU := ⟨129754, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨123457, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p46_37 ok_bn_p46_46

private def t_bn_p46_48 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩))

private theorem ok_bn_p46_48 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 7
      spec_bn_p46.rootBoxShift t_bn_p46_48 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_49 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p46_49 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 8
      spec_bn_p46.rootBoxShift t_bn_p46_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_50 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p46_50 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 9
      spec_bn_p46.rootBoxShift t_bn_p46_50 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_51 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p46_51 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 10
      spec_bn_p46.rootBoxShift t_bn_p46_51 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_52 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p46_52 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 11
      spec_bn_p46.rootBoxShift t_bn_p46_52 = true := by
  prawitz_kernel_rfl

private def t_bn_p46_53 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p46_53 :
    checkJointSubtreeFast sqN_bn_p46 rc0_bn_p46 spec_bn_p46 12
      spec_bn_p46.rootBoxShift t_bn_p46_53 = true := by
  prawitz_kernel_rfl

private def roots_bn_p46 : List SlimCountTreeJ :=
  [t_bn_p46_1, t_bn_p46_2, t_bn_p46_3, t_bn_p46_4, t_bn_p46_5, t_bn_p46_26, t_bn_p46_47, t_bn_p46_48, t_bn_p46_49, t_bn_p46_50, t_bn_p46_51, t_bn_p46_52, t_bn_p46_53]

private theorem roots_bn_p46_ok :
    checkJointCountForestFast spec_bn_p46 roots_bn_p46 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p46_eq rc0_bn_p46_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p46_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p46_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p46_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p46_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p46_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p46_26
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p46_47
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p46_48
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p46_49
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p46_50
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p46_51
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p46_52
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p46_53
    (by decide))))))))))))))

theorem bn_p46_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p46 P H) :
    Real.sqrt (spec_bn_p46.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p46.n H - gaussianCDF (H / Real.sqrt (spec_bn_p46.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p46_ok

end BerryEsseen.Data.Finite12To14.N12

end
