module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p43 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨43, 100⟩, pU := ⟨44, 100⟩,
    lamMax := ⟨371763, 1000000⟩, d0 := ⟨132037, 1000000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨220799, 500000⟩, outer1 := ⟨567951, 1000000⟩,
    hMinus := ⟨167013, 100000⟩, hPlus := ⟨167013, 100000⟩,
    dCap := ⟨210971, 200000⟩,
    bCharge := ⟨559, 200000⟩, gCharge := ⟨3983971, 500000⟩, hCharge := ⟨2829921, 1000000⟩,
    gapA := ⟨582699, 1000000⟩, gapB := ⟨166807, 200000⟩,
    quads := [
    { a := ⟨false, 804867, 1000000⟩, fPlus := ⟨false, 387579, 1000000⟩, fMinus := ⟨false, 1721, 3125⟩, qBudget := ⟨489671, 1000000⟩ },
    { a := ⟨false, 849433, 1000000⟩, fPlus := ⟨false, 387579, 1000000⟩, fMinus := ⟨false, 1721, 3125⟩, qBudget := ⟨275047, 500000⟩ },
    { a := ⟨false, 805159, 1000000⟩, fPlus := ⟨false, 387549, 1000000⟩, fMinus := ⟨false, 110177, 200000⟩, qBudget := ⟨97987, 200000⟩ },
    { a := ⟨false, 3399, 4000⟩, fPlus := ⟨false, 387549, 1000000⟩, fMinus := ⟨false, 110177, 200000⟩, qBudget := ⟨55037, 100000⟩ },
    { a := ⟨false, 727701, 1000000⟩, fPlus := ⟨false, 386851, 1000000⟩, fMinus := ⟨false, 554649, 1000000⟩, qBudget := ⟨495941, 1000000⟩ },
    { a := ⟨false, 153813, 200000⟩, fPlus := ⟨false, 386851, 1000000⟩, fMinus := ⟨false, 554649, 1000000⟩, qBudget := ⟨556649, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 24921, 500000⟩, ⟨false, 193871, 1000000⟩)),
    useAlloc := false }

private def sqN_bn_p43 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_bn_p43_eq :
    sqN_bn_p43 = sqrtCheckedF (DInterval.ofNat spec_bn_p43.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p43 : ProbSlabCache :=
  { n := 14, pL := ⟨43, 100⟩, pU := ⟨44, 100⟩,
    massTbl := [(⟨false, 343899954154267⟩, ⟨false, 440603273295804⟩), (⟨false, 3782899495696930⟩, ⟨false, 4653388956562710⟩), (⟨false, 19319808138737925⟩, ⟨false, 22817933567706641⟩), (⟨false, 60719397007461920⟩, ⟨false, 68854115327114572⟩), (⟨false, 131197268533980649⟩, ⟨false, 142842090130373634⟩), (⟨false, 206167136267682590⟩, ⟨false, 215516135986179028⟩), (⟨false, 242982696315484125⟩, ⟨false, 243873522300149742⟩), (⟨false, 210256871356515984⟩, ⟨false, 218188543630234320⟩), (⟨false, 138787978680507156⟩, ⟨false, 150004623745784808⟩), (⟨false, 69799802143413342⟩, ⟨false, 78573850533506328⟩), (⟨false, 26327995545322471⟩, ⟨false, 30868298423877915⟩), (⟨false, 7222352844968716⟩, ⟨false, 8819513835393716⟩), (⟨false, 1362110404972135⟩, ⟨false, 1732404503380915⟩), (⟨false, 158085688026462⟩, ⟨false, 209411533375716⟩), (⟨false, 8518401735761⟩, ⟨false, 11752688097617⟩)],
    cumHiTbl := [⟨false, 440603273295804⟩, ⟨false, 5093992229858514⟩, ⟨false, 27911925797565155⟩, ⟨false, 96766041124679727⟩, ⟨false, 239608131255053361⟩, ⟨false, 455124267241232389⟩, ⟨false, 698997789541382131⟩, ⟨false, 909254660897901547⟩, ⟨false, 1048042639578411706⟩, ⟨false, 1117842441721827050⟩, ⟨false, 1144170437267150522⟩, ⟨false, 1151392790112119602⟩, ⟨false, 1152754900517091919⟩, ⟨false, 1152912986205118395⟩, ⟨false, 1152921504606854158⟩],
    cdfMidTbl := [⟨⟨false, 389473586040815⟩, ⟨false, 389473586040817⟩⟩, ⟨⟨false, 4587516309914387⟩, ⟨false, 4587516309914403⟩⟩, ⟨⟨false, 25596305339564809⟩, ⟨false, 25596305339564916⟩⟩, ⟨⟨false, 90295938811408725⟩, ⟨false, 90295938811409196⟩⟩, ⟨⟨false, 227281667202015821⟩, ⟨false, 227281667202017293⟩⟩, ⟨⟨false, 438215443661888287⟩, ⟨false, 438215443661891761⟩⟩, ⟨⟨false, 681815955414220021⟩, ⟨false, 681815955414226498⟩⟩, ⟨⟨false, 896159768536371877⟩, ⟨false, 896159768536381786⟩⟩, ⟨⟨false, 1040557315208263390⟩, ⟨false, 1040557315208276302⟩⟩, ⟨⟨false, 1114672870137198910⟩, ⟨false, 1114672870137213824⟩⟩, ⟨⟨false, 1143204079335505725⟩, ⟨false, 1143204079335521640⟩⟩, ⟨⟨false, 1151191899770751649⟩, ⟨false, 1151191899770767928⟩⟩, ⟨⟨false, 1152729378482845428⟩, ⟨false, 1152729378482861798⟩⟩, ⟨⟨false, 1152911489644114528⟩, ⟨false, 1152911489644130926⟩⟩, ⟨⟨false, 1152921504606839188⟩, ⟨false, 1152921504606855587⟩⟩] }

private theorem rc0_bn_p43_eq :
    rc0_bn_p43 = buildProbSlabCache spec_bn_p43.n
      spec_bn_p43.rootBoxShift.pL spec_bn_p43.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p43_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_1 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 0
      spec_bn_p43.rootBoxShift t_bn_p43_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_2 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 1
      spec_bn_p43.rootBoxShift t_bn_p43_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_3 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 2
      spec_bn_p43.rootBoxShift t_bn_p43_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_4 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 3
      spec_bn_p43.rootBoxShift t_bn_p43_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_5 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 4
      spec_bn_p43.rootBoxShift t_bn_p43_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_6 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4], 4, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 22)⟩, [], [4], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 4, true⟩))))))))

private theorem ok_bn_p43_6 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨371763, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_7 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_8 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 45434879218803236⟩), (false, ⟨false, 45194501311776643⟩), (false, ⟨false, 45074312358263346⟩), (false, ⟨false, 45014217881506698⟩), (false, ⟨false, 45006706071912117⟩), (true, ⟨false, 11538139537276447⟩), (true, ⟨false, 10576627909170076⟩), (true, ⟨false, 10546580670791751⟩), (true, ⟨false, 10542824765994460⟩)], [(false, ⟨false, 44952040051307802⟩), (false, ⟨false, 44938373546156723⟩), (false, ⟨false, 44931540293581184⟩), (false, ⟨false, 44928123667293414⟩), (false, ⟨false, 44921328785032629⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)))) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p43_8 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_9 : SlimCountTreeJ := .split 3 t_bn_p43_7 t_bn_p43_8

private theorem ok_bn_p43_9 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_9 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_7 ok_bn_p43_8

private def t_bn_p43_10 : SlimCountTreeJ := .split 1 t_bn_p43_6 t_bn_p43_9

private theorem ok_bn_p43_10 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      spec_bn_p43.rootBoxShift t_bn_p43_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨371763, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_6 ok_bn_p43_9

private def t_bn_p43_11 : SlimCountTreeJ :=
  (.split 3 (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 .leafRhoVarEmpty (.split 3 (.split 0 (.split 1 .leafRhoVarEmpty (.split 2 .leafRhoVarEmpty (.leafRhoFloor ⟨81690141, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩))) (.split 1 .leafRhoVarEmpty (.split 2 .leafRhoVarEmpty (.leafRhoFloor ⟨87828404, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩)))) (.leafRhoFloor ⟨81690141, 1000000000⟩ ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p43_11 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨371763, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_12 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))

private theorem ok_bn_p43_12 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_12 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_13 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p43_13 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_14 : SlimCountTreeJ := .split 3 t_bn_p43_12 t_bn_p43_13

private theorem ok_bn_p43_14 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_12 ok_bn_p43_13

private def t_bn_p43_15 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 60277639173117847⟩), (false, ⟨false, 50384462581991676⟩), (false, ⟨false, 47911168434210133⟩), (false, ⟨false, 46674521360319361⟩), (false, ⟨false, 46056197823373975⟩), (false, ⟨false, 45747036054901282⟩), (false, ⟨false, 45592455170664936⟩), (false, ⟨false, 45573132560135392⟩), (false, ⟨false, 45563471254870620⟩), (true, ⟨false, 19786353182252342⟩), (true, ⟨false, 9893176591126171⟩), (true, ⟨false, 4946588295563085⟩), (true, ⟨false, 3709941221672313⟩), (true, ⟨false, 3555360337435966⟩), (true, ⟨false, 3478069895317793⟩), (true, ⟨false, 3458747284788249⟩)], [(false, ⟨false, 44929448096869980⟩), (false, ⟨false, 44612436517869660⟩), (false, ⟨false, 44453930728369500⟩), (false, ⟨false, 44374677833619420⟩), (false, ⟨false, 44335051386244380⟩), (false, ⟨false, 44315238162556860⟩), (false, ⟨false, 44305331550713100⟩), (false, ⟨false, 44300378244791220⟩), (false, ⟨false, 44297901591830280⟩), (false, ⟨false, 44296663265349810⟩), (true, ⟨false, 3445236553207044⟩), (true, ⟨false, 3438481187416442⟩), (true, ⟨false, 3436792345968791⟩), (false, ⟨false, 44058827185694540⟩), (false, ⟨false, 43999368165780722⟩), (false, ⟨false, 43969638655823813⟩), (false, ⟨false, 43954773900845359⟩), (false, ⟨false, 43947341523356132⟩), (false, ⟨false, 43943625334611518⟩), (false, ⟨false, 43941767240239211⟩), (false, ⟨false, 43940838193053058⟩), (true, ⟨false, 3329392585157266⟩), (true, ⟨false, 3322680100106545⟩), (true, ⟨false, 3321001978843865⟩), (true, ⟨false, 3320162918212525⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 46590858677293305⟩), (false, ⟨false, 36792524668935153⟩), (false, ⟨false, 34342941166845615⟩), (false, ⟨false, 34036743229084422⟩), (false, ⟨false, 33883644260203826⟩), (false, ⟨false, 33845369517983677⟩), (true, ⟨false, 33473133678076885⟩), (true, ⟨false, 23674799669718733⟩), (true, ⟨false, 21225216167629195⟩), (true, ⟨false, 20000424416584426⟩), (true, ⟨false, 19847325447703829⟩), (true, ⟨false, 19770775963263531⟩), (true, ⟨false, 19751638592153456⟩), (true, ⟨false, 19742069906598419⟩)], [], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_15 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_15 = true := by
  prawitz_kernel_rfl

private def pc_bn_p43_16 : ProbSlabCache :=
  { n := 14, pL := ⟨86, 200⟩, pU := ⟨87, 200⟩,
    massTbl := [(⟨false, 389473586040815⟩, ⟨false, 440603273295804⟩), (⟨false, 4198042723873572⟩, ⟨false, 4653388956562710⟩), (⟨false, 21008789029650422⟩, ⟨false, 22817933567706641⟩), (⟨false, 64699633471843916⟩, ⟨false, 68854115327114572⟩), (⟨false, 136985728390607096⟩, ⟨false, 142842090130373634⟩), (⟨false, 210933776459872466⟩, ⟨false, 215516135986179028⟩), (⟨false, 243600511752331734⟩, ⟨false, 243873522300149742⟩), (⟨false, 210256871356515984⟩, ⟨false, 214343813122155288⟩), (⟨false, 138787978680507156⟩, ⟨false, 144397546671894516⟩), (⟨false, 69799802143413342⟩, ⟨false, 74115554928937522⟩), (⟨false, 26327995545322471⟩, ⟨false, 28531209198307816⟩), (⟨false, 7222352844968716⟩, ⟨false, 7987820435246288⟩), (⟨false, 1362110404972135⟩, ⟨false, 1537478712093870⟩), (⟨false, 158085688026462⟩, ⟨false, 182111161269128⟩), (⟨false, 8518401735761⟩, ⟨false, 10014962724661⟩)],
    cumHiTbl := [⟨false, 440603273295804⟩, ⟨false, 5093992229858514⟩, ⟨false, 27911925797565155⟩, ⟨false, 96766041124679727⟩, ⟨false, 239608131255053361⟩, ⟨false, 455124267241232389⟩, ⟨false, 698997789541382131⟩, ⟨false, 909254660897901547⟩, ⟨false, 1048042639578411706⟩, ⟨false, 1117842441721827050⟩, ⟨false, 1144170437267150522⟩, ⟨false, 1151392790112119602⟩, ⟨false, 1152754900517091919⟩, ⟨false, 1152912986205118395⟩, ⟨false, 1152921504606854158⟩],
    cdfMidTbl := [⟨⟨false, 414306609717327⟩, ⟨false, 414306609717329⟩⟩, ⟨⟨false, 4834793872868727⟩, ⟨false, 4834793872868743⟩⟩, ⟨⟨false, 26732758310814687⟩, ⟨false, 26732758310814885⟩⟩, ⟨⟨false, 93487786465258043⟩, ⟨false, 93487786465258605⟩⟩, ⟨⟨false, 233393974326387733⟩, ⟨false, 233393974326389296⟩⟩, ⟨⟨false, 446643053621325419⟩, ⟨false, 446643053621328984⟩⟩, ⟨⟨false, 690423388762452203⟩, ⟨false, 690423388762458771⟩⟩, ⟨⟨false, 902753145738741155⟩, ⟨false, 902753145738751155⟩⟩, ⟨⟨false, 1044345290947045946⟩, ⟨false, 1044345290947058949⟩⟩, ⟨⟨false, 1116284912447889042⟩, ⟨false, 1116284912447904047⟩⟩, ⟨⟨false, 1143698028129928129⟩, ⟨false, 1143698028129944135⟩⟩, ⟨⟨false, 1151295095030997593⟩, ⟨false, 1151295095031014327⟩⟩, ⟨⟨false, 1152742553812809272⟩, ⟨false, 1152742553812826188⟩⟩, ⟨⟨false, 1152912266025112500⟩, ⟨false, 1152912266025129444⟩⟩, ⟨⟨false, 1152921504606839517⟩, ⟨false, 1152921504606856462⟩⟩] }

private theorem pc_bn_p43_16_eq :
    pc_bn_p43_16 = buildProbSlabCache spec_bn_p43.n ⟨86, 200⟩ ⟨87, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p43_17 : ProbSlabCache :=
  { n := 14, pL := ⟨87, 200⟩, pU := ⟨88, 200⟩,
    massTbl := [(⟨false, 343899954154267⟩, ⟨false, 389473586040817⟩), (⟨false, 3782899495696930⟩, ⟨false, 4198042723873586⟩), (⟨false, 19319808138737925⟩, ⟨false, 21008789029650513⟩), (⟨false, 60719397007461920⟩, ⟨false, 64699633471844280⟩), (⟨false, 131197268533980649⟩, ⟨false, 136985728390608097⟩), (⟨false, 206167136267682590⟩, ⟨false, 210933776459874468⟩), (⟨false, 242982696315484125⟩, ⟨false, 243600511752334737⟩), (⟨false, 214343813122151856⟩, ⟨false, 218188543630234320⟩), (⟨false, 144397546671891513⟩, ⟨false, 150004623745784808⟩), (⟨false, 74115554928935520⟩, ⟨false, 78573850533506328⟩), (⟨false, 28531209198306815⟩, ⟨false, 30868298423877915⟩), (⟨false, 7987820435245924⟩, ⟨false, 8819513835393716⟩), (⟨false, 1537478712093779⟩, ⟨false, 1732404503380915⟩), (⟨false, 182111161269100⟩, ⟨false, 209411533375716⟩), (⟨false, 10014962724660⟩, ⟨false, 11752688097617⟩)],
    cumHiTbl := [⟨false, 389473586040817⟩, ⟨false, 4587516309914403⟩, ⟨false, 25596305339564916⟩, ⟨false, 90295938811409196⟩, ⟨false, 227281667202017293⟩, ⟨false, 438215443661891761⟩, ⟨false, 681815955414226498⟩, ⟨false, 896159768536381786⟩, ⟨false, 1040557315208276302⟩, ⟨false, 1114672870137213824⟩, ⟨false, 1143204079335521640⟩, ⟨false, 1151191899770767928⟩, ⟨false, 1152729378482861798⟩, ⟨false, 1152911489644130926⟩, ⟨false, 1152921504606855587⟩],
    cdfMidTbl := [⟨⟨false, 366028679279375⟩, ⟨false, 366028679279377⟩⟩, ⟨⟨false, 4351674298099233⟩, ⟨false, 4351674298099263⟩⟩, ⟨⟨false, 24501327148799606⟩, ⟨false, 24501327148799818⟩⟩, ⟨⟨false, 87189136017645130⟩, ⟨false, 87189136017646070⟩⟩, ⟨⟨false, 221271393876008945⟩, ⟨false, 221271393876011887⟩⟩, ⟨⟨false, 429843794989018879⟩, ⟨false, 429843794989025825⟩⟩, ⟨⟨false, 673178262954196468⟩, ⟨false, 673178262954209420⟩⟩, ⟨⟨false, 889475567812131340⟩, ⟨false, 889475567812151156⟩⟩, ⟨⟨false, 1036677900284891905⟩, ⟨false, 1036677900284917727⟩⟩, ⟨⟨false, 1113005035641137679⟩, ⟨false, 1113005035641167505⟩⟩, ⟨⟨false, 1142687810501899702⟩, ⟨false, 1142687810501931530⟩⟩, ⟨⟨false, 1151082938745347466⟩, ⟨false, 1151082938745380022⟩⟩, ⟨⟨false, 1152715324792684511⟩, ⟨false, 1152715324792717249⟩⟩, ⟨⟨false, 1152910653037665009⟩, ⟨false, 1152910653037697775⟩⟩, ⟨⟨false, 1152921504606830592⟩, ⟨false, 1152921504606863360⟩⟩] }

private theorem pc_bn_p43_17_eq :
    pc_bn_p43_17 = buildProbSlabCache spec_bn_p43.n ⟨87, 200⟩ ⟨88, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p43_18 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51261888624106624⟩), (false, ⟨false, 44761256986367411⟩), (false, ⟨false, 43948678031650009⟩), (false, ⟨false, 43542388554291308⟩), (false, ⟨false, 43440816184951632⟩), (false, ⟨false, 43428119638784172⟩), (true, ⟨false, 39123395904190350⟩), (true, ⟨false, 32622764266451137⟩), (true, ⟨false, 29372448447581530⟩), (true, ⟨false, 29169303708902179⟩), (true, ⟨false, 29067731339562504⟩), (true, ⟨false, 29055034793395044⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51450696944947043⟩), (false, ⟨false, 44959370658641889⟩), (false, ⟨false, 44147954872853744⟩), (false, ⟨false, 43742246979959672⟩), (false, ⟨false, 43539393033512636⟩), (false, ⟨false, 43437966060289118⟩), (false, ⟨false, 43387252573677359⟩), (false, ⟨false, 43374574202024419⟩), (true, ⟨false, 38934587583349932⟩), (true, ⟨false, 32443261297044778⟩), (true, ⟨false, 29197598153892201⟩), (true, ⟨false, 28791890260998128⟩), (true, ⟨false, 28741176774386369⟩), (true, ⟨false, 28715820031080489⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63059725442283606⟩), (false, ⟨false, 51775505716574555⟩), (false, ⟨false, 51422873850146147⟩), (false, ⟨false, 51246557916931943⟩), (false, ⟨false, 51224518425280167⟩), (false, ⟨false, 51213498679454279⟩), (true, ⟨false, 22568439451418101⟩), (true, ⟨false, 11284219725709050⟩), (true, ⟨false, 8463164794281787⟩), (true, ⟨false, 7757901061424971⟩), (true, ⟨false, 7669743094817869⟩), (true, ⟨false, 7625664111514318⟩)], [(false, ⟨false, 50543360386417480⟩), (false, ⟨false, 50375825813158280⟩), (false, ⟨false, 50292058526528680⟩), (false, ⟨false, 50250174883213880⟩), (false, ⟨false, 50229233061556480⟩), (false, ⟨false, 50218762150727780⟩), (false, ⟨false, 50213526695313430⟩), (false, ⟨false, 50211153101391445⟩)], (.ownSingle 11)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 48841980933399549⟩), (false, ⟨false, 43380033365193912⟩), (false, ⟨false, 40649059581091093⟩), (false, ⟨false, 39283572689039684⟩), (false, ⟨false, 38600829243013979⟩), (false, ⟨false, 38259457520001127⟩), (false, ⟨false, 38174114589247914⟩), (false, ⟨false, 38131443123871307⟩), (false, ⟨false, 38110107391183004⟩), (true, ⟨false, 35724255934183129⟩), (true, ⟨false, 24800360797771855⟩), (true, ⟨false, 24117617351746150⟩), (true, ⟨false, 23776245628733297⟩), (true, ⟨false, 23605559767226871⟩), (true, ⟨false, 23520216836473658⟩), (true, ⟨false, 23498881103785354⟩), (true, ⟨false, 23488213237441202⟩)], [], (.ownSingle 10)⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 49309328143583313⟩), (false, ⟨false, 43739134740684417⟩), (false, ⟨false, 40954038039234969⟩), (false, ⟨false, 39561489688510245⟩), (false, ⟨false, 38865215513147883⟩), (false, ⟨false, 38517078425466702⟩), (false, ⟨false, 38343009881626112⟩), (false, ⟨false, 38255975609705817⟩), (false, ⟨false, 38212458473745669⟩), (false, ⟨false, 38190699905765595⟩), (true, ⟨false, 36318836750118394⟩), (true, ⟨false, 25178449944320603⟩), (true, ⟨false, 23785901593595879⟩), (true, ⟨false, 23698867321675583⟩), (true, ⟨false, 23677108753695509⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49510719470138746⟩), (false, ⟨false, 38390229589037557⟩), (false, ⟨false, 38216471934645350⟩), (false, ⟨false, 38173032521047298⟩), (false, ⟨false, 38151312814248272⟩), (true, ⟨false, 36117445423562960⟩), (true, ⟨false, 24996955542461771⟩), (true, ⟨false, 23606894307324122⟩), (true, ⟨false, 23433136652931915⟩), (true, ⟨false, 23346257825735812⟩), (true, ⟨false, 23324538118936786⟩), (true, ⟨false, 23313678265537273⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p43_18 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_18 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_19 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50882066850139069⟩), (false, ⟨false, 44590487163453464⟩), (false, ⟨false, 43017592241782063⟩), (false, ⟨false, 42231144780946362⟩), (false, ⟨false, 42034532915737437⟩), (false, ⟨false, 41936226983132974⟩), (false, ⟨false, 41887074016830743⟩), (true, ⟨false, 37987263275350786⟩), (true, ⟨false, 31695683588665181⟩), (true, ⟨false, 28549893745322379⟩), (true, ⟨false, 27763446284486678⟩), (true, ⟨false, 27370222554068828⟩), (true, ⟨false, 27173610688859903⟩), (true, ⟨false, 27124457722557671⟩), (true, ⟨false, 27112169480982113⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49878766801592710⟩), (false, ⟨false, 43896709181966183⟩), (false, ⟨false, 40905680372152920⟩), (false, ⟨false, 40157923169699604⟩), (false, ⟨false, 39784044568472946⟩), (false, ⟨false, 39690574918166281⟩), (false, ⟨false, 39667207505589615⟩), (false, ⟨false, 39655523799301282⟩), (true, ⟨false, 36603992727059684⟩), (true, ⟨false, 30621935107433157⟩), (true, ⟨false, 27630906297619894⟩), (true, ⟨false, 26135391892713262⟩), (true, ⟨false, 25387634690259946⟩), (true, ⟨false, 25013756089033288⟩), (true, ⟨false, 24826816788419959⟩), (true, ⟨false, 24780081963266627⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62704819434714298⟩), (false, ⟨false, 51964602280639594⟩), (false, ⟨false, 49279547992120918⟩), (false, ⟨false, 48943916206056083⟩), (false, ⟨false, 48860008259539874⟩), (false, ⟨false, 48818054286281770⟩), (false, ⟨false, 48797077299652718⟩), (false, ⟨false, 48786588806338192⟩), (true, ⟨false, 21480434308149408⟩), (true, ⟨false, 10740217154074704⟩), (true, ⟨false, 5370108577037352⟩), (true, ⟨false, 5328154603779247⟩), (true, ⟨false, 5307177617150195⟩)], [(false, ⟨false, 47841313346366529⟩), (false, ⟨false, 47604994481373613⟩), (false, ⟨false, 47486835048877155⟩), (false, ⟨false, 47457295190753040⟩), (false, ⟨false, 47442525261690983⟩), (false, ⟨false, 47435140297159954⟩), (false, ⟨false, 47431447814894440⟩), (false, ⟨false, 47429601573761683⟩), (false, ⟨false, 47426571682918325⟩), (false, ⟨false, 47425056737496646⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 46658465660284529⟩), (false, ⟨false, 37070694538997227⟩), (false, ⟨false, 34673751758675401⟩), (false, ⟨false, 33475280368514488⟩), (false, ⟨false, 33175662520974260⟩), (false, ⟨false, 33100758059089203⟩), (false, ⟨false, 33063305828146674⟩), (false, ⟨false, 33044579712675410⟩), (false, ⟨false, 33035216654939778⟩), (true, ⟨false, 32739062491680595⟩), (true, ⟨false, 23151291370393293⟩), (true, ⟨false, 20754348590071467⟩), (true, ⟨false, 19555877199910554⟩), (true, ⟨false, 18956641504830098⟩), (true, ⟨false, 18657023657289870⟩), (true, ⟨false, 18507214733519756⟩), (true, ⟨false, 18432310271634699⟩), (true, ⟨false, 18394858040692170⟩), (true, ⟨false, 18376131925220906⟩), (true, ⟨false, 18366768867485274⟩)], [(false, ⟨false, 32991839364023919⟩), (false, ⟨false, 32970150718565990⟩), (false, ⟨false, 32959306395837025⟩), (false, ⟨false, 32953884234472543⟩), (false, ⟨false, 32951173153790302⟩), (false, ⟨false, 32949817613449181⟩), (false, ⟨false, 32939140085723127⟩), (false, ⟨false, 32936470703791613⟩), (false, ⟨false, 32935136012825856⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 49052328455733820⟩), (false, ⟨false, 38267625936721873⟩), (false, ⟨false, 37930603983002749⟩), (false, ⟨false, 37762093006143187⟩), (false, ⟨false, 37677837517713406⟩), (false, ⟨false, 37635709773498516⟩), (false, ⟨false, 37614645901391071⟩), (true, ⟨false, 35132925287129886⟩), (true, ⟨false, 24348222768117939⟩), (true, ⟨false, 23000134953241445⟩), (true, ⟨false, 22663112999522321⟩), (true, ⟨false, 22494602022662759⟩), (true, ⟨false, 22410346534232978⟩), (true, ⟨false, 22389282662125533⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p43_19 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_19 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_20 : SlimCountTreeJ := .split 0 t_bn_p43_18 t_bn_p43_19

private theorem ok_bn_p43_20 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_20 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_16_eq pc_bn_p43_17_eq ok_bn_p43_18 ok_bn_p43_19

private def t_bn_p43_21 : SlimCountTreeJ := .split 3 t_bn_p43_15 t_bn_p43_20

private theorem ok_bn_p43_21 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_15 ok_bn_p43_20

private def t_bn_p43_22 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 32904078181468762⟩), (false, ⟨false, 28052332468673696⟩), (false, ⟨false, 25626459612276163⟩), (false, ⟨false, 24413523184077397⟩), (false, ⟨false, 23807054969978014⟩), (false, ⟨false, 23503820862928322⟩), (false, ⟨false, 23428012336165899⟩), (true, ⟨false, 47159914173901428⟩), (true, ⟨false, 37456422748311297⟩), (true, ⟨false, 37446946682465994⟩)], [], (.ownSingle 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 19217297685644220⟩), (false, ⟨false, 14412973264233165⟩), (false, ⟨false, 13211892158880401⟩), (false, ⟨false, 12611351606204019⟩), (false, ⟨false, 12573817821661745⟩), (false, ⟨false, 12564434375526176⟩), (true, ⟨false, 60846694669725970⟩), (true, ⟨false, 58444532459020442⟩), (true, ⟨false, 57243451353667678⟩), (true, ⟨false, 57168383784583130⟩), (true, ⟨false, 57130850000040856⟩)], [(true, ⟨false, 56888639796666494⟩), (true, ⟨false, 56767534694979313⟩), (true, ⟨false, 56706982144135723⟩), (true, ⟨false, 56691844006424825⟩), (true, ⟨false, 56684274937569376⟩), (true, ⟨false, 56680490403141652⟩)], (.ownSingle 8)⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29770344445694631⟩), (false, ⟨false, 21755903077274796⟩), (false, ⟨false, 17748682393064879⟩), (false, ⟨false, 17686069569874099⟩), (false, ⟨false, 17678242966975251⟩), (true, ⟨false, 43155923235051654⟩), (true, ⟨false, 35141481866631819⟩), (true, ⟨false, 31134261182421902⟩), (true, ⟨false, 30883809889658782⟩), (true, ⟨false, 30852503478063392⟩)], [(false, ⟨false, 17555218552658991⟩), (false, ⟨false, 17524462449079926⟩), (false, ⟨false, 17509084397290393⟩), (false, ⟨false, 17501395371395627⟩), (false, ⟨false, 17497550858448244⟩), (false, ⟨false, 17495628601974552⟩), (false, ⟨false, 17494667473737706⟩), (false, ⟨false, 17492834853735321⟩), (false, ⟨false, 17491918543734129⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 16117853466714153⟩), (false, ⟨false, 12088390100035614⟩), (false, ⟨false, 10073658416696345⟩), (false, ⟨false, 9066292575026710⟩), (false, ⟨false, 8562609654191893⟩), (false, ⟨false, 8310768193774484⟩), (false, ⟨false, 8279288011222308⟩), (false, ⟨false, 8263547919946220⟩), (false, ⟨false, 8255677874308176⟩), (true, ⟨false, 56808414214032131⟩), (true, ⟨false, 52778950847353592⟩), (true, ⟨false, 51771585005683957⟩), (true, ⟨false, 51267902084849140⟩), (true, ⟨false, 51141981354640435⟩), (true, ⟨false, 51110501172088259⟩), (true, ⟨false, 51094761080812171⟩), (true, ⟨false, 51086891035174127⟩)], [(true, ⟨false, 50762005713678622⟩), (true, ⟨false, 50599563052930869⟩), (true, ⟨false, 50518341722556993⟩), (true, ⟨false, 50477731057370055⟩), (true, ⟨false, 50457425724776586⟩), (true, ⟨false, 50447273058479851⟩), (true, ⟨false, 50442196725331484⟩), (true, ⟨false, 50439658558757300⟩), (true, ⟨false, 50363493732105430⟩), (true, ⟨false, 50344452525442462⟩), (true, ⟨false, 50334931922110978⟩), (true, ⟨false, 50332551771278107⟩)], (.ownSingle 7)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p43_22 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_22 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_23 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p43_23 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_24 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p43_24 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_24 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_25 : SlimCountTreeJ := .split 3 t_bn_p43_23 t_bn_p43_24

private theorem ok_bn_p43_25 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_23 ok_bn_p43_24

private def t_bn_p43_26 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 34996719041039195⟩), (false, ⟨false, 29626108597277862⟩), (false, ⟨false, 26940803375397196⟩), (false, ⟨false, 26269477069927029⟩), (false, ⟨false, 26185561281743258⟩), (false, ⟨false, 26164582334697315⟩), (true, ⟨false, 49558568052090955⟩), (true, ⟨false, 44187957608329622⟩), (true, ⟨false, 41502652386448956⟩), (true, ⟨false, 40831326080978789⟩), (true, ⟨false, 40663494504611247⟩), (true, ⟨false, 40579578716427476⟩), (true, ⟨false, 40558599769381533⟩), (true, ⟨false, 40548110295858562⟩)], [], (.ownSingle 9)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34122445559875499⟩), (false, ⟨false, 29000551633398670⟩), (false, ⟨false, 26439604670160255⟩), (false, ⟨false, 25159131188541048⟩), (false, ⟨false, 24839012818136246⟩), (false, ⟨false, 24678953632933845⟩), (false, ⟨false, 24638938836633244⟩), (false, ⟨false, 24628935137558094⟩), (true, ⟨false, 48240507028628482⟩), (true, ⟨false, 43118613102151653⟩), (true, ⟨false, 40557666138913238⟩), (true, ⟨false, 39277192657294031⟩), (true, ⟨false, 38636955916484427⟩), (true, ⟨false, 38596941120183826⟩), (true, ⟨false, 38576933722033526⟩), (true, ⟨false, 38566930022958376⟩)], [], (.ownSingle 9)⟩, [], [4], 2, true⟩)) (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 32634532087918347⟩), (false, ⟨false, 23557057436455887⟩), (false, ⟨false, 21287688773590272⟩), (false, ⟨false, 20153004442157464⟩), (false, ⟨false, 19869333359299262⟩), (false, ⟨false, 19727497817870161⟩), (true, ⟨false, 48236513171188091⟩), (true, ⟨false, 39159038519725631⟩), (true, ⟨false, 36889669856860016⟩), (true, ⟨false, 35754985525427208⟩), (true, ⟨false, 35187643359710804⟩), (true, ⟨false, 35045807818281703⟩), (true, ⟨false, 35028078375603065⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 32872275414149835⟩), (false, ⟨false, 23740532271700731⟩), (false, ⟨false, 21457596486088455⟩), (false, ⟨false, 20316128593282317⟩), (false, ⟨false, 20173445106681549⟩), (false, ⟨false, 20102103363381165⟩), (true, ⟨false, 47998769844956603⟩), (true, ⟨false, 38867026702507499⟩), (true, ⟨false, 36584090916895223⟩), (true, ⟨false, 35442623024089085⟩), (true, ⟨false, 35157256050887550⟩), (true, ⟨false, 35014572564286783⟩), (true, ⟨false, 34978901692636591⟩), (true, ⟨false, 34961066256811495⟩), (true, ⟨false, 34952148538898947⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_26 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_26 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_27 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 17337910828070062⟩), (false, ⟨false, 8668955414035031⟩), (false, ⟨false, 8127145700657841⟩), (false, ⟨false, 7991693272313543⟩), (false, ⟨false, 7923967058141394⟩), (false, ⟨false, 7890103951055320⟩), (false, ⟨false, 7873172397512283⟩), (false, ⟨false, 7864706620740764⟩), (true, ⟨false, 62460256630464821⟩), (true, ⟨false, 58125778923447305⟩), (true, ⟨false, 55958540069938547⟩), (true, ⟨false, 55416730356561357⟩), (true, ⟨false, 55145825499872762⟩), (true, ⟨false, 55078099285700613⟩), (true, ⟨false, 55061167732157576⟩), (true, ⟨false, 55052701955386057⟩)], [(true, ⟨false, 54742378325605078⟩), (true, ⟨false, 54587216510714589⟩), (true, ⟨false, 54509635603269344⟩), (true, ⟨false, 54470845149546722⟩), (true, ⟨false, 54451449922685411⟩), (true, ⟨false, 54441752309254755⟩), (true, ⟨false, 54436903502539427⟩), (true, ⟨false, 54434479099181763⟩), (true, ⟨false, 54398103578491188⟩), (true, ⟨false, 54379915818145901⟩), (true, ⟨false, 54375368878059579⟩), (true, ⟨false, 54373095408016418⟩)], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 20366777802211116⟩), (false, ⟨false, 15275083351658337⟩), (false, ⟨false, 14002159739020142⟩), (false, ⟨false, 13843044287440367⟩), (false, ⟨false, 13763486561650480⟩), (false, ⟨false, 13743597130203008⟩), (false, ⟨false, 13733652414479272⟩), (true, ⟨false, 61996174786292866⟩), (true, ⟨false, 59450327561016476⟩), (true, ⟨false, 58813865754697378⟩), (true, ⟨false, 58654750303117603⟩), (true, ⟨false, 58575192577327716⟩), (true, ⟨false, 58535413714432772⟩), (true, ⟨false, 58515524282985300⟩)], [(true, ⟨false, 58251678543939932⟩), (true, ⟨false, 58218697826559261⟩), (true, ⟨false, 58202207467868925⟩), (true, ⟨false, 58193962288523757⟩), (true, ⟨false, 58189839698851173⟩), (true, ⟨false, 58181753545181851⟩), (true, ⟨false, 58177710468347190⟩)], .fast⟩, [], [6], 4, true⟩)) (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p43_27 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_27 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_28 : SlimCountTreeJ := .split 2 t_bn_p43_26 t_bn_p43_27

private theorem ok_bn_p43_28 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_26 ok_bn_p43_27

private def t_bn_p43_29 : SlimCountTreeJ := .split 1 t_bn_p43_25 t_bn_p43_28

private theorem ok_bn_p43_29 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_25 ok_bn_p43_28

private def t_bn_p43_30 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 28068884160549639⟩), (false, ⟨false, 27191731530532462⟩), (false, ⟨false, 26753155215523874⟩), (false, ⟨false, 26533867058019580⟩), (false, ⟨false, 26479045018643506⟩), (false, ⟨false, 26465339508799487⟩), (true, ⟨false, 77205437082972843⟩), (true, ⟨false, 70188216042835433⟩), (true, ⟨false, 68433910782801080⟩), (true, ⟨false, 67556758152783904⟩), (true, ⟨false, 67118181837775316⟩), (true, ⟨false, 66898893680271022⟩), (true, ⟨false, 66789249601518875⟩), (true, ⟨false, 66761838581830838⟩)], [(true, ⟨false, 66754109156113142⟩)], .fast⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p43_30 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_30 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_31 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 33005974681304051⟩), (false, ⟨false, 28189846438191778⟩), (false, ⟨false, 25781782316635642⟩), (false, ⟨false, 24577750255857574⟩), (false, ⟨false, 23975734225468540⟩), (false, ⟨false, 23674726210274023⟩), (false, ⟨false, 23524222202676764⟩), (false, ⟨false, 23448970198878135⟩), (false, ⟨false, 23411344196978820⟩), (true, ⟨false, 46391553470661074⟩), (true, ⟨false, 36759296984436529⟩), (true, ⟨false, 36684044980637899⟩), (true, ⟨false, 36646418978738584⟩)], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 32380473070341671⟩), (false, ⟨false, 23560465856957662⟩), (false, ⟨false, 19150462250265658⟩), (false, ⟨false, 19116009097088376⟩), (false, ⟨false, 19098782520499735⟩), (false, ⟨false, 19090169232205415⟩), (true, ⟨false, 47036409278218461⟩), (true, ⟨false, 38216402064834452⟩), (true, ⟨false, 33806398458142448⟩), (true, ⟨false, 33530773232724197⟩), (true, ⟨false, 33513546656135556⟩)], [(false, ⟨false, 19073178175218572⟩), (false, ⟨false, 19064682646725150⟩), (false, ⟨false, 19060434882478439⟩), (false, ⟨false, 19058311000355084⟩), (false, ⟨false, 19057249059293406⟩), (false, ⟨false, 19055141251473230⟩), (false, ⟨false, 19054087347563142⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 31437089963970421⟩), (false, ⟨false, 23155870511103837⟩), (false, ⟨false, 19015260784670545⟩), (false, ⟨false, 17980108353062222⟩), (false, ⟨false, 17462532137258060⟩), (false, ⟨false, 17203744029355979⟩), (false, ⟨false, 17139047002380459⟩), (false, ⟨false, 17122872745636579⟩), (true, ⟨false, 45627125153817440⟩), (true, ⟨false, 37345905700950856⟩), (true, ⟨false, 33205295974517564⟩), (true, ⟨false, 32170143542909241⟩), (true, ⟨false, 31652567327105079⟩), (true, ⟨false, 31393779219202998⟩), (true, ⟨false, 31264385165251958⟩), (true, ⟨false, 31199688138276438⟩), (true, ⟨false, 31167339624788678⟩), (true, ⟨false, 31151165368044798⟩)], [(false, ⟨false, 16841845034711663⟩), (false, ⟨false, 16701331179249205⟩), (false, ⟨false, 16631074251517976⟩), (false, ⟨false, 16595945787652361⟩), (false, ⟨false, 16578381555719554⟩), (false, ⟨false, 16569599439753150⟩), (false, ⟨false, 16565208381769948⟩), (false, ⟨false, 16563012852778347⟩), (false, ⟨false, 16561915088282547⟩), (false, ⟨false, 16561366206034647⟩), (true, ⟨false, 30890355478049732⟩), (true, ⟨false, 30759950533052199⟩), (true, ⟨false, 30694748060553432⟩), (true, ⟨false, 30662146824304049⟩), (true, ⟨false, 30645846206179357⟩), (true, ⟨false, 30637695897117011⟩), (true, ⟨false, 30633620742585838⟩), (true, ⟨false, 30631583165320252⟩), (true, ⟨false, 30630564376687459⟩), (true, ⟨false, 30630054982371062⟩), (false, ⟨false, 16455946509297309⟩), (false, ⟨false, 16403236660928640⟩), (false, ⟨false, 16376881736744306⟩), (false, ⟨false, 16363704274652139⟩), (false, ⟨false, 16357115543606055⟩), (false, ⟨false, 16353821178083013⟩), (false, ⟨false, 16352173995321492⟩), (false, ⟨false, 16351350403940732⟩), (false, ⟨false, 16350938608250352⟩), (true, ⟨false, 30532219436478137⟩), (true, ⟨false, 30507760550004906⟩), (true, ⟨false, 30495531106768290⟩), (true, ⟨false, 30492473745959136⟩), (true, ⟨false, 30490945065554559⟩), (true, ⟨false, 30490562895453414⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_31 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_31 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_32 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p43_32 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_32 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_33 : SlimCountTreeJ := .split 2 t_bn_p43_31 t_bn_p43_32

private theorem ok_bn_p43_33 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_33 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_31 ok_bn_p43_32

private def t_bn_p43_34 : SlimCountTreeJ := .split 1 t_bn_p43_30 t_bn_p43_33

private theorem ok_bn_p43_34 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_30 ok_bn_p43_33

private def t_bn_p43_35 : SlimCountTreeJ := .split 0 t_bn_p43_29 t_bn_p43_34

private theorem ok_bn_p43_35 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_35 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_16_eq pc_bn_p43_17_eq ok_bn_p43_29 ok_bn_p43_34

private def t_bn_p43_36 : SlimCountTreeJ := .split 3 t_bn_p43_22 t_bn_p43_35

private theorem ok_bn_p43_36 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_22 ok_bn_p43_35

private def t_bn_p43_37 : SlimCountTreeJ := .split 2 t_bn_p43_21 t_bn_p43_36

private theorem ok_bn_p43_37 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_21 ok_bn_p43_36

private def t_bn_p43_38 : SlimCountTreeJ := .split 1 t_bn_p43_14 t_bn_p43_37

private theorem ok_bn_p43_38 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_14 ok_bn_p43_37

private def t_bn_p43_39 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p43_39 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_40 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p43_40 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1487052, 16000000⟩, lamU := ⟨1858815, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_41 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55556648506996659⟩), (false, ⟨false, 46297207089163882⟩), (false, ⟨false, 41667486380247494⟩), (false, ⟨false, 40510056203018397⟩), (false, ⟨false, 40220698658711122⟩), (false, ⟨false, 40148359272634303⟩), (false, ⟨false, 40112189579595894⟩), (true, ⟨false, 86137760596417227⟩), (true, ⟨false, 81508039887500838⟩), (true, ⟨false, 79193179533042644⟩), (true, ⟨false, 78035749355813547⟩), (true, ⟨false, 77457034267198998⟩), (true, ⟨false, 77167676722891724⟩), (true, ⟨false, 77131507029853314⟩), (true, ⟨false, 77113422183334109⟩)], [(true, ⟨false, 77102061756065087⟩)], .fast⟩, [], [6], 5, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p43_41 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1858815, 16000000⟩, lamU := ⟨2230578, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_41 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_42 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p43_42 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1858815, 16000000⟩, lamU := ⟨2230578, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_43 : SlimCountTreeJ := .split 3 t_bn_p43_41 t_bn_p43_42

private theorem ok_bn_p43_43 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1858815, 16000000⟩, lamU := ⟨2230578, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1858815, 16000000⟩, lamU := ⟨2230578, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1858815, 16000000⟩, lamU := ⟨2230578, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_41 ok_bn_p43_42

private def t_bn_p43_44 : SlimCountTreeJ := .split 1 t_bn_p43_40 t_bn_p43_43

private theorem ok_bn_p43_44 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1487052, 16000000⟩, lamU := ⟨1858815, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1858815, 16000000⟩, lamU := ⟨2230578, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_40 ok_bn_p43_43

private def t_bn_p43_45 : SlimCountTreeJ := .split 2 t_bn_p43_39 t_bn_p43_44

private theorem ok_bn_p43_45 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_39 ok_bn_p43_44

private def t_bn_p43_46 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p43_46 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_46 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_47 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p43_47 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1487052, 16000000⟩, lamU := ⟨1858815, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_47 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_48 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p43_48 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1858815, 16000000⟩, lamU := ⟨2230578, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_48 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_49 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p43_49 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1858815, 16000000⟩, lamU := ⟨2230578, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_50 : SlimCountTreeJ := .split 3 t_bn_p43_48 t_bn_p43_49

private theorem ok_bn_p43_50 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1858815, 16000000⟩, lamU := ⟨2230578, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1858815, 16000000⟩, lamU := ⟨2230578, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1858815, 16000000⟩, lamU := ⟨2230578, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_48 ok_bn_p43_49

private def t_bn_p43_51 : SlimCountTreeJ := .split 1 t_bn_p43_47 t_bn_p43_50

private theorem ok_bn_p43_51 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1487052, 16000000⟩, lamU := ⟨1858815, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1858815, 16000000⟩, lamU := ⟨2230578, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_47 ok_bn_p43_50

private def t_bn_p43_52 : SlimCountTreeJ := .split 2 t_bn_p43_46 t_bn_p43_51

private theorem ok_bn_p43_52 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_46 ok_bn_p43_51

private def t_bn_p43_53 : SlimCountTreeJ := .split 0 t_bn_p43_45 t_bn_p43_52

private theorem ok_bn_p43_53 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_53 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_16_eq pc_bn_p43_17_eq ok_bn_p43_45 ok_bn_p43_52

private def t_bn_p43_54 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.leafRhoFloor ⟨100476097, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) (.split 2 (.leafRhoFloor ⟨106934993, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 86069810535414090⟩), (false, ⟨false, 79921966925741655⟩), (false, ⟨false, 76848045120905437⟩), (false, ⟨false, 76079564669696382⟩), (false, ⟨false, 75695324444091855⟩), (false, ⟨false, 75599264387690723⟩), (false, ⟨false, 75551234359490157⟩), (false, ⟨false, 75527219345389874⟩), (true, ⟨false, 101875195481928446⟩), (true, ⟨false, 98801273677092228⟩), (true, ⟨false, 97264312774674119⟩), (true, ⟨false, 96880072549069592⟩), (true, ⟨false, 96856057534969309⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)))))

private theorem ok_bn_p43_54 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_54 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_55 : SlimCountTreeJ := .split 3 t_bn_p43_53 t_bn_p43_54

private theorem ok_bn_p43_55 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_55 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_53 ok_bn_p43_54

private def t_bn_p43_56 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53228581243164395⟩), (false, ⟨false, 51357195143650403⟩), (false, ⟨false, 51123271881211154⟩), (false, ⟨false, 51006310249991529⟩), (false, ⟨false, 50947829434381717⟩), (false, ⟨false, 50918589026576811⟩), (false, ⟨false, 50903968822674358⟩), (true, ⟨false, 41913822919727848⟩), (true, ⟨false, 38171050720699865⟩), (true, ⟨false, 37235357670942869⟩), (true, ⟨false, 36767511146064371⟩), (true, ⟨false, 36650549514844746⟩), (true, ⟨false, 36621309107039840⟩), (true, ⟨false, 36606688903137387⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49372944946459063⟩), (false, ⟨false, 43778256374988547⟩), (false, ⟨false, 40980912089253289⟩), (false, ⟨false, 39582239946385660⟩), (false, ⟨false, 39232571910668753⟩), (false, ⟨false, 39145154901739526⟩), (false, ⟨false, 39101446397274912⟩), (false, ⟨false, 39090519271158758⟩), (true, ⟨false, 36255219947242643⟩), (true, ⟨false, 25065842804301612⟩), (true, ⟨false, 24366506732867797⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53575458904928628⟩), (false, ⟨false, 51708818802183993⟩), (false, ⟨false, 50775498750811675⟩), (false, ⟨false, 50717166247600905⟩), (true, ⟨false, 41566945257963615⟩), (true, ⟨false, 37833665052474345⟩), (true, ⟨false, 35967024949729710⟩), (true, ⟨false, 35908692446518940⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49773784031152820⟩), (false, ⟨false, 44201068877792096⟩), (false, ⟨false, 41414711301111734⟩), (false, ⟨false, 40021532512771553⟩), (false, ⟨false, 39324943118601463⟩), (false, ⟨false, 38976648421516418⟩), (false, ⟨false, 38954880002948602⟩), (true, ⟨false, 35854380862548886⟩), (true, ⟨false, 24708950555827439⟩), (true, ⟨false, 24012361161657348⟩), (true, ⟨false, 23664066464572303⟩), (true, ⟨false, 23576992790301041⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p43_56 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_57 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61825146392666228⟩), (false, ⟨false, 51158216191765866⟩), (false, ⟨false, 49824849916653320⟩), (false, ⟨false, 49158166779097047⟩), (false, ⟨false, 48824825210318911⟩), (false, ⟨false, 48741489818124377⟩), (true, ⟨false, 21333860401800723⟩), (true, ⟨false, 10666930200900361⟩), (true, ⟨false, 8000197650675270⟩), (true, ⟨false, 6666831375562725⟩), (true, ⟨false, 6000148238006452⟩), (true, ⟨false, 5833477453617384⟩), (true, ⟨false, 5791809757520117⟩), (true, ⟨false, 5770975909471483⟩)], [(false, ⟨false, 48225852078920697⟩), (false, ⟨false, 47968033209318857⟩), (false, ⟨false, 47839123774517937⟩), (false, ⟨false, 47774669057117477⟩), (false, ⟨false, 47742441698417247⟩), (false, ⟨false, 47726328019067132⟩), (false, ⟨false, 47718271179392075⟩), (false, ⟨false, 47714242759554546⟩), (false, ⟨false, 47712228549635782⟩), (false, ⟨false, 47599401322154996⟩), (false, ⟨false, 47542987708414603⟩), (false, ⟨false, 47514780901544406⟩), (false, ⟨false, 47500677498109308⟩), (false, ⟨false, 47493625796391759⟩), (false, ⟨false, 47490099945532984⟩), (false, ⟨false, 47488337020103597⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48138365896841686⟩), (false, ⟨false, 37566278278709344⟩), (false, ⟨false, 36905522802576072⟩), (false, ⟨false, 36822928368059413⟩), (false, ⟨false, 36802279759430248⟩), (true, ⟨false, 35020640897625266⟩), (true, ⟨false, 24448553279492924⟩), (true, ⟨false, 23127042327226381⟩), (true, ⟨false, 22466286851093109⟩), (true, ⟨false, 22383692416576450⟩), (true, ⟨false, 22342395199318120⟩), (true, ⟨false, 22332070895003537⟩)], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49773784031152820⟩), (false, ⟨false, 44201068877792096⟩), (false, ⟨false, 41414711301111734⟩), (false, ⟨false, 40021532512771553⟩), (false, ⟨false, 39324943118601463⟩), (false, ⟨false, 38976648421516418⟩), (false, ⟨false, 38954880002948602⟩), (true, ⟨false, 35854380862548886⟩), (true, ⟨false, 24708950555827439⟩), (true, ⟨false, 24012361161657348⟩), (true, ⟨false, 23664066464572303⟩), (true, ⟨false, 23576992790301041⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p43_57 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_57 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_58 : SlimCountTreeJ := .split 3 t_bn_p43_56 t_bn_p43_57

private theorem ok_bn_p43_58 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_58 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_56 ok_bn_p43_57

private def t_bn_p43_59 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41267605421426960⟩), (false, ⟨false, 39419371922155913⟩), (false, ⟨false, 38495255172520389⟩), (false, ⟨false, 38437497875668168⟩), (true, ⟨false, 53874798741465283⟩), (true, ⟨false, 52026565242194236⟩), (true, ⟨false, 51564506867376474⟩), (true, ⟨false, 51506749570524253⟩), (true, ⟨false, 51477870922098143⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 35106396090894055⟩), (false, ⟨false, 23868038563734469⟩), (false, ⟨false, 18248859800154676⟩), (false, ⟨false, 15439270418364780⟩), (false, ⟨false, 15088071745641043⟩), (false, ⟨false, 14912472409279174⟩), (false, ⟨false, 14824672741098240⟩), (false, ⟨false, 14780772907007773⟩), (false, ⟨false, 14758822989962539⟩), (true, ⟨false, 55278888437402920⟩), (true, ⟨false, 44040530910243334⟩), (true, ⟨false, 38421352146663541⟩), (true, ⟨false, 35611762764873645⟩), (true, ⟨false, 34909365419426171⟩), (true, ⟨false, 34821565751245236⟩), (true, ⟨false, 34777665917154769⟩), (true, ⟨false, 34766690958632152⟩)], [(false, ⟨false, 14725555146940856⟩), (false, ⟨false, 14708921225430015⟩), (false, ⟨false, 14700604264674594⟩), (false, ⟨false, 14696445784296884⟩), (false, ⟨false, 14694366544108029⟩), (false, ⟨false, 14693326924013601⟩), (false, ⟨false, 14692807113966387⟩), (false, ⟨false, 14690792342406434⟩), (false, ⟨false, 14689784956626457⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 35106396090894055⟩), (false, ⟨false, 23868038563734469⟩), (false, ⟨false, 18248859800154676⟩), (false, ⟨false, 15439270418364780⟩), (false, ⟨false, 15088071745641043⟩), (false, ⟨false, 14912472409279174⟩), (false, ⟨false, 14824672741098240⟩), (false, ⟨false, 14780772907007773⟩), (false, ⟨false, 14758822989962539⟩), (true, ⟨false, 55278888437402920⟩), (true, ⟨false, 44040530910243334⟩), (true, ⟨false, 38421352146663541⟩), (true, ⟨false, 35611762764873645⟩), (true, ⟨false, 34909365419426171⟩), (true, ⟨false, 34821565751245236⟩), (true, ⟨false, 34777665917154769⟩), (true, ⟨false, 34766690958632152⟩)], [(false, ⟨false, 14725555146940856⟩), (false, ⟨false, 14708921225430015⟩), (false, ⟨false, 14700604264674594⟩), (false, ⟨false, 14696445784296884⟩), (false, ⟨false, 14694366544108029⟩), (false, ⟨false, 14693326924013601⟩), (false, ⟨false, 14692807113966387⟩), (false, ⟨false, 14690792342406434⟩), (false, ⟨false, 14689784956626457⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41460653613111557⟩), (false, ⟨false, 39606905019842426⟩), (false, ⟨false, 39143467871525143⟩), (false, ⟨false, 38911749297366502⟩), (false, ⟨false, 38795890010287181⟩), (false, ⟨false, 38737960366747521⟩), (false, ⟨false, 38708995544977691⟩), (false, ⟨false, 38694513134092776⟩), (true, ⟨false, 53681750549780686⟩), (true, ⟨false, 51828001956511555⟩), (true, ⟨false, 51596283382352913⟩), (true, ⟨false, 51480424095273592⟩), (true, ⟨false, 51422494451733932⟩), (true, ⟨false, 51408012040849017⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41780381750916577⟩), (false, ⟨false, 30447212800355698⟩), (false, ⟨false, 24780628325075259⟩), (false, ⟨false, 21947336087435039⟩), (false, ⟨false, 20530689968614929⟩), (false, ⟨false, 19822366909204874⟩), (false, ⟨false, 19468205379499847⟩), (false, ⟨false, 19291124614647333⟩), (false, ⟨false, 19202584232221076⟩), (false, ⟨false, 19158314041007948⟩), (false, ⟨false, 19136178945401384⟩), (true, ⟨false, 48604902777380397⟩), (true, ⟨false, 37271733826819518⟩), (true, ⟨false, 31605149351539079⟩), (true, ⟨false, 28771857113898859⟩), (true, ⟨false, 27355210995078749⟩), (true, ⟨false, 26646887935668694⟩), (true, ⟨false, 26292726405963667⟩), (true, ⟨false, 26115645641111153⟩), (true, ⟨false, 26027105258684896⟩), (true, ⟨false, 25982835067471768⟩), (true, ⟨false, 25960699971865204⟩)], [(false, ⟨false, 19125111397598102⟩), (false, ⟨false, 19119577623696461⟩), (false, ⟨false, 19116810736745640⟩), (false, ⟨false, 19115427293270230⟩), (false, ⟨false, 19114735571532525⟩), (false, ⟨false, 19114389710663672⟩), (false, ⟨false, 19114216780229246⟩), (false, ⟨false, 19114130315012033⟩), (false, ⟨false, 19114087082403426⟩), (false, ⟨false, 19114065466099123⟩), (false, ⟨false, 19114054657946971⟩), (false, ⟨false, 19114049253870895⟩), (true, ⟨false, 25949632424061922⟩), (true, ⟨false, 25944098650160281⟩), (true, ⟨false, 25941331763209460⟩), (true, ⟨false, 25939948319734050⟩), (true, ⟨false, 25939256597996345⟩), (true, ⟨false, 25938910737127492⟩), (true, ⟨false, 25938737806693066⟩), (true, ⟨false, 25938651341475853⟩), (true, ⟨false, 25938608108867246⟩), (true, ⟨false, 25938586492562943⟩), (true, ⟨false, 25938575684410791⟩), (true, ⟨false, 25938570280334715⟩), (false, ⟨false, 19114046551832857⟩), (false, ⟨false, 19114045200813838⟩), (false, ⟨false, 19114044525304329⟩), (false, ⟨false, 19114044187549574⟩), (false, ⟨false, 19114044018672197⟩), (false, ⟨false, 19114043934233508⟩), (false, ⟨false, 19114043892014164⟩), (false, ⟨false, 19114043870904492⟩), (false, ⟨false, 19114043860349656⟩), (false, ⟨false, 19114043855072238⟩), (false, ⟨false, 19114043852433529⟩), (false, ⟨false, 19114043851114174⟩), (true, ⟨false, 25938567578296677⟩), (true, ⟨false, 25938566227277658⟩), (true, ⟨false, 25938565551768149⟩), (true, ⟨false, 25938565214013394⟩), (true, ⟨false, 25938565045136017⟩), (true, ⟨false, 25938564960697328⟩), (true, ⟨false, 25938564918477984⟩), (true, ⟨false, 25938564897368312⟩), (true, ⟨false, 25938564886813476⟩), (true, ⟨false, 25938564881536058⟩), (true, ⟨false, 25938564878897349⟩), (true, ⟨false, 25938564877577994⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 35352387166418445⟩), (false, ⟨false, 24047541533140828⟩), (false, ⟨false, 18395118716502020⟩), (false, ⟨false, 15568907308182616⟩), (false, ⟨false, 15392269095162653⟩), (false, ⟨false, 15303949988652671⟩), (false, ⟨false, 15259790435397680⟩), (false, ⟨false, 15237710658770185⟩), (true, ⟨false, 55032897361878530⟩), (true, ⟨false, 43728051728600913⟩), (true, ⟨false, 38075628911962105⟩), (true, ⟨false, 35249417503642701⟩), (true, ⟨false, 34896141077602775⟩), (true, ⟨false, 34807821971092793⟩), (true, ⟨false, 34763662417837802⟩), (true, ⟨false, 34752622529524054⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41780381750916577⟩), (false, ⟨false, 30447212800355698⟩), (false, ⟨false, 24780628325075259⟩), (false, ⟨false, 21947336087435039⟩), (false, ⟨false, 20530689968614929⟩), (false, ⟨false, 19822366909204874⟩), (false, ⟨false, 19468205379499847⟩), (false, ⟨false, 19291124614647333⟩), (false, ⟨false, 19202584232221076⟩), (false, ⟨false, 19158314041007948⟩), (false, ⟨false, 19136178945401384⟩), (true, ⟨false, 48604902777380397⟩), (true, ⟨false, 37271733826819518⟩), (true, ⟨false, 31605149351539079⟩), (true, ⟨false, 28771857113898859⟩), (true, ⟨false, 27355210995078749⟩), (true, ⟨false, 26646887935668694⟩), (true, ⟨false, 26292726405963667⟩), (true, ⟨false, 26115645641111153⟩), (true, ⟨false, 26027105258684896⟩), (true, ⟨false, 25982835067471768⟩), (true, ⟨false, 25960699971865204⟩)], [(false, ⟨false, 19125111397598102⟩), (false, ⟨false, 19119577623696461⟩), (false, ⟨false, 19116810736745640⟩), (false, ⟨false, 19115427293270230⟩), (false, ⟨false, 19114735571532525⟩), (false, ⟨false, 19114389710663672⟩), (false, ⟨false, 19114216780229246⟩), (false, ⟨false, 19114130315012033⟩), (false, ⟨false, 19114087082403426⟩), (false, ⟨false, 19114065466099123⟩), (false, ⟨false, 19114054657946971⟩), (false, ⟨false, 19114049253870895⟩), (true, ⟨false, 25949632424061922⟩), (true, ⟨false, 25944098650160281⟩), (true, ⟨false, 25941331763209460⟩), (true, ⟨false, 25939948319734050⟩), (true, ⟨false, 25939256597996345⟩), (true, ⟨false, 25938910737127492⟩), (true, ⟨false, 25938737806693066⟩), (true, ⟨false, 25938651341475853⟩), (true, ⟨false, 25938608108867246⟩), (true, ⟨false, 25938586492562943⟩), (true, ⟨false, 25938575684410791⟩), (true, ⟨false, 25938570280334715⟩), (false, ⟨false, 19114046551832857⟩), (false, ⟨false, 19114045200813838⟩), (false, ⟨false, 19114044525304329⟩), (false, ⟨false, 19114044187549574⟩), (false, ⟨false, 19114044018672197⟩), (false, ⟨false, 19114043934233508⟩), (false, ⟨false, 19114043892014164⟩), (false, ⟨false, 19114043870904492⟩), (false, ⟨false, 19114043860349656⟩), (false, ⟨false, 19114043855072238⟩), (false, ⟨false, 19114043852433529⟩), (false, ⟨false, 19114043851114174⟩), (true, ⟨false, 25938567578296677⟩), (true, ⟨false, 25938566227277658⟩), (true, ⟨false, 25938565551768149⟩), (true, ⟨false, 25938565214013394⟩), (true, ⟨false, 25938565045136017⟩), (true, ⟨false, 25938564960697328⟩), (true, ⟨false, 25938564918477984⟩), (true, ⟨false, 25938564897368312⟩), (true, ⟨false, 25938564886813476⟩), (true, ⟨false, 25938564881536058⟩), (true, ⟨false, 25938564878897349⟩), (true, ⟨false, 25938564877577994⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 35352387166418445⟩), (false, ⟨false, 24047541533140828⟩), (false, ⟨false, 18395118716502020⟩), (false, ⟨false, 15568907308182616⟩), (false, ⟨false, 15392269095162653⟩), (false, ⟨false, 15303949988652671⟩), (false, ⟨false, 15259790435397680⟩), (false, ⟨false, 15237710658770185⟩), (true, ⟨false, 55032897361878530⟩), (true, ⟨false, 43728051728600913⟩), (true, ⟨false, 38075628911962105⟩), (true, ⟨false, 35249417503642701⟩), (true, ⟨false, 34896141077602775⟩), (true, ⟨false, 34807821971092793⟩), (true, ⟨false, 34763662417837802⟩), (true, ⟨false, 34752622529524054⟩)], [], .emptyVarId⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p43_59 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_59 = true := by
  prawitz_kernel_rfl

private def pc_bn_p43_60 : ProbSlabCache :=
  { n := 14, pL := ⟨172, 400⟩, pU := ⟨173, 400⟩,
    massTbl := [(⟨false, 414306609717327⟩, ⟨false, 440603273295804⟩), (⟨false, 4420487263151400⟩, ⟨false, 4653388956562710⟩), (⟨false, 21897964437945960⟩, ⟨false, 22817933567706641⟩), (⟨false, 66755028154443356⟩, ⟨false, 68854115327114572⟩), (⟨false, 139906187861129690⟩, ⟨false, 142842090130373634⟩), (⟨false, 213249079294937686⟩, ⟨false, 215516135986179028⟩), (⟨false, 243780335141126784⟩, ⟨false, 243873522300149742⟩), (⟨false, 210256871356515984⟩, ⟨false, 212329756976292384⟩), (⟨false, 138787978680507156⟩, ⟨false, 141592145208307794⟩), (⟨false, 69799802143413342⟩, ⟨false, 71939621500845098⟩), (⟨false, 26327995545322471⟩, ⟨false, 27413115682040088⟩), (⟨false, 7222352844968716⟩, ⟨false, 7597066901070192⟩), (⟨false, 1362110404972135⟩, ⟨false, 1447458781811861⟩), (⟨false, 158085688026462⟩, ⟨false, 169712212303256⟩), (⟨false, 8518401735761⟩, ⟨false, 9238581727018⟩)],
    cumHiTbl := [⟨false, 440603273295804⟩, ⟨false, 5093992229858514⟩, ⟨false, 27911925797565155⟩, ⟨false, 96766041124679727⟩, ⟨false, 239608131255053361⟩, ⟨false, 455124267241232389⟩, ⟨false, 698997789541382131⟩, ⟨false, 909254660897901547⟩, ⟨false, 1048042639578411706⟩, ⟨false, 1117842441721827050⟩, ⟨false, 1144170437267150522⟩, ⟨false, 1151392790112119602⟩, ⟨false, 1152754900517091919⟩, ⟨false, 1152912986205118395⟩, ⟨false, 1152921504606854158⟩],
    cdfMidTbl := [⟨⟨false, 427267121803529⟩, ⟨false, 427267121803531⟩⟩, ⟨⟨false, 4962871953256371⟩, ⟨false, 4962871953256401⟩⟩, ⟨⟨false, 27316924336845388⟩, ⟨false, 27316924336845509⟩⟩, ⟨⟨false, 95116028269489108⟩, ⟨false, 95116028269489593⟩⟩, ⟨⟨false, 236488335645522842⟩, ⟨false, 236488335645524328⟩⟩, ⟨⟨false, 450877109468518614⟩, ⟨false, 450877109468522102⟩⟩, ⟨⟨false, 694714890684784851⟩, ⟨false, 694714890684791342⟩⟩, ⟨⟨false, 906015448347859731⟩, ⟨false, 906015448347869654⟩⟩, ⟨⟨false, 1046205241412782332⟩, ⟨false, 1046205241412795258⟩⟩, ⟨⟨false, 1117070411533513318⟩, ⟨false, 1117070411533528246⟩⟩, ⟨⟨false, 1143936877128735571⟩, ⟨false, 1143936877128751500⟩⟩, ⟨⟨false, 1151344613896249199⟩, ⟨false, 1151344613896265492⟩⟩, ⟨⟨false, 1152748827734047061⟩, ⟨false, 1152748827734063536⟩⟩, ⟨⟨false, 1152912632898557713⟩, ⟨false, 1152912632898574216⟩⟩, ⟨⟨false, 1152921504606839687⟩, ⟨false, 1152921504606856191⟩⟩] }

private theorem pc_bn_p43_60_eq :
    pc_bn_p43_60 = buildProbSlabCache spec_bn_p43.n ⟨172, 400⟩ ⟨173, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p43_61 : ProbSlabCache :=
  { n := 14, pL := ⟨173, 400⟩, pU := ⟨174, 400⟩,
    massTbl := [(⟨false, 389473586040815⟩, ⟨false, 414306609717329⟩), (⟨false, 4198042723873572⟩, ⟨false, 4420487263151414⟩), (⟨false, 21008789029650422⟩, ⟨false, 21897964437946142⟩), (⟨false, 64699633471843916⟩, ⟨false, 66755028154443720⟩), (⟨false, 136985728390607096⟩, ⟨false, 139906187861130691⟩), (⟨false, 210933776459872466⟩, ⟨false, 213249079294939688⟩), (⟨false, 243600511752331734⟩, ⟨false, 243780335141129787⟩), (⟨false, 212329756976288952⟩, ⟨false, 214343813122155288⟩), (⟨false, 141592145208304791⟩, ⟨false, 144397546671894516⟩), (⟨false, 71939621500843096⟩, ⟨false, 74115554928937522⟩), (⟨false, 27413115682039087⟩, ⟨false, 28531209198307816⟩), (⟨false, 7597066901069464⟩, ⟨false, 7987820435246288⟩), (⟨false, 1447458781811679⟩, ⟨false, 1537478712093870⟩), (⟨false, 169712212303228⟩, ⟨false, 182111161269128⟩), (⟨false, 9238581727017⟩, ⟨false, 10014962724661⟩)],
    cumHiTbl := [⟨false, 414306609717329⟩, ⟨false, 4834793872868743⟩, ⟨false, 26732758310814885⟩, ⟨false, 93487786465258605⟩, ⟨false, 233393974326389296⟩, ⟨false, 446643053621328984⟩, ⟨false, 690423388762458771⟩, ⟨false, 902753145738751155⟩, ⟨false, 1044345290947058949⟩, ⟨false, 1116284912447904047⟩, ⟨false, 1143698028129944135⟩, ⟨false, 1151295095031014327⟩, ⟨false, 1152742553812826188⟩, ⟨false, 1152912266025129444⟩, ⟨false, 1152921504606856462⟩],
    cdfMidTbl := [⟨⟨false, 401711949031200⟩, ⟨false, 401711949031202⟩⟩, ⟨⟨false, 4709695720319432⟩, ⟨false, 4709695720319462⟩⟩, ⟨⟨false, 26159270546236852⟩, ⟨false, 26159270546237064⟩⟩, ⟨⟨false, 91881146613286236⟩, ⟨false, 91881146613286812⟩⟩, ⟨⟨false, 230325076496248940⟩, ⟨false, 230325076496250517⟩⟩, ⟨⟨false, 442422399539904990⟩, ⟨false, 442422399539908569⟩⟩, ⟨⟨false, 686123628335099160⟩, ⟨false, 686123628335105742⟩⟩, ⟨⟨false, 899467876564506312⟩, ⟨false, 899467876564516326⟩⟩, ⟨⟨false, 1042462683117827034⟩, ⟨false, 1042462683117840051⟩⟩, ⟨⟨false, 1115485785213488752⟩, ⟨false, 1115485785213503771⟩⟩, ⟨⟨false, 1143453794515028059⟩, ⟨false, 1143453794515044079⟩⟩, ⟨⟨false, 1151244201280136663⟩, ⟨false, 1151244201280153047⟩⟩, ⟨⟨false, 1152736072774337933⟩, ⟨false, 1152736072774354408⟩⟩, ⟨⟨false, 1152911885105289813⟩, ⟨false, 1152911885105306316⟩⟩, ⟨⟨false, 1152921504606841422⟩, ⟨false, 1152921504606857926⟩⟩] }

private theorem pc_bn_p43_61_eq :
    pc_bn_p43_61 = buildProbSlabCache spec_bn_p43.n ⟨173, 400⟩ ⟨174, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p43_62 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12706253], [0, 0, 0, 12410743], [0, 0, 0, 12115232], [0, 0, 0, 11819721], [0, 0, 0, 11524210]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 3, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28668758493441957⟩), (false, ⟨false, 17491799505864698⟩), (false, ⟨false, 11903320012076068⟩), (false, ⟨false, 11204760075352489⟩), (false, ⟨false, 10855480106990699⟩), (false, ⟨false, 10680840122809804⟩), (false, ⟨false, 10637180126764580⟩), (true, ⟨false, 61716526034855018⟩), (true, ⟨false, 50539567047277759⟩), (true, ⟨false, 44951087553489129⟩), (true, ⟨false, 44252527616765550⟩), (true, ⟨false, 43903247648403760⟩), (true, ⟨false, 43815927656313312⟩), (true, ⟨false, 43805012657302006⟩)], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9687389], [0, 0, 0, 9463145], [0, 0, 0, 9238901], [0, 0, 0, 9014657], [0, 0, 0, 8790413]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12714346], [0, 0, 0, 12418835], [0, 0, 0, 12123324], [0, 0, 0, 11827813], [0, 0, 0, 11532302]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p43_62 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_60 spec_bn_p43 6
      { pL := ⟨172, 400⟩, pU := ⟨173, 400⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_62 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_63 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12654375], [0, 0, 0, 12360784], [0, 0, 0, 12067193], [0, 0, 0, 11773602], [0, 0, 0, 11480011]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28924392581920309⟩), (false, ⟨false, 17647870265925956⟩), (false, ⟨false, 12009609107928779⟩), (false, ⟨false, 11304826463179132⟩), (false, ⟨false, 11216728632585426⟩), (false, ⟨false, 11205716403761212⟩), (true, ⟨false, 61460891946376666⟩), (true, ⟨false, 50184369630382313⟩), (true, ⟨false, 44546108472385136⟩), (true, ⟨false, 44193717150010312⟩), (true, ⟨false, 44017521488822900⟩), (true, ⟨false, 43973472573526047⟩), (true, ⟨false, 43951448115877620⟩), (true, ⟨false, 43940435887053407⟩)], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9647743], [0, 0, 0, 9424956], [0, 0, 0, 9202169], [0, 0, 0, 8979382], [0, 0, 0, 8756595]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12661976], [0, 0, 0, 12368385], [0, 0, 0, 12074795], [0, 0, 0, 11781204], [0, 0, 0, 11487613]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p43_63 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_61 spec_bn_p43 6
      { pL := ⟨173, 400⟩, pU := ⟨174, 400⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_63 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_64 : SlimCountTreeJ := .split 0 t_bn_p43_62 t_bn_p43_63

private theorem ok_bn_p43_64 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_64 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨172, 400⟩, pU := ⟨173, 400⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨173, 400⟩, pU := ⟨174, 400⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_60_eq pc_bn_p43_61_eq ok_bn_p43_62 ok_bn_p43_63

private def t_bn_p43_65 : SlimCountTreeJ := .split 2 t_bn_p43_59 t_bn_p43_64

private theorem ok_bn_p43_65 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_65 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_59 ok_bn_p43_64

private def t_bn_p43_66 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 8708571], [0, 0, 0, 8260083], [0, 0, 0, 7811595], [0, 0, 0, 7363107], [0, 0, 0, 6914620]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 29554872288340168⟩), (false, ⟨false, 28631282529329537⟩), (false, ⟨false, 28169487649824222⟩), (false, ⟨false, 27938590210071564⟩), (false, ⟨false, 27823141490195235⟩), (false, ⟨false, 27765417130257071⟩), (false, ⟨false, 27750986040272530⟩), (true, ⟨false, 80364968018722158⟩), (true, ⟨false, 72976249946637116⟩), (true, ⟨false, 71129070428615855⟩), (true, ⟨false, 70205480669605225⟩), (true, ⟨false, 69743685790099910⟩), (true, ⟨false, 69512788350347252⟩), (true, ⟨false, 69397339630470923⟩), (true, ⟨false, 69339615270532759⟩), (true, ⟨false, 69310753090563677⟩), (true, ⟨false, 69296322000579136⟩)], [], (.coupledZero 15)⟩, [], [6], 3, true⟩) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩))))))

private theorem ok_bn_p43_66 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_66 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_67 : SlimCountTreeJ := .split 3 t_bn_p43_65 t_bn_p43_66

private theorem ok_bn_p43_67 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_67 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_65 ok_bn_p43_66

private def t_bn_p43_68 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 32634532087918347⟩), (false, ⟨false, 23557057436455887⟩), (false, ⟨false, 21287688773590272⟩), (false, ⟨false, 20153004442157464⟩), (false, ⟨false, 19869333359299262⟩), (false, ⟨false, 19727497817870161⟩), (true, ⟨false, 48236513171188091⟩), (true, ⟨false, 39159038519725631⟩), (true, ⟨false, 36889669856860016⟩), (true, ⟨false, 35754985525427208⟩), (true, ⟨false, 35187643359710804⟩), (true, ⟨false, 35045807818281703⟩), (true, ⟨false, 35028078375603065⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 32872275414149835⟩), (false, ⟨false, 23740532271700731⟩), (false, ⟨false, 21457596486088455⟩), (false, ⟨false, 20316128593282317⟩), (false, ⟨false, 20173445106681549⟩), (false, ⟨false, 20102103363381165⟩), (true, ⟨false, 47998769844956603⟩), (true, ⟨false, 38867026702507499⟩), (true, ⟨false, 36584090916895223⟩), (true, ⟨false, 35442623024089085⟩), (true, ⟨false, 35157256050887550⟩), (true, ⟨false, 35014572564286783⟩), (true, ⟨false, 34978901692636591⟩), (true, ⟨false, 34961066256811495⟩), (true, ⟨false, 34952148538898947⟩)], [], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 35508935929157055⟩), (false, ⟨false, 30021092409097362⟩), (false, ⟨false, 27277170649067516⟩), (false, ⟨false, 26591190209060054⟩), (false, ⟨false, 26248199989056323⟩), (false, ⟨false, 26226763100306089⟩), (false, ⟨false, 26216044655930972⟩), (true, ⟨false, 50119228964544651⟩), (true, ⟨false, 44631385444484958⟩), (true, ⟨false, 41887463684455112⟩), (true, ⟨false, 41201483244447650⟩), (true, ⟨false, 40858493024443919⟩), (true, ⟨false, 40686997914442054⟩), (true, ⟨false, 40644124136941587⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32634532087918347⟩), (false, ⟨false, 23557057436455887⟩), (false, ⟨false, 21287688773590272⟩), (false, ⟨false, 20153004442157464⟩), (false, ⟨false, 19869333359299262⟩), (false, ⟨false, 19727497817870161⟩), (true, ⟨false, 48236513171188091⟩), (true, ⟨false, 39159038519725631⟩), (true, ⟨false, 36889669856860016⟩), (true, ⟨false, 35754985525427208⟩), (true, ⟨false, 35187643359710804⟩), (true, ⟨false, 35045807818281703⟩), (true, ⟨false, 35028078375603065⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 35731927885703955⟩), (false, ⟨false, 30218623305034091⟩), (false, ⟨false, 27461971014699159⟩), (false, ⟨false, 26772807942115426⟩), (false, ⟨false, 26600517173969492⟩), (false, ⟨false, 26557444481933008⟩), (false, ⟨false, 26535908135914766⟩), (true, ⟨false, 49896237007997751⟩), (true, ⟨false, 44382932427327887⟩), (true, ⟨false, 41626280136992955⟩), (true, ⟨false, 40937117064409222⟩), (true, ⟨false, 40592535528117355⟩), (true, ⟨false, 40570999182099113⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32872275414149835⟩), (false, ⟨false, 23740532271700731⟩), (false, ⟨false, 21457596486088455⟩), (false, ⟨false, 20316128593282317⟩), (false, ⟨false, 20173445106681549⟩), (false, ⟨false, 20102103363381165⟩), (true, ⟨false, 47998769844956603⟩), (true, ⟨false, 38867026702507499⟩), (true, ⟨false, 36584090916895223⟩), (true, ⟨false, 35442623024089085⟩), (true, ⟨false, 35157256050887550⟩), (true, ⟨false, 35014572564286783⟩), (true, ⟨false, 34978901692636591⟩), (true, ⟨false, 34961066256811495⟩), (true, ⟨false, 34952148538898947⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_68 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_68 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_69 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_69 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_69 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_70 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 17874349728355840⟩), (false, ⟨false, 8937174864177920⟩), (false, ⟨false, 8797531506925140⟩), (false, ⟨false, 8727709828298750⟩), (false, ⟨false, 8692798988985555⟩), (false, ⟨false, 8675343569328957⟩), (true, ⟨false, 62996695530750599⟩), (true, ⟨false, 58528108098661639⟩), (true, ⟨false, 56293814382617159⟩), (true, ⟨false, 56154171025364379⟩), (true, ⟨false, 56084349346737989⟩), (true, ⟨false, 56049438507424794⟩), (true, ⟨false, 56031983087768196⟩)], [(true, ⟨false, 55691056922600276⟩), (true, ⟨false, 55520593840016316⟩), (true, ⟨false, 55477978069370326⟩), (true, ⟨false, 55456670184047331⟩), (true, ⟨false, 55446016241385833⟩), (true, ⟨false, 55440689270055084⟩), (true, ⟨false, 55438025784389710⟩), (true, ⟨false, 55432988831273501⟩), (true, ⟨false, 55430470354715397⟩)], (.ownSingle 10)⟩, [], [4], 3, true⟩)) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 18134059959509422⟩), (false, ⟨false, 13600544969632066⟩), (false, ⟨false, 11333787474693388⟩), (false, ⟨false, 10200408727224049⟩), (false, ⟨false, 9633719353489380⟩), (false, ⟨false, 9350374666622045⟩), (false, ⟨false, 9314956580763628⟩), (false, ⟨false, 9306102059299023⟩), (true, ⟨false, 62736985299597016⟩), (true, ⟨false, 58203470309719660⟩), (true, ⟨false, 57070091562250321⟩), (true, ⟨false, 56503402188515651⟩), (true, ⟨false, 56361729845081983⟩), (true, ⟨false, 56326311759223566⟩), (true, ⟨false, 56308602716294357⟩)], [(true, ⟨false, 55942800298287895⟩), (true, ⟨false, 55851349693786279⟩), (true, ⟨false, 55805624391535471⟩), (true, ⟨false, 55782761740410067⟩), (true, ⟨false, 55779903909019391⟩), (true, ⟨false, 55777175154485960⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 8956812], [0, 0, 0, 8511238], [0, 0, 0, 8065664], [0, 0, 0, 7620090], [0, 0, 0, 7174517]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p43_70 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_70 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_71 : SlimCountTreeJ := .split 3 t_bn_p43_69 t_bn_p43_70

private theorem ok_bn_p43_71 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_71 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_69 ok_bn_p43_70

private def t_bn_p43_72 : SlimCountTreeJ := .split 2 t_bn_p43_68 t_bn_p43_71

private theorem ok_bn_p43_72 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_68 ok_bn_p43_71

private def t_bn_p43_73 : SlimCountTreeJ := .split 1 t_bn_p43_67 t_bn_p43_72

private theorem ok_bn_p43_73 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_16 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_73 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_67 ok_bn_p43_72

private def t_bn_p43_74 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41651686233192539⟩), (false, ⟨false, 39792674162562516⟩), (false, ⟨false, 39327921144905010⟩), (false, ⟨false, 39095544636076257⟩), (false, ⟨false, 38979356381661880⟩), (false, ⟨false, 38921262254454692⟩), (false, ⟨false, 38906738722652895⟩), (true, ⟨false, 53490717929699703⟩), (true, ⟨false, 51631705859069680⟩), (true, ⟨false, 51399329350240927⟩), (true, ⟨false, 51283141095826550⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41986779709890220⟩), (false, ⟨false, 30636795393718853⟩), (false, ⟨false, 24961803235633170⟩), (false, ⟨false, 22124307156590328⟩), (false, ⟨false, 20705559117068907⟩), (false, ⟨false, 19996185097308197⟩), (false, ⟨false, 19641498087427842⟩), (false, ⟨false, 19464154582487664⟩), (false, ⟨false, 19375482830017575⟩), (false, ⟨false, 19331146953782531⟩), (true, ⟨false, 48341857689559478⟩), (true, ⟨false, 36991873373388111⟩), (true, ⟨false, 31316881215302428⟩), (true, ⟨false, 28479385136259586⟩), (true, ⟨false, 27060637096738165⟩), (true, ⟨false, 26351263076977455⟩), (true, ⟨false, 25996576067097100⟩), (true, ⟨false, 25819232562156922⟩), (true, ⟨false, 25730560809686833⟩), (true, ⟨false, 25686224933451789⟩)], [(false, ⟨false, 19308979015665009⟩), (false, ⟨false, 19297895046606248⟩), (false, ⟨false, 19292353062076867⟩), (false, ⟨false, 19289582069812177⟩), (false, ⟨false, 19288196573679832⟩), (false, ⟨false, 19287503825613659⟩), (false, ⟨false, 19287157451580573⟩), (false, ⟨false, 19286984264564030⟩), (false, ⟨false, 19286897671055758⟩), (false, ⟨false, 19286854374301622⟩), (false, ⟨false, 19286832725924554⟩), (false, ⟨false, 19286821901736020⟩), (true, ⟨false, 25664056995334267⟩), (true, ⟨false, 25652973026275506⟩), (true, ⟨false, 25647431041746125⟩), (true, ⟨false, 25644660049481435⟩), (true, ⟨false, 25643274553349090⟩), (true, ⟨false, 25642581805282917⟩), (true, ⟨false, 25642235431249831⟩), (true, ⟨false, 25642062244233288⟩), (true, ⟨false, 25641975650725016⟩), (true, ⟨false, 25641932353970880⟩), (true, ⟨false, 25641910705593812⟩), (true, ⟨false, 25641899881405278⟩), (false, ⟨false, 19286816489641753⟩), (false, ⟨false, 19286813783594620⟩), (false, ⟨false, 19286812430571053⟩), (false, ⟨false, 19286811754059270⟩), (false, ⟨false, 19286811415803378⟩), (false, ⟨false, 19286811246675432⟩), (false, ⟨false, 19286811162111459⟩), (false, ⟨false, 19286811119829473⟩), (false, ⟨false, 19286811098688480⟩), (false, ⟨false, 19286811088117983⟩), (false, ⟨false, 19286811082832735⟩), (false, ⟨false, 19286811080190111⟩), (true, ⟨false, 25641894469311011⟩), (true, ⟨false, 25641891763263878⟩), (true, ⟨false, 25641890410240311⟩), (true, ⟨false, 25641889733728528⟩), (true, ⟨false, 25641889395472636⟩), (true, ⟨false, 25641889226344690⟩), (true, ⟨false, 25641889141780717⟩), (true, ⟨false, 25641889099498731⟩), (true, ⟨false, 25641889078357738⟩), (true, ⟨false, 25641889067787241⟩), (true, ⟨false, 25641889062501993⟩), (true, ⟨false, 25641889059859369⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 35567075064813547⟩), (false, ⟨false, 24212474558255935⟩), (false, ⟨false, 18535174304977129⟩), (false, ⟨false, 15696524178337726⟩), (false, ⟨false, 15607816361880244⟩), (false, ⟨false, 15596727884823058⟩), (true, ⟨false, 54761562334636152⟩), (true, ⟨false, 43406961828078540⟩), (true, ⟨false, 37729661574799734⟩), (true, ⟨false, 34891011448160331⟩), (true, ⟨false, 34713595815245368⟩), (true, ⟨false, 34669241907016627⟩), (true, ⟨false, 34647064952902256⟩), (true, ⟨false, 34635976475845071⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42015103274313858⟩), (false, ⟨false, 30650957175930672⟩), (false, ⟨false, 24968884126739079⟩), (false, ⟨false, 22127847602143283⟩), (false, ⟨false, 20707329339845385⟩), (false, ⟨false, 19997070208696436⟩), (false, ⟨false, 19641940643121961⟩), (false, ⟨false, 19464375860334724⟩), (false, ⟨false, 19419984664637914⟩), (false, ⟨false, 19397789066789509⟩), (true, ⟨false, 48370181253983116⟩), (true, ⟨false, 37006035155599930⟩), (true, ⟨false, 31323962106408337⟩), (true, ⟨false, 28482925581812541⟩), (true, ⟨false, 27062407319514643⟩), (true, ⟨false, 26352148188365694⟩), (true, ⟨false, 25997018622791219⟩), (true, ⟨false, 25819453840003982⟩), (true, ⟨false, 25775062644307172⟩), (true, ⟨false, 25752867046458767⟩), (true, ⟨false, 25741769247534565⟩)], [(false, ⟨false, 19342300072168498⟩), (false, ⟨false, 19314555574857992⟩), (false, ⟨false, 19300683326202739⟩), (false, ⟨false, 19293747201875113⟩), (false, ⟨false, 19290279139711300⟩), (false, ⟨false, 19288545108629393⟩), (false, ⟨false, 19287678093088440⟩), (false, ⟨false, 19287244585317963⟩), (false, ⟨false, 19287027831432725⟩), (false, ⟨false, 19286919454490106⟩), (false, ⟨false, 19286865266018796⟩), (false, ⟨false, 19286838171783141⟩), (true, ⟨false, 25691829152375655⟩), (true, ⟨false, 25666859104796200⟩), (true, ⟨false, 25654374081006472⟩), (true, ⟨false, 25648131569111608⟩), (true, ⟨false, 25645010313164176⟩), (true, ⟨false, 25643449685190460⟩), (true, ⟨false, 25642669371203602⟩), (true, ⟨false, 25642279214210173⟩), (true, ⟨false, 25642084135713459⟩), (true, ⟨false, 25641986596465102⟩), (true, ⟨false, 25641937826840923⟩), (true, ⟨false, 25641913442028834⟩), (false, ⟨false, 19286824624665314⟩), (false, ⟨false, 19286817851106400⟩), (false, ⟨false, 19286814464326943⟩), (false, ⟨false, 19286812770937215⟩), (false, ⟨false, 19286811924242351⟩), (false, ⟨false, 19286811500894919⟩), (false, ⟨false, 19286811289221203⟩), (false, ⟨false, 19286811183384345⟩), (false, ⟨false, 19286811130465916⟩), (false, ⟨false, 19286811104006701⟩), (false, ⟨false, 19286811090777094⟩), (false, ⟨false, 19286811084162290⟩), (true, ⟨false, 25641901249622789⟩), (true, ⟨false, 25641895153419767⟩), (true, ⟨false, 25641892105318256⟩), (true, ⟨false, 25641890581267500⟩), (true, ⟨false, 25641889819242122⟩), (true, ⟨false, 25641889438229433⟩), (true, ⟨false, 25641889247723089⟩), (true, ⟨false, 25641889152469917⟩), (true, ⟨false, 25641889104843331⟩), (true, ⟨false, 25641889081030038⟩), (true, ⟨false, 25641889069123391⟩), (true, ⟨false, 25641889063170068⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 35595398629237185⟩), (false, ⟨false, 24226636340467754⟩), (false, ⟨false, 18542255196083038⟩), (false, ⟨false, 15700064623890680⟩), (false, ⟨false, 15655655396200174⟩), (true, ⟨false, 54789885899059790⟩), (true, ⟨false, 43421123610290359⟩), (true, ⟨false, 37736742465905643⟩), (true, ⟨false, 34894551893713285⟩), (true, ⟨false, 34716914982951262⟩), (true, ⟨false, 34694710369106009⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41735869346712052⟩), (false, ⟨false, 39878400601532103⟩), (false, ⟨false, 38949666228942129⟩), (false, ⟨false, 38920643279798692⟩), (false, ⟨false, 38906131805226973⟩), (true, ⟨false, 53196643882920098⟩), (true, ⟨false, 51339175137740149⟩), (true, ⟨false, 51106991544592655⟩), (true, ⟨false, 50990899748018908⟩), (true, ⟨false, 50961876798875471⟩), (true, ⟨false, 50947365324303753⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 34974315885072780⟩), (false, ⟨false, 23974792023308040⟩), (false, ⟨false, 18475030092425670⟩), (false, ⟨false, 15725149126984485⟩), (false, ⟨false, 14350208644263892⟩), (true, ⟨false, 53688453344913433⟩), (true, ⟨false, 42688929483148693⟩), (true, ⟨false, 37189167552266323⟩), (true, ⟨false, 34439286586825138⟩), (true, ⟨false, 33064346104104545⟩), (true, ⟨false, 32978412323934508⟩), (true, ⟨false, 32967670601413253⟩)], [(false, ⟨false, 14178341083923818⟩), (false, ⟨false, 14135374193838799⟩), (false, ⟨false, 14113890748796290⟩), (false, ⟨false, 14103149026275035⟩), (false, ⟨false, 14097778165014408⟩), (false, ⟨false, 14095092734384094⟩), (false, ⟨false, 14093750019068937⟩), (false, ⟨false, 14093078661411359⟩), (false, ⟨false, 14092742982582570⟩), (true, ⟨false, 32887779040161421⟩), (true, ⟨false, 32847833259535505⟩), (true, ⟨false, 32827860369222547⟩), (true, ⟨false, 32817873924066068⟩), (true, ⟨false, 32812880701487829⟩), (true, ⟨false, 32810384090198709⟩), (true, ⟨false, 32809135784554149⟩), (true, ⟨false, 32808511631731869⟩), (true, ⟨false, 32808199555320729⟩), (false, ⟨false, 14057821894425092⟩), (false, ⟨false, 14040361350346353⟩), (false, ⟨false, 14031631078306984⟩), (false, ⟨false, 14029448510297141⟩), (false, ⟨false, 14028357226292220⟩), (false, ⟨false, 14027811584289759⟩), (false, ⟨false, 14027538763288529⟩), (true, ⟨false, 32773237244885204⟩), (true, ⟨false, 32755756089667442⟩), (true, ⟨false, 32747015512058561⟩), (true, ⟨false, 32744830367656340⟩), (true, ⟨false, 32744284081555785⟩), (true, ⟨false, 32744010938505507⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 35740408676992572⟩), (false, ⟨false, 24357838419267936⟩), (false, ⟨false, 18666553290405618⟩), (false, ⟨false, 15820910725974459⟩), (true, ⟨false, 54454546136833225⟩), (true, ⟨false, 43071975879108589⟩), (true, ⟨false, 37380690750246271⟩), (true, ⟨false, 34535048185815112⟩), (true, ⟨false, 34446121855676638⟩), (true, ⟨false, 34401658690607401⟩)], [], .emptyVarId⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p43_74 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_74 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_75 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 25932901906812292⟩), (false, ⟨false, 22691289168460755⟩), (false, ⟨false, 22286087576166813⟩), (false, ⟨false, 22083486780019842⟩), (false, ⟨false, 21982186381946356⟩), (false, ⟨false, 21969523832187170⟩), (true, ⟨false, 77362186446043553⟩), (true, ⟨false, 70878960969340480⟩), (true, ⟨false, 67637348230988943⟩), (true, ⟨false, 66016541861813175⟩), (true, ⟨false, 65611340269519233⟩), (true, ⟨false, 65408739473372262⟩), (true, ⟨false, 65307439075298776⟩), (true, ⟨false, 65256788876262033⟩), (true, ⟨false, 65231463776743662⟩), (true, ⟨false, 65218801226984476⟩)], [(true, ⟨false, 65212269008322083⟩)], .fast⟩, [], [6], 4, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29175693984160509⟩), (false, ⟨false, 17802315505004833⟩), (false, ⟨false, 12115626265426995⟩), (false, ⟨false, 11760208187953380⟩), (false, ⟨false, 11737994558111279⟩), (false, ⟨false, 11726887743190228⟩), (true, ⟨false, 61209590544136466⟩), (true, ⟨false, 49836212064980790⟩), (true, ⟨false, 44149522825402952⟩), (true, ⟨false, 44060668306034548⟩), (true, ⟨false, 44038454676192447⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12605439], [0, 0, 0, 12313850], [0, 0, 0, 12022260], [0, 0, 0, 11730670], [0, 0, 0, 11439081]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29327651074468349⟩), (false, ⟨false, 17907642577619998⟩), (false, ⟨false, 12197638329195822⟩), (false, ⟨false, 12108419512814194⟩), (false, ⟨false, 12063810104623380⟩), (false, ⟨false, 12041505400527973⟩), (false, ⟨false, 12030353048480269⟩), (true, ⟨false, 60867303739357448⟩), (true, ⟨false, 49447295242509097⟩), (true, ⟨false, 46592293118297009⟩), (true, ⟨false, 45164792056190965⟩), (true, ⟨false, 44451041525137943⟩), (true, ⟨false, 44094166259611432⟩), (true, ⟨false, 43915728626848176⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12546330], [0, 0, 0, 12256821], [0, 0, 0, 11967312], [0, 0, 0, 11677803], [0, 0, 0, 11388294]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))))

private theorem ok_bn_p43_75 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_75 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_76 : SlimCountTreeJ := .split 2 t_bn_p43_74 t_bn_p43_75

private theorem ok_bn_p43_76 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_76 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_74 ok_bn_p43_75

private def t_bn_p43_77 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 29761308481731619⟩), (false, ⟨false, 28831267591677505⟩), (false, ⟨false, 28366247146650448⟩), (false, ⟨false, 28249992035393684⟩), (false, ⟨false, 28220928257579493⟩), (true, ⟨false, 80261749922026433⟩), (true, ⟨false, 72821422801593528⟩), (true, ⟨false, 70961341021485302⟩), (true, ⟨false, 70031300131431189⟩), (true, ⟨false, 69566279686404132⟩), (true, ⟨false, 69508152130775750⟩), (true, ⟨false, 69479088352961559⟩), (true, ⟨false, 69464556464054463⟩)], [], (.coupledZero 15)⟩, [], [6], 3, true⟩) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 6, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 29963344111415426⟩), (false, ⟨false, 29026989607933693⟩), (false, ⟨false, 28792900982063260⟩), (false, ⟨false, 28675856669128043⟩), (false, ⟨false, 28646595590894239⟩), (true, ⟨false, 80160732107184530⟩), (true, ⟨false, 72669896079330673⟩), (true, ⟨false, 70797187072367209⟩), (true, ⟨false, 69860832568885477⟩), (true, ⟨false, 69626743943015044⟩), (true, ⟨false, 69597482864781239⟩)], [], (.coupledZero 14)⟩, [], [6], 5, true⟩) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p43_77 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_77 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_78 : SlimCountTreeJ := .split 3 t_bn_p43_76 t_bn_p43_77

private theorem ok_bn_p43_78 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_78 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_76 ok_bn_p43_77

private def t_bn_p43_79 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 33107554525614824⟩), (false, ⟨false, 23924006584594239⟩), (false, ⟨false, 21628119599339092⟩), (false, ⟨false, 20480176106711519⟩), (false, ⟨false, 20444302872566907⟩), (false, ⟨false, 20426366255494601⟩), (true, ⟨false, 47763490733491614⟩), (true, ⟨false, 38579942792471029⟩), (true, ⟨false, 36284055807215882⟩), (true, ⟨false, 35136112314588309⟩), (true, ⟨false, 34849126441431415⟩), (true, ⟨false, 34840158132895262⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 33264511080093587⟩), (false, ⟨false, 24069581069165420⟩), (false, ⟨false, 21770848566433378⟩), (false, ⟨false, 20621482315067357⟩), (false, ⟨false, 20585564619712168⟩), (false, ⟨false, 20567605772034574⟩), (false, ⟨false, 20558626348195777⟩), (true, ⟨false, 47454546269940606⟩), (true, ⟨false, 38259616259012439⟩), (true, ⟨false, 35960883756280397⟩), (true, ⟨false, 34811517504914376⟩), (true, ⟨false, 34667846723493623⟩), (true, ⟨false, 34596011332783246⟩), (true, ⟨false, 34560093637428058⟩), (true, ⟨false, 34542134789750464⟩), (true, ⟨false, 34533155365911667⟩)], [], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 35952602948241905⟩), (false, ⟨false, 30414995089151092⟩), (false, ⟨false, 27646191159605685⟩), (false, ⟨false, 26953990177219333⟩), (false, ⟨false, 26867465054421039⟩), (false, ⟨false, 26824202493021892⟩), (false, ⟨false, 26813386852672105⟩), (true, ⟨false, 49675561945459802⟩), (true, ⟨false, 44137954086368989⟩), (true, ⟨false, 41369150156823582⟩), (true, ⟨false, 40676949174437230⟩), (true, ⟨false, 40503898928840642⟩), (true, ⟨false, 40460636367441495⟩), (true, ⟨false, 40449820727091708⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 33107554525614824⟩), (false, ⟨false, 23924006584594239⟩), (false, ⟨false, 21628119599339092⟩), (false, ⟨false, 20480176106711519⟩), (false, ⟨false, 20444302872566907⟩), (false, ⟨false, 20426366255494601⟩), (true, ⟨false, 47763490733491614⟩), (true, ⟨false, 38579942792471029⟩), (true, ⟨false, 36284055807215882⟩), (true, ⟨false, 35136112314588309⟩), (true, ⟨false, 34849126441431415⟩), (true, ⟨false, 34840158132895262⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 36171088853337609⟩), (false, ⟨false, 30610317621663409⟩), (false, ⟨false, 27829932005826309⟩), (false, ⟨false, 27134835601867034⟩), (false, ⟨false, 27047948551372124⟩), (false, ⟨false, 27037087670060260⟩), (true, ⟨false, 49457076040364098⟩), (true, ⟨false, 43896304808689898⟩), (true, ⟨false, 41115919192852798⟩), (true, ⟨false, 40420822788893523⟩), (true, ⟨false, 40333935738398613⟩), (true, ⟨false, 40290492213151158⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 33340505034629710⟩), (false, ⟨false, 24107578046433481⟩), (false, ⟨false, 21799346299384424⟩), (false, ⟨false, 21222288362622159⟩), (false, ⟨false, 20933759394241027⟩), (false, ⟨false, 20789494910050461⟩), (false, ⟨false, 20717362667955178⟩), (false, ⟨false, 20699329607431357⟩), (false, ⟨false, 20690313077169446⟩), (true, ⟨false, 47530540224476729⟩), (true, ⟨false, 38297613236280500⟩), (true, ⟨false, 35989381489231443⟩), (true, ⟨false, 34835265615706914⟩), (true, ⟨false, 34691001131516348⟩), (true, ⟨false, 34672968070992527⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_79 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_79 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_80 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 18916325343303025⟩), (false, ⟨false, 9458162671651512⟩), (false, ⟨false, 4729081335825756⟩), (false, ⟨false, 2364540667912878⟩), (false, ⟨false, 1182270333956439⟩), (false, ⟨false, 591135166978219⟩), (false, ⟨false, 443351375233664⟩), (false, ⟨false, 434114888249629⟩), (true, ⟨false, 66540809792220802⟩), (true, ⟨false, 57082647120569289⟩), (true, ⟨false, 52353565784743533⟩), (true, ⟨false, 49989025116830655⟩), (true, ⟨false, 48806754782874216⟩), (true, ⟨false, 48215619615895996⟩), (true, ⟨false, 48206383128911961⟩)], [(false, ⟨false, 217057444124814⟩), (false, ⟨false, 108528722062407⟩), (false, ⟨false, 54264361031203⟩), (false, ⟨false, 27132180515601⟩), (false, ⟨false, 13566090257800⟩), (false, ⟨false, 6783045128900⟩), (false, ⟨false, 3391522564450⟩), (false, ⟨false, 1695761282225⟩), (false, ⟨false, 847880641112⟩), (false, ⟨false, 423940320556⟩), (false, ⟨false, 211970160278⟩), (false, ⟨false, 105985080139⟩), (true, ⟨false, 47915433788914869⟩), (true, ⟨false, 47769959118916323⟩), (true, ⟨false, 47697221783917050⟩), (true, ⟨false, 47660853116417413⟩), (true, ⟨false, 47642668782667595⟩), (true, ⟨false, 47633576615792686⟩), (true, ⟨false, 47629030532355231⟩), (true, ⟨false, 47626757490636504⟩), (true, ⟨false, 47625620969777140⟩), (true, ⟨false, 47625052709347458⟩), (true, ⟨false, 47624768579132617⟩), (true, ⟨false, 47624626514025197⟩), (false, ⟨false, 52992540069⟩), (false, ⟨false, 26496270034⟩), (false, ⟨false, 13248135017⟩), (false, ⟨false, 6624067508⟩), (false, ⟨false, 3312033754⟩), (false, ⟨false, 1656016877⟩), (false, ⟨false, 828008438⟩), (false, ⟨false, 414004219⟩), (false, ⟨false, 207002109⟩), (false, ⟨false, 103501054⟩), (false, ⟨false, 51750527⟩), (false, ⟨false, 25875263⟩), (true, ⟨false, 47624555481471487⟩), (true, ⟨false, 47624519965194632⟩), (true, ⟨false, 47624502207056204⟩), (true, ⟨false, 47624493327986990⟩), (true, ⟨false, 47624488888452383⟩), (true, ⟨false, 47624486668685080⟩), (true, ⟨false, 47624485558801428⟩), (true, ⟨false, 47624485003859602⟩), (true, ⟨false, 47624484726388689⟩), (true, ⟨false, 47624484587653233⟩), (true, ⟨false, 47624484518285505⟩), (true, ⟨false, 47624484483601641⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_80 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_80 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_81 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 19001840222391965⟩), (false, ⟨false, 9500920111195982⟩), (false, ⟨false, 4750460055597991⟩), (false, ⟨false, 2375230027798995⟩), (false, ⟨false, 1187615013899497⟩), (false, ⟨false, 593807506949748⟩), (false, ⟨false, 575251022357568⟩), (false, ⟨false, 565972780061478⟩), (true, ⟨false, 66626324671309742⟩), (true, ⟨false, 57125404560113759⟩), (true, ⟨false, 52374944504515768⟩), (true, ⟨false, 49999714476716772⟩), (true, ⟨false, 48812099462817274⟩), (true, ⟨false, 48515195709342399⟩), (true, ⟨false, 48440969770973680⟩), (true, ⟨false, 48403856801789321⟩), (true, ⟨false, 48385300317197141⟩), (true, ⟨false, 48376022074901051⟩)], [(false, ⟨false, 282986390030739⟩), (false, ⟨false, 141493195015369⟩), (false, ⟨false, 123806545638447⟩), (false, ⟨false, 114963220949986⟩), (false, ⟨false, 113857805363928⟩), (false, ⟨false, 113719628415670⟩), (true, ⟨false, 48000253261909414⟩), (true, ⟨false, 47812368855413595⟩), (true, ⟨false, 47718426652165686⟩), (true, ⟨false, 47671455550541731⟩), (true, ⟨false, 47647969999729754⟩), (true, ⟨false, 47636227224323765⟩), (true, ⟨false, 47630355836620771⟩), (true, ⟨false, 47627420142769274⟩), (true, ⟨false, 47625952295843525⟩), (true, ⟨false, 47625218372380651⟩), (true, ⟨false, 47624851410649214⟩), (true, ⟨false, 47624667929783495⟩), (false, ⟨false, 56859814207835⟩), (false, ⟨false, 28429907103917⟩), (false, ⟨false, 14214953551958⟩), (false, ⟨false, 7107476775979⟩), (false, ⟨false, 3553738387989⟩), (false, ⟨false, 1776869193994⟩), (false, ⟨false, 888434596997⟩), (false, ⟨false, 444217298498⟩), (false, ⟨false, 222108649249⟩), (false, ⟨false, 111054324624⟩), (false, ⟨false, 55527162312⟩), (false, ⟨false, 27763581156⟩), (true, ⟨false, 47624576189350636⟩), (true, ⟨false, 47624530319134206⟩), (true, ⟨false, 47624507384025991⟩), (true, ⟨false, 47624495916471884⟩), (true, ⟨false, 47624490182694830⟩), (true, ⟨false, 47624487315806303⟩), (true, ⟨false, 47624485882362040⟩), (true, ⟨false, 47624485165639908⟩), (true, ⟨false, 47624484807278842⟩), (true, ⟨false, 47624484628098309⟩), (true, ⟨false, 47624484538508043⟩), (true, ⟨false, 47624484493712910⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_81 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_81 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_82 : SlimCountTreeJ := .split 3 t_bn_p43_80 t_bn_p43_81

private theorem ok_bn_p43_82 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_82 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_80 ok_bn_p43_81

private def t_bn_p43_83 : SlimCountTreeJ := .split 2 t_bn_p43_79 t_bn_p43_82

private theorem ok_bn_p43_83 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_83 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_79 ok_bn_p43_82

private def t_bn_p43_84 : SlimCountTreeJ := .split 1 t_bn_p43_78 t_bn_p43_83

private theorem ok_bn_p43_84 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_17 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_84 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2230578, 16000000⟩, lamU := ⟨2602341, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2602341, 16000000⟩, lamU := ⟨2974104, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_78 ok_bn_p43_83

private def t_bn_p43_85 : SlimCountTreeJ := .split 0 t_bn_p43_73 t_bn_p43_84

private theorem ok_bn_p43_85 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_85 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_16_eq pc_bn_p43_17_eq ok_bn_p43_73 ok_bn_p43_84

private def t_bn_p43_86 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 35686164450634520⟩), (false, ⟨false, 30138897170548015⟩), (false, ⟨false, 28752080350526388⟩), (false, ⟨false, 28405376145520981⟩), (false, ⟨false, 28232024043018278⟩), (false, ⟨false, 28145347991766926⟩), (false, ⟨false, 28123678978954088⟩), (false, ⟨false, 28112844472547669⟩), (true, ⟨false, 49942000443067186⟩), (true, ⟨false, 44394733162980681⟩), (true, ⟨false, 43007916342959054⟩), (true, ⟨false, 42314507932948241⟩), (true, ⟨false, 42271169907322565⟩)], [], (.coupledZero 14)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 7010132], [0, 0, 0, 6116409], [0, 0, 0, 5222685], [0, 0, 0, 4328962], [0, 0, 0, 3435239]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 36121293052172342⟩), (false, ⟨false, 30526335216342997⟩), (false, ⟨false, 29127595757385660⟩), (false, ⟨false, 28777910892646326⟩), (false, ⟨false, 28690489676461492⟩), (false, ⟨false, 28668634372415283⟩), (true, ⟨false, 49506871841529365⟩), (true, ⟨false, 43911914005700020⟩), (true, ⟨false, 42513174546742683⟩), (true, ⟨false, 42163489682003349⟩), (true, ⟨false, 42076068465818515⟩), (true, ⟨false, 42054213161772306⟩)], [], (.coupledZero 13)⟩, [], [4, 6], 7, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 22468802073191864⟩), (false, ⟨false, 19660201814042881⟩), (false, ⟨false, 18255901684468389⟩), (false, ⟨false, 17904826652074766⟩), (true, ⟨false, 63159362820509842⟩), (true, ⟨false, 62808287788116219⟩), (true, ⟨false, 62632750271919407⟩), (true, ⟨false, 62544981513821001⟩), (true, ⟨false, 62501097134771798⟩), (true, ⟨false, 62479154945247197⟩)], [(true, ⟨false, 62468515983236489⟩), (true, ⟨false, 62463196502231135⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 7098863], [0, 0, 0, 6217594], [0, 0, 0, 5336326], [0, 0, 0, 4455057], [0, 0, 0, 3573788]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p43_86 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_86 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_87 : SlimCountTreeJ := .split 3 t_bn_p43_85 t_bn_p43_86

private theorem ok_bn_p43_87 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_87 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_85 ok_bn_p43_86

private def t_bn_p43_88 : SlimCountTreeJ := .split 2 t_bn_p43_58 t_bn_p43_87

private theorem ok_bn_p43_88 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_88 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_58 ok_bn_p43_87

private def t_bn_p43_89 : SlimCountTreeJ := .split 1 t_bn_p43_55 t_bn_p43_88

private theorem ok_bn_p43_89 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_89 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_55 ok_bn_p43_88

private def t_bn_p43_90 : SlimCountTreeJ := .split 3 t_bn_p43_38 t_bn_p43_89

private theorem ok_bn_p43_90 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_90 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_38 ok_bn_p43_89

private def t_bn_p43_91 : SlimCountTreeJ := .split 1 t_bn_p43_11 t_bn_p43_90

private theorem ok_bn_p43_91 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨371763, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_91 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨371763, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_11 ok_bn_p43_90

private def t_bn_p43_92 : SlimCountTreeJ :=
  (.split 3 (.leafRhoFloor ⟨81690141, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p43_92 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨371763, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_92 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_93 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4, 6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))

private theorem ok_bn_p43_93 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_93 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_94 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 59068138274476139⟩), (false, ⟨false, 49779712132670822⟩), (false, ⟨false, 45135499061768163⟩), (false, ⟨false, 43974445794042498⟩), (false, ⟨false, 43393919160179666⟩), (false, ⟨false, 43103655843248250⟩), (false, ⟨false, 43031090014015396⟩), (false, ⟨false, 42994807099398969⟩), (false, ⟨false, 42976665642090755⟩), (true, ⟨false, 18576852283610634⟩), (true, ⟨false, 9288426141805317⟩), (true, ⟨false, 4644213070902658⟩), (true, ⟨false, 2322106535451329⟩), (true, ⟨false, 1741579901588496⟩), (true, ⟨false, 1669014072355642⟩), (true, ⟨false, 1659943343701535⟩)], [(false, ⟨false, 42355320729284442⟩), (false, ⟨false, 42044648272881286⟩), (false, ⟨false, 41889312044679708⟩), (false, ⟨false, 41811643930578919⟩), (false, ⟨false, 41772809873528524⟩), (false, ⟨false, 41753392845003327⟩), (false, ⟨false, 41743684330740728⟩), (false, ⟨false, 41738830073609429⟩), (false, ⟨false, 41736402945043779⟩), (false, ⟨false, 41735189380760954⟩), (false, ⟨false, 41734582598619542⟩), (true, ⟨false, 829971671850767⟩), (true, ⟨false, 778098442360094⟩), (true, ⟨false, 765130134987425⟩), (true, ⟨false, 764319615776633⟩), (true, ⟨false, 763914356171237⟩), (false, ⟨false, 41423758446681032⟩), (false, ⟨false, 41268346370711777⟩), (false, ⟨false, 41190640332727150⟩), (false, ⟨false, 41151787313734836⟩), (false, ⟨false, 41132360804238679⟩), (false, ⟨false, 41122647549490601⟩), (false, ⟨false, 41117790922116562⟩), (false, ⟨false, 41115362608429542⟩), (false, ⟨false, 41114148451586032⟩), (false, ⟨false, 41113541373164277⟩), (false, ⟨false, 41113237833953400⟩), (true, ⟨false, 572935767128427⟩), (true, ⟨false, 549063443498075⟩), (true, ⟨false, 543095362590487⟩), (true, ⟨false, 540111322136693⟩), (true, ⟨false, 538619301909796⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 45381357778651597⟩), (false, ⟨false, 36187774219614299⟩), (false, ⟨false, 31590982440095650⟩), (false, ⟨false, 31519157568540671⟩), (false, ⟨false, 31483245132763181⟩), (false, ⟨false, 31465288914874436⟩), (true, ⟨false, 32263632779435177⟩), (true, ⟨false, 23070049220397879⟩), (true, ⟨false, 18473257440879230⟩), (true, ⟨false, 17898658468439399⟩), (true, ⟨false, 17755008725329441⟩), (true, ⟨false, 17683183853774462⟩), (true, ⟨false, 17674205744830089⟩)], [(false, ⟨false, 31185845273980846⟩), (false, ⟨false, 31115984363757448⟩), (false, ⟨false, 31098519136201598⟩), (false, ⟨false, 31089786522423673⟩), (false, ⟨false, 31085420215534711⟩), (false, ⟨false, 31083237062090230⟩), (false, ⟨false, 31082145485367989⟩), (false, ⟨false, 31078153341984404⟩), (false, ⟨false, 31076157270292611⟩), (false, ⟨false, 31075159234446715⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62428472397994326⟩), (false, ⟨false, 51826428762279608⟩), (false, ⟨false, 49175917853350928⟩), (false, ⟨false, 48513290126118758⟩), (false, ⟨false, 48347633194310715⟩), (false, ⟨false, 48264804728406694⟩), (false, ⟨false, 48223390495454683⟩), (true, ⟨false, 21204087271429436⟩), (true, ⟨false, 10602043635714718⟩), (true, ⟨false, 5301021817857359⟩), (true, ⟨false, 4969707954241274⟩), (true, ⟨false, 4928293721289263⟩), (true, ⟨false, 4907586604813257⟩), (true, ⟨false, 4897233046575254⟩)], [(false, ⟨false, 47348514824343458⟩), (false, ⟨false, 47129795906565652⟩), (false, ⟨false, 47020436447676749⟩), (false, ⟨false, 46965756718232297⟩), (false, ⟨false, 46938416853510071⟩), (false, ⟨false, 46924746921148958⟩), (false, ⟨false, 46917911954968402⟩), (false, ⟨false, 46914494471878124⟩), (false, ⟨false, 46912785730332985⟩), (false, ⟨false, 46868345100616046⟩), (false, ⟨false, 46846124785757577⟩), (false, ⟨false, 46835014628328342⟩), (false, ⟨false, 46829459549613725⟩), (false, ⟨false, 46826682010256416⟩), (false, ⟨false, 46825293240577762⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 48775981419013848⟩), (false, ⟨false, 38129452418361887⟩), (false, ⟨false, 37464044355821139⟩), (false, ⟨false, 37131340324550765⟩), (false, ⟨false, 37110546322596366⟩), (false, ⟨false, 37100149321619167⟩), (true, ⟨false, 34856578250409914⟩), (true, ⟨false, 24210049249757953⟩), (true, ⟨false, 22879233124676457⟩), (true, ⟨false, 22213825062135709⟩), (true, ⟨false, 22047473046500522⟩), (true, ⟨false, 21964297038682928⟩), (true, ⟨false, 21943503036728529⟩), (true, ⟨false, 21933106035751330⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 5, true⟩)))

private theorem ok_bn_p43_94 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_94 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_95 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 29843328823129821⟩), (false, ⟨false, 21670212076709161⟩), (false, ⟨false, 19626932890103996⟩), (false, ⟨false, 18605293296801413⟩), (false, ⟨false, 18094473500150122⟩), (false, ⟨false, 18030621025568710⟩), (false, ⟨false, 18022639466246033⟩), (true, ⟨false, 44099164815562487⟩), (true, ⟨false, 35926048069141827⟩), (true, ⟨false, 33882768882536662⟩), (true, ⟨false, 32861129289234079⟩), (true, ⟨false, 32350309492582788⟩), (true, ⟨false, 32094899594257142⟩), (true, ⟨false, 32031047119675730⟩), (true, ⟨false, 32015084001030377⟩), (true, ⟨false, 32007102441707700⟩)], [(false, ⟨false, 17987283652683864⟩), (false, ⟨false, 17969605745902780⟩), (false, ⟨false, 17960766792512238⟩), (false, ⟨false, 17956347315816967⟩), (false, ⟨false, 17954137577469331⟩), (false, ⟨false, 17953032708295513⟩), (false, ⟨false, 17944329705604093⟩), (false, ⟨false, 17942153954931238⟩), (false, ⟨false, 17941066079594810⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p43_95 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_95 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_96 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [3], 4, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30741089479781463⟩), (false, ⟨false, 22119092405034982⟩), (false, ⟨false, 19963593136348361⟩), (false, ⟨false, 19694155727762533⟩), (false, ⟨false, 19660476051689304⟩), (false, ⟨false, 19652056132670997⟩), (true, ⟨false, 44996925472214129⟩), (true, ⟨false, 36374928397467648⟩), (true, ⟨false, 34219429128781027⟩), (true, ⟨false, 33680554311609372⟩), (true, ⟨false, 33646874635536143⟩), (true, ⟨false, 33630034797499529⟩), (true, ⟨false, 33621614878481222⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 31118554992707185⟩), (false, ⟨false, 22430008350781073⟩), (false, ⟨false, 20257871690299545⟩), (false, ⟨false, 20122113149019449⟩), (true, ⟨false, 44504133782064208⟩), (true, ⟨false, 35815587140138096⟩), (true, ⟨false, 33643450479656568⟩), (true, ⟨false, 33371933397096377⟩), (true, ⟨false, 33304054126456329⟩), (true, ⟨false, 33295569217626323⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p43_96 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_96 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_97 : SlimCountTreeJ := .split 3 t_bn_p43_95 t_bn_p43_96

private theorem ok_bn_p43_97 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_97 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_95 ok_bn_p43_96

private def t_bn_p43_98 : SlimCountTreeJ := .split 2 t_bn_p43_94 t_bn_p43_97

private theorem ok_bn_p43_98 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_98 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_94 ok_bn_p43_97

private def t_bn_p43_99 : SlimCountTreeJ := .split 1 t_bn_p43_93 t_bn_p43_98

private theorem ok_bn_p43_99 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_99 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_93 ok_bn_p43_98

private def t_bn_p43_100 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p43_100 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_100 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_101 : SlimCountTreeJ := .split 3 t_bn_p43_99 t_bn_p43_100

private theorem ok_bn_p43_101 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_101 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_99 ok_bn_p43_100

private def t_bn_p43_102 : SlimCountTreeJ := .split 1 t_bn_p43_92 t_bn_p43_101

private theorem ok_bn_p43_102 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨371763, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_102 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨371763, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_92 ok_bn_p43_101

private def t_bn_p43_103 : SlimCountTreeJ := .split 3 t_bn_p43_91 t_bn_p43_102

private theorem ok_bn_p43_103 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨371763, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_103 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨371763, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨371763, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_91 ok_bn_p43_102

private def t_bn_p43_104 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_bn_p43_104 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_104 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_105 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 11904513515387377⟩), (false, ⟨false, 5952256757693688⟩), (false, ⟨false, 2976128378846844⟩), (false, ⟨false, 2232096284135133⟩), (false, ⟨false, 2046088260457205⟩), (false, ⟨false, 2040275509717269⟩), (true, ⟨false, 58875480958593244⟩), (true, ⟨false, 52923224200899555⟩), (true, ⟨false, 49947095822052711⟩), (true, ⟨false, 49761087798374783⟩), (true, ⟨false, 49668083786535819⟩), (true, ⟨false, 49656458285055948⟩)], [(false, ⟨false, 1530206632287951⟩), (false, ⟨false, 1402689412930621⟩), (false, ⟨false, 1370810108091288⟩), (false, ⟨false, 1362840281881455⟩), (false, ⟨false, 1362342167743340⟩), (true, ⟨false, 48985085574593427⟩), (true, ⟨false, 48649399219362167⟩), (true, ⟨false, 48481556041746537⟩), (true, ⟨false, 48397634452938722⟩), (true, ⟨false, 48355673658534814⟩), (true, ⟨false, 48334693261332860⟩), (true, ⟨false, 48324203062731883⟩), (true, ⟨false, 48318957963431395⟩), (true, ⟨false, 48316335413781151⟩), (true, ⟨false, 48315024138956029⟩), (true, ⟨false, 48314368501543468⟩), (false, ⟨false, 1192049396775422⟩), (false, ⟨false, 1106903011291463⟩), (false, ⟨false, 1064329818549484⟩), (false, ⟨false, 1043043222178494⟩), (false, ⟨false, 1032399923992999⟩), (false, ⟨false, 1029739099446625⟩), (false, ⟨false, 1028408687173438⟩), (true, ⟨false, 48146443369251267⟩), (true, ⟨false, 48062480803105167⟩), (true, ⟨false, 48020499520032117⟩), (true, ⟨false, 47999508878495592⟩), (true, ⟨false, 47989013557727329⟩), (true, ⟨false, 47983765897343198⟩), (true, ⟨false, 47981142067151132⟩), (true, ⟨false, 47979830152055099⟩), (true, ⟨false, 47979174194507083⟩), (true, ⟨false, 47978846215733075⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30015911811847459⟩), (false, ⟨false, 22623894053250892⟩), (false, ⟨false, 18927885173952608⟩), (false, ⟨false, 17079880734303466⟩), (false, ⟨false, 16848880179347323⟩), (false, ⟨false, 16791130040608287⟩), (false, ⟨false, 16776692505923528⟩), (false, ⟨false, 16769473738581148⟩), (true, ⟨false, 46098013812663711⟩), (true, ⟨false, 38705996054067144⟩), (true, ⟨false, 35009987174768860⟩), (true, ⟨false, 33161982735119718⟩), (true, ⟨false, 32699981625207432⟩), (true, ⟨false, 32692762857865052⟩)], [(false, ⟨false, 16000675016617736⟩), (false, ⟨false, 15616275655636030⟩), (false, ⟨false, 15424075975145177⟩), (false, ⟨false, 15327976134899751⟩), (false, ⟨false, 15279926214777038⟩), (false, ⟨false, 15255901254715681⟩), (false, ⟨false, 15243888774685003⟩), (false, ⟨false, 15237882534669664⟩), (false, ⟨false, 15234879414661994⟩), (false, ⟨false, 15233377854658159⟩), (false, ⟨false, 15232627074656242⟩), (false, ⟨false, 15232251684655283⟩), (true, ⟨false, 32003370576667814⟩), (true, ⟨false, 31658674436069195⟩), (true, ⟨false, 31486326365769886⟩), (true, ⟨false, 31400152330620231⟩), (true, ⟨false, 31357065313045404⟩), (true, ⟨false, 31335521804257990⟩), (true, ⟨false, 31324750049864283⟩), (true, ⟨false, 31319364172667430⟩), (true, ⟨false, 31316671234069003⟩), (true, ⟨false, 31315324764769790⟩), (true, ⟨false, 31314651530120183⟩), (true, ⟨false, 31314314912795380⟩), (false, ⟨false, 15232063989654804⟩), (false, ⟨false, 15231970142154564⟩), (false, ⟨false, 15231923218404444⟩), (false, ⟨false, 15231899756529384⟩), (false, ⟨false, 15231888025591854⟩), (false, ⟨false, 15231882160123089⟩), (false, ⟨false, 15231879227388707⟩), (false, ⟨false, 15231877761021516⟩), (false, ⟨false, 15231877027837920⟩), (false, ⟨false, 15231876661246122⟩), (false, ⟨false, 15231876477950223⟩), (false, ⟨false, 15231876386302274⟩), (true, ⟨false, 31314146604132978⟩), (true, ⟨false, 31314062449801777⟩), (true, ⟨false, 31314020372636177⟩), (true, ⟨false, 31313999334053377⟩), (true, ⟨false, 31313988814761977⟩), (true, ⟨false, 31313983555116277⟩), (true, ⟨false, 31313980925293427⟩), (true, ⟨false, 31313979610382002⟩), (true, ⟨false, 31313978952926289⟩), (true, ⟨false, 31313978624198433⟩), (true, ⟨false, 31313978459834505⟩), (true, ⟨false, 31313978377652541⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 14571479090652651⟩), (false, ⟨false, 7285739545326325⟩), (false, ⟨false, 6830380823743429⟩), (false, ⟨false, 6602701462951981⟩), (false, ⟨false, 6488861782556257⟩), (false, ⟨false, 6431941942358395⟩), (true, ⟨false, 61542446533858518⟩), (true, ⟨false, 57899576761195355⟩), (true, ⟨false, 56078141874863773⟩), (true, ⟨false, 55622783153280877⟩), (true, ⟨false, 55395103792489429⟩), (true, ⟨false, 55281264112093705⟩), (true, ⟨false, 55252804191994774⟩), (true, ⟨false, 55238574231945308⟩)], [(true, ⟨false, 54205123383352877⟩), (true, ⟨false, 53946760671204769⟩), (true, ⟨false, 53817579315130715⟩), (true, ⟨false, 53752988637093688⟩), (true, ⟨false, 53720693298075175⟩), (true, ⟨false, 53704545628565918⟩), (true, ⟨false, 53696471793811290⟩), (true, ⟨false, 53692434876433976⟩), (true, ⟨false, 53690416417745319⟩), (false, ⟨false, 6381692395933720⟩), (false, ⟨false, 6375411202630635⟩), (false, ⟨false, 6372270605979093⟩), (false, ⟨false, 6370700307653322⟩), (true, ⟨false, 53637920722631729⟩), (true, ⟨false, 53624796798853331⟩), (true, ⟨false, 53618234836964132⟩), (true, ⟨false, 53614953856019533⟩), (true, ⟨false, 53613313365547233⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29834220363530984⟩), (false, ⟨false, 22670161381067409⟩), (false, ⟨false, 19088131889835622⟩), (false, ⟨false, 17297117144219728⟩), (false, ⟨false, 16401609771411781⟩), (false, ⟨false, 16177732928209794⟩), (false, ⟨false, 16121763717409297⟩), (true, ⟨false, 44955814254350278⟩), (true, ⟨false, 37791755271886703⟩), (true, ⟨false, 34209725780654916⟩), (true, ⟨false, 32418711035039022⟩), (true, ⟨false, 31523203662231075⟩), (true, ⟨false, 31299326819029088⟩), (true, ⟨false, 31187388397428095⟩), (true, ⟨false, 31180392246078032⟩)], [(false, ⟨false, 15813933058006566⟩), (false, ⟨false, 15660017728305200⟩), (false, ⟨false, 15583060063454517⟩), (false, ⟨false, 15544581231029176⟩), (false, ⟨false, 15525341814816505⟩), (false, ⟨false, 15515722106710170⟩), (false, ⟨false, 15510912252657002⟩), (false, ⟨false, 15508507325630418⟩), (false, ⟨false, 15507304862117126⟩), (false, ⟨false, 15506703630360480⟩), (false, ⟨false, 15506403014482157⟩), (false, ⟨false, 15506252706542996⟩), (true, ⟨false, 30904044267750580⟩), (true, ⟨false, 30765870278586854⟩), (true, ⟨false, 30696783284004991⟩), (true, ⟨false, 30662239786714060⟩), (true, ⟨false, 30644968038068594⟩), (true, ⟨false, 30636332163745861⟩), (true, ⟨false, 30632014226584495⟩), (true, ⟨false, 30629855258003812⟩), (true, ⟨false, 30628775773713470⟩), (true, ⟨false, 30628236031568299⟩), (true, ⟨false, 30627966160495714⟩), (true, ⟨false, 30627831224959421⟩), (false, ⟨false, 15506177552573415⟩), (false, ⟨false, 15506139975588625⟩), (false, ⟨false, 15506121187096230⟩), (false, ⟨false, 15506111792850032⟩), (false, ⟨false, 15506107095726933⟩), (false, ⟨false, 15506104747165384⟩), (false, ⟨false, 15506103572884609⟩), (false, ⟨false, 15506102985744222⟩), (false, ⟨false, 15506102692174028⟩), (false, ⟨false, 15506102545388931⟩), (false, ⟨false, 15506102471996383⟩), (false, ⟨false, 15506102435300109⟩), (true, ⟨false, 30627763757191275⟩), (true, ⟨false, 30627730023307202⟩), (true, ⟨false, 30627713156365165⟩), (true, ⟨false, 30627704722894147⟩), (true, ⟨false, 30627700506158638⟩), (true, ⟨false, 30627698397790883⟩), (true, ⟨false, 30627697343607006⟩), (true, ⟨false, 30627696816515067⟩), (true, ⟨false, 30627696552969098⟩), (true, ⟨false, 30627696421196113⟩), (true, ⟨false, 30627696355309621⟩), (true, ⟨false, 30627696322366375⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 14424245091873282⟩), (false, ⟨false, 7212122545936641⟩), (false, ⟨false, 6761364886815600⟩), (false, ⟨false, 6648675472035340⟩), (true, ⟨false, 60365789526007980⟩), (true, ⟨false, 56759728253039659⟩), (true, ⟨false, 54956697616555499⟩), (true, ⟨false, 54731318786994979⟩), (true, ⟨false, 54618629372214719⟩), (true, ⟨false, 54562284664824589⟩), (true, ⟨false, 54534112311129524⟩), (true, ⟨false, 54520026134281991⟩)], [(true, ⟨false, 53447715921763579⟩), (true, ⟨false, 53179638368633976⟩), (true, ⟨false, 53045599592069174⟩), (true, ⟨false, 52978580203786773⟩), (true, ⟨false, 52961825356716173⟩), (true, ⟨false, 52953447933180873⟩), (true, ⟨false, 52949259221413223⟩), (true, ⟨false, 52947164865529398⟩), (true, ⟨false, 52943744152428131⟩)], .emptyVarId⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_bn_p43_105 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_105 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_106 : SlimCountTreeJ := .split 2 t_bn_p43_104 t_bn_p43_105

private theorem ok_bn_p43_106 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_106 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_104 ok_bn_p43_105

private def t_bn_p43_107 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_bn_p43_107 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_107 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_108 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30015911811847459⟩), (false, ⟨false, 22623894053250892⟩), (false, ⟨false, 18927885173952608⟩), (false, ⟨false, 17079880734303466⟩), (false, ⟨false, 16848880179347323⟩), (false, ⟨false, 16791130040608287⟩), (false, ⟨false, 16776692505923528⟩), (false, ⟨false, 16769473738581148⟩), (true, ⟨false, 46098013812663711⟩), (true, ⟨false, 38705996054067144⟩), (true, ⟨false, 35009987174768860⟩), (true, ⟨false, 33161982735119718⟩), (true, ⟨false, 32699981625207432⟩), (true, ⟨false, 32692762857865052⟩)], [(false, ⟨false, 16000675016617736⟩), (false, ⟨false, 15616275655636030⟩), (false, ⟨false, 15424075975145177⟩), (false, ⟨false, 15327976134899751⟩), (false, ⟨false, 15279926214777038⟩), (false, ⟨false, 15255901254715681⟩), (false, ⟨false, 15243888774685003⟩), (false, ⟨false, 15237882534669664⟩), (false, ⟨false, 15234879414661994⟩), (false, ⟨false, 15233377854658159⟩), (false, ⟨false, 15232627074656242⟩), (false, ⟨false, 15232251684655283⟩), (true, ⟨false, 32003370576667814⟩), (true, ⟨false, 31658674436069195⟩), (true, ⟨false, 31486326365769886⟩), (true, ⟨false, 31400152330620231⟩), (true, ⟨false, 31357065313045404⟩), (true, ⟨false, 31335521804257990⟩), (true, ⟨false, 31324750049864283⟩), (true, ⟨false, 31319364172667430⟩), (true, ⟨false, 31316671234069003⟩), (true, ⟨false, 31315324764769790⟩), (true, ⟨false, 31314651530120183⟩), (true, ⟨false, 31314314912795380⟩), (false, ⟨false, 15232063989654804⟩), (false, ⟨false, 15231970142154564⟩), (false, ⟨false, 15231923218404444⟩), (false, ⟨false, 15231899756529384⟩), (false, ⟨false, 15231888025591854⟩), (false, ⟨false, 15231882160123089⟩), (false, ⟨false, 15231879227388707⟩), (false, ⟨false, 15231877761021516⟩), (false, ⟨false, 15231877027837920⟩), (false, ⟨false, 15231876661246122⟩), (false, ⟨false, 15231876477950223⟩), (false, ⟨false, 15231876386302274⟩), (true, ⟨false, 31314146604132978⟩), (true, ⟨false, 31314062449801777⟩), (true, ⟨false, 31314020372636177⟩), (true, ⟨false, 31313999334053377⟩), (true, ⟨false, 31313988814761977⟩), (true, ⟨false, 31313983555116277⟩), (true, ⟨false, 31313980925293427⟩), (true, ⟨false, 31313979610382002⟩), (true, ⟨false, 31313978952926289⟩), (true, ⟨false, 31313978624198433⟩), (true, ⟨false, 31313978459834505⟩), (true, ⟨false, 31313978377652541⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 14571479090652651⟩), (false, ⟨false, 7285739545326325⟩), (false, ⟨false, 6830380823743429⟩), (false, ⟨false, 6602701462951981⟩), (false, ⟨false, 6488861782556257⟩), (false, ⟨false, 6431941942358395⟩), (true, ⟨false, 61542446533858518⟩), (true, ⟨false, 57899576761195355⟩), (true, ⟨false, 56078141874863773⟩), (true, ⟨false, 55622783153280877⟩), (true, ⟨false, 55395103792489429⟩), (true, ⟨false, 55281264112093705⟩), (true, ⟨false, 55252804191994774⟩), (true, ⟨false, 55238574231945308⟩)], [(true, ⟨false, 54205123383352877⟩), (true, ⟨false, 53946760671204769⟩), (true, ⟨false, 53817579315130715⟩), (true, ⟨false, 53752988637093688⟩), (true, ⟨false, 53720693298075175⟩), (true, ⟨false, 53704545628565918⟩), (true, ⟨false, 53696471793811290⟩), (true, ⟨false, 53692434876433976⟩), (true, ⟨false, 53690416417745319⟩), (false, ⟨false, 6381692395933720⟩), (false, ⟨false, 6375411202630635⟩), (false, ⟨false, 6372270605979093⟩), (false, ⟨false, 6370700307653322⟩), (true, ⟨false, 53637920722631729⟩), (true, ⟨false, 53624796798853331⟩), (true, ⟨false, 53618234836964132⟩), (true, ⟨false, 53614953856019533⟩), (true, ⟨false, 53613313365547233⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 30496165866845938⟩), (false, ⟨false, 23001134132724886⟩), (false, ⟨false, 19253618265664360⟩), (false, ⟨false, 18316739298899228⟩), (false, ⟨false, 17848299815516662⟩), (false, ⟨false, 17614080073825379⟩), (false, ⟨false, 17555525138402558⟩), (false, ⟨false, 17526247670691148⟩), (true, ⟨false, 45617759757665232⟩), (true, ⟨false, 38122728023544180⟩), (true, ⟨false, 34375212156483654⟩), (true, ⟨false, 32501454222953391⟩), (true, ⟨false, 32486815489097685⟩)], [(false, ⟨false, 16516175034647491⟩), (false, ⟨false, 16263656875636577⟩), (false, ⟨false, 16137397796131120⟩), (false, ⟨false, 16074268256378391⟩), (false, ⟨false, 16042703486502027⟩), (false, ⟨false, 16026921101563845⟩), (false, ⟨false, 16019029909094754⟩), (false, ⟨false, 16015084312860208⟩), (false, ⟨false, 16013111514742935⟩), (false, ⟨false, 16012125115684299⟩), (false, ⟨false, 16011631916154981⟩), (true, ⟨false, 31557255889260407⟩), (true, ⟨false, 31092476089341768⟩), (true, ⟨false, 30860086189382448⟩), (true, ⟨false, 30743891239402788⟩), (true, ⟨false, 30685793764412958⟩), (true, ⟨false, 30656745026918043⟩), (true, ⟨false, 30642220658170586⟩), (true, ⟨false, 30634958473796857⟩), (true, ⟨false, 30631327381609993⟩), (true, ⟨false, 30629511835516561⟩), (true, ⟨false, 30628604062469845⟩), (true, ⟨false, 30628150175946487⟩), (false, ⟨false, 15758867157379408⟩), (false, ⟨false, 15632484777991621⟩), (false, ⟨false, 15569293588297728⟩), (false, ⟨false, 15537697993450781⟩), (false, ⟨false, 15521900196027308⟩), (false, ⟨false, 15514001297315571⟩), (false, ⟨false, 15510051847959703⟩), (false, ⟨false, 15508077123281769⟩), (false, ⟨false, 15507089760942802⟩), (false, ⟨false, 15506596079773318⟩), (false, ⟨false, 15506349239188576⟩), (false, ⟨false, 15506225818896205⟩), (true, ⟨false, 30627923232684808⟩), (true, ⟨false, 30627809761053968⟩), (true, ⟨false, 30627753025238548⟩), (true, ⟨false, 30627724657330838⟩), (true, ⟨false, 30627710473376983⟩), (true, ⟨false, 30627703381400056⟩), (true, ⟨false, 30627699835411592⟩), (true, ⟨false, 30627698062417360⟩), (true, ⟨false, 30627697175920244⟩), (true, ⟨false, 30627696732671686⟩), (true, ⟨false, 30627696511047407⟩), (true, ⟨false, 30627696400235268⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 14952501563236948⟩), (false, ⟨false, 7476250781618474⟩), (false, ⟨false, 6541719433916164⟩), (false, ⟨false, 6308086596990586⟩), (false, ⟨false, 6191270178527797⟩), (false, ⟨false, 6132861969296403⟩), (false, ⟨false, 6103657864680706⟩), (false, ⟨false, 6089055812372857⟩), (true, ⟨false, 61161424061274222⟩), (true, ⟨false, 57423298670464985⟩), (true, ⟨false, 55554235975060366⟩), (true, ⟨false, 54619704627358057⟩), (true, ⟨false, 54152438953506902⟩), (true, ⟨false, 54094030744275507⟩), (true, ⟨false, 54079428691967658⟩), (true, ⟨false, 54072127665813734⟩)], [(true, ⟨false, 53580677342827705⟩), (true, ⟨false, 53334952181334690⟩), (true, ⟨false, 53212089600588183⟩), (true, ⟨false, 53150658310214929⟩), (true, ⟨false, 53119942665028302⟩), (true, ⟨false, 53104584842434989⟩), (true, ⟨false, 53096905931138332⟩), (true, ⟨false, 53093066475490004⟩), (true, ⟨false, 53091146747665840⟩), (true, ⟨false, 52983611993765393⟩), (true, ⟨false, 52929844616815170⟩), (true, ⟨false, 52902960928340058⟩), (true, ⟨false, 52889519084102502⟩), (true, ⟨false, 52882798161983724⟩), (true, ⟨false, 52879437700924335⟩), (true, ⟨false, 52877757470394641⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 0 (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30015911811847459⟩), (false, ⟨false, 22623894053250892⟩), (false, ⟨false, 18927885173952608⟩), (false, ⟨false, 17079880734303466⟩), (false, ⟨false, 16848880179347323⟩), (false, ⟨false, 16791130040608287⟩), (false, ⟨false, 16776692505923528⟩), (false, ⟨false, 16769473738581148⟩), (true, ⟨false, 46098013812663711⟩), (true, ⟨false, 38705996054067144⟩), (true, ⟨false, 35009987174768860⟩), (true, ⟨false, 33161982735119718⟩), (true, ⟨false, 32699981625207432⟩), (true, ⟨false, 32692762857865052⟩)], [(false, ⟨false, 16000675016617736⟩), (false, ⟨false, 15616275655636030⟩), (false, ⟨false, 15424075975145177⟩), (false, ⟨false, 15327976134899751⟩), (false, ⟨false, 15279926214777038⟩), (false, ⟨false, 15255901254715681⟩), (false, ⟨false, 15243888774685003⟩), (false, ⟨false, 15237882534669664⟩), (false, ⟨false, 15234879414661994⟩), (false, ⟨false, 15233377854658159⟩), (false, ⟨false, 15232627074656242⟩), (false, ⟨false, 15232251684655283⟩), (true, ⟨false, 32003370576667814⟩), (true, ⟨false, 31658674436069195⟩), (true, ⟨false, 31486326365769886⟩), (true, ⟨false, 31400152330620231⟩), (true, ⟨false, 31357065313045404⟩), (true, ⟨false, 31335521804257990⟩), (true, ⟨false, 31324750049864283⟩), (true, ⟨false, 31319364172667430⟩), (true, ⟨false, 31316671234069003⟩), (true, ⟨false, 31315324764769790⟩), (true, ⟨false, 31314651530120183⟩), (true, ⟨false, 31314314912795380⟩), (false, ⟨false, 15232063989654804⟩), (false, ⟨false, 15231970142154564⟩), (false, ⟨false, 15231923218404444⟩), (false, ⟨false, 15231899756529384⟩), (false, ⟨false, 15231888025591854⟩), (false, ⟨false, 15231882160123089⟩), (false, ⟨false, 15231879227388707⟩), (false, ⟨false, 15231877761021516⟩), (false, ⟨false, 15231877027837920⟩), (false, ⟨false, 15231876661246122⟩), (false, ⟨false, 15231876477950223⟩), (false, ⟨false, 15231876386302274⟩), (true, ⟨false, 31314146604132978⟩), (true, ⟨false, 31314062449801777⟩), (true, ⟨false, 31314020372636177⟩), (true, ⟨false, 31313999334053377⟩), (true, ⟨false, 31313988814761977⟩), (true, ⟨false, 31313983555116277⟩), (true, ⟨false, 31313980925293427⟩), (true, ⟨false, 31313979610382002⟩), (true, ⟨false, 31313978952926289⟩), (true, ⟨false, 31313978624198433⟩), (true, ⟨false, 31313978459834505⟩), (true, ⟨false, 31313978377652541⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 14571479090652651⟩), (false, ⟨false, 7285739545326325⟩), (false, ⟨false, 6830380823743429⟩), (false, ⟨false, 6602701462951981⟩), (false, ⟨false, 6488861782556257⟩), (false, ⟨false, 6431941942358395⟩), (true, ⟨false, 61542446533858518⟩), (true, ⟨false, 57899576761195355⟩), (true, ⟨false, 56078141874863773⟩), (true, ⟨false, 55622783153280877⟩), (true, ⟨false, 55395103792489429⟩), (true, ⟨false, 55281264112093705⟩), (true, ⟨false, 55252804191994774⟩), (true, ⟨false, 55238574231945308⟩)], [(true, ⟨false, 54205123383352877⟩), (true, ⟨false, 53946760671204769⟩), (true, ⟨false, 53817579315130715⟩), (true, ⟨false, 53752988637093688⟩), (true, ⟨false, 53720693298075175⟩), (true, ⟨false, 53704545628565918⟩), (true, ⟨false, 53696471793811290⟩), (true, ⟨false, 53692434876433976⟩), (true, ⟨false, 53690416417745319⟩), (false, ⟨false, 6381692395933720⟩), (false, ⟨false, 6375411202630635⟩), (false, ⟨false, 6372270605979093⟩), (false, ⟨false, 6370700307653322⟩), (true, ⟨false, 53637920722631729⟩), (true, ⟨false, 53624796798853331⟩), (true, ⟨false, 53618234836964132⟩), (true, ⟨false, 53614953856019533⟩), (true, ⟨false, 53613313365547233⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 30496165866845938⟩), (false, ⟨false, 23001134132724886⟩), (false, ⟨false, 19253618265664360⟩), (false, ⟨false, 18316739298899228⟩), (false, ⟨false, 17848299815516662⟩), (false, ⟨false, 17614080073825379⟩), (false, ⟨false, 17555525138402558⟩), (false, ⟨false, 17526247670691148⟩), (true, ⟨false, 45617759757665232⟩), (true, ⟨false, 38122728023544180⟩), (true, ⟨false, 34375212156483654⟩), (true, ⟨false, 32501454222953391⟩), (true, ⟨false, 32486815489097685⟩)], [(false, ⟨false, 16516175034647491⟩), (false, ⟨false, 16263656875636577⟩), (false, ⟨false, 16137397796131120⟩), (false, ⟨false, 16074268256378391⟩), (false, ⟨false, 16042703486502027⟩), (false, ⟨false, 16026921101563845⟩), (false, ⟨false, 16019029909094754⟩), (false, ⟨false, 16015084312860208⟩), (false, ⟨false, 16013111514742935⟩), (false, ⟨false, 16012125115684299⟩), (false, ⟨false, 16011631916154981⟩), (true, ⟨false, 31557255889260407⟩), (true, ⟨false, 31092476089341768⟩), (true, ⟨false, 30860086189382448⟩), (true, ⟨false, 30743891239402788⟩), (true, ⟨false, 30685793764412958⟩), (true, ⟨false, 30656745026918043⟩), (true, ⟨false, 30642220658170586⟩), (true, ⟨false, 30634958473796857⟩), (true, ⟨false, 30631327381609993⟩), (true, ⟨false, 30629511835516561⟩), (true, ⟨false, 30628604062469845⟩), (true, ⟨false, 30628150175946487⟩), (false, ⟨false, 15758867157379408⟩), (false, ⟨false, 15632484777991621⟩), (false, ⟨false, 15569293588297728⟩), (false, ⟨false, 15537697993450781⟩), (false, ⟨false, 15521900196027308⟩), (false, ⟨false, 15514001297315571⟩), (false, ⟨false, 15510051847959703⟩), (false, ⟨false, 15508077123281769⟩), (false, ⟨false, 15507089760942802⟩), (false, ⟨false, 15506596079773318⟩), (false, ⟨false, 15506349239188576⟩), (false, ⟨false, 15506225818896205⟩), (true, ⟨false, 30627923232684808⟩), (true, ⟨false, 30627809761053968⟩), (true, ⟨false, 30627753025238548⟩), (true, ⟨false, 30627724657330838⟩), (true, ⟨false, 30627710473376983⟩), (true, ⟨false, 30627703381400056⟩), (true, ⟨false, 30627699835411592⟩), (true, ⟨false, 30627698062417360⟩), (true, ⟨false, 30627697175920244⟩), (true, ⟨false, 30627696732671686⟩), (true, ⟨false, 30627696511047407⟩), (true, ⟨false, 30627696400235268⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 14952501563236948⟩), (false, ⟨false, 7476250781618474⟩), (false, ⟨false, 6541719433916164⟩), (false, ⟨false, 6308086596990586⟩), (false, ⟨false, 6191270178527797⟩), (false, ⟨false, 6132861969296403⟩), (false, ⟨false, 6103657864680706⟩), (false, ⟨false, 6089055812372857⟩), (true, ⟨false, 61161424061274222⟩), (true, ⟨false, 57423298670464985⟩), (true, ⟨false, 55554235975060366⟩), (true, ⟨false, 54619704627358057⟩), (true, ⟨false, 54152438953506902⟩), (true, ⟨false, 54094030744275507⟩), (true, ⟨false, 54079428691967658⟩), (true, ⟨false, 54072127665813734⟩)], [(true, ⟨false, 53580677342827705⟩), (true, ⟨false, 53334952181334690⟩), (true, ⟨false, 53212089600588183⟩), (true, ⟨false, 53150658310214929⟩), (true, ⟨false, 53119942665028302⟩), (true, ⟨false, 53104584842434989⟩), (true, ⟨false, 53096905931138332⟩), (true, ⟨false, 53093066475490004⟩), (true, ⟨false, 53091146747665840⟩), (true, ⟨false, 52983611993765393⟩), (true, ⟨false, 52929844616815170⟩), (true, ⟨false, 52902960928340058⟩), (true, ⟨false, 52889519084102502⟩), (true, ⟨false, 52882798161983724⟩), (true, ⟨false, 52879437700924335⟩), (true, ⟨false, 52877757470394641⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p43_108 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_108 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_109 : SlimCountTreeJ := .split 2 t_bn_p43_107 t_bn_p43_108

private theorem ok_bn_p43_109 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_109 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_107 ok_bn_p43_108

private def t_bn_p43_110 : SlimCountTreeJ := .split 3 t_bn_p43_106 t_bn_p43_109

private theorem ok_bn_p43_110 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_110 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_106 ok_bn_p43_109

private def t_bn_p43_111 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p43_111 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 4000000⟩, lamU := ⟨1487052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_111 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_112 : SlimCountTreeJ := .split 1 t_bn_p43_110 t_bn_p43_111

private theorem ok_bn_p43_112 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_112 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 4000000⟩, lamU := ⟨1487052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_110 ok_bn_p43_111

private def t_bn_p43_113 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_bn_p43_113 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_113 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_114 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 14072315588938811⟩), (false, ⟨false, 7036157794469405⟩), (false, ⟨false, 6156638070160729⟩), (false, ⟨false, 6101668087391436⟩), (false, ⟨false, 6074183096006790⟩), (false, ⟨false, 6067311848160628⟩), (true, ⟨false, 60013860023073509⟩), (true, ⟨false, 56495781125838806⟩), (true, ⟨false, 54736741677221454⟩), (true, ⟨false, 53857221952912778⟩), (true, ⟨false, 53802251970143485⟩), (true, ⟨false, 53795380722297323⟩)], [(true, ⟨false, 52813651186276994⟩), (true, ⟨false, 52568218802271912⟩), (true, ⟨false, 52445502610269371⟩), (true, ⟨false, 52384144514268100⟩), (true, ⟨false, 52353465466267465⟩), (true, ⟨false, 52338125942267147⟩), (true, ⟨false, 52330456180266988⟩), (true, ⟨false, 52326621299266909⟩), (true, ⟨false, 52324703858766869⟩), (false, ⟨false, 6043611411253750⟩), (false, ⟨false, 6031761192800311⟩), (false, ⟨false, 6028798638186951⟩), (true, ⟨false, 52274835425761930⟩), (true, ⟨false, 52249901209259460⟩), (true, ⟨false, 52237434101008225⟩), (true, ⟨false, 52231200546882608⟩), (true, ⟨false, 52228083769819799⟩), (true, ⟨false, 52226525381288395⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_bn_p43_114 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_114 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_115 : SlimCountTreeJ := .split 2 t_bn_p43_113 t_bn_p43_114

private theorem ok_bn_p43_115 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_115 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_113 ok_bn_p43_114

private def t_bn_p43_116 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 23)⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 1 (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) .leafJointInward))

private theorem ok_bn_p43_116 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_116 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_117 : SlimCountTreeJ := .split 3 t_bn_p43_115 t_bn_p43_116

private theorem ok_bn_p43_117 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_117 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_115 ok_bn_p43_116

private def t_bn_p43_118 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p43_118 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 4000000⟩, lamU := ⟨1487052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_118 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_119 : SlimCountTreeJ := .split 1 t_bn_p43_117 t_bn_p43_118

private theorem ok_bn_p43_119 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_119 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 4000000⟩, lamU := ⟨1487052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_117 ok_bn_p43_118

private def t_bn_p43_120 : SlimCountTreeJ := .split 3 t_bn_p43_112 t_bn_p43_119

private theorem ok_bn_p43_120 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_120 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_112 ok_bn_p43_119

private def t_bn_p43_121 : SlimCountTreeJ := .split 1 t_bn_p43_103 t_bn_p43_120

private theorem ok_bn_p43_121 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      spec_bn_p43.rootBoxShift t_bn_p43_121 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨371763, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_103 ok_bn_p43_120

private def t_bn_p43_122 : SlimCountTreeJ :=
  (.split 3 (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.leafRhoFloor ⟨81690141, 1000000000⟩ ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩))

private theorem ok_bn_p43_122 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨371763, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_122 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_123 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p43_123 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_123 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_124 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54800992294591113⟩), (false, ⟨false, 53685127980530509⟩), (false, ⟨false, 53406161902015358⟩), (false, ⟨false, 53266678862757782⟩), (false, ⟨false, 53249243482850585⟩), (true, ⟨false, 26780743537454476⟩), (true, ⟨false, 25664879223393872⟩), (true, ⟨false, 25106947066363570⟩), (true, ⟨false, 24967464027105994⟩), (true, ⟨false, 24897722507477206⟩)], [(false, ⟨false, 53133257342296067⟩), (false, ⟨false, 53075264272018808⟩), (false, ⟨false, 53046267736880179⟩), (false, ⟨false, 53031769469310864⟩), (false, ⟨false, 53024520335526207⟩), (false, ⟨false, 53010131796056171⟩), (false, ⟨false, 53002937526321153⟩)], (.coupledZero 14)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p43_124 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_124 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_125 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 13274379276595315⟩), (false, ⟨false, 6637189638297657⟩), (false, ⟨false, 4977892228723242⟩), (false, ⟨false, 4148243523936035⟩), (false, ⟨false, 4044537435837634⟩), (false, ⟨false, 4018610913813033⟩), (false, ⟨false, 4005647652800733⟩), (false, ⟨false, 3999166022294583⟩), (true, ⟨false, 53964940023913293⟩), (true, ⟨false, 47327750385615635⟩), (true, ⟨false, 46498101680828427⟩), (true, ⟨false, 46083277328434823⟩), (true, ⟨false, 45875865152238021⟩), (true, ⟨false, 45849938630213420⟩), (true, ⟨false, 45836975369201120⟩)], [(true, ⟨false, 45193673541465727⟩), (true, ⟨false, 44872022627598030⟩), (true, ⟨false, 44791609899131106⟩), (true, ⟨false, 44751403534897644⟩), (true, ⟨false, 44731300352780913⟩), (true, ⟨false, 44721248761722547⟩), (true, ⟨false, 44716222966193364⟩), (true, ⟨false, 44713710068428773⟩), (true, ⟨false, 44712453619546477⟩), (false, ⟨false, 3874192084097877⟩), (false, ⟨false, 3866381212960582⟩), (false, ⟨false, 3865404854068420⟩), (true, ⟨false, 44704598360030405⟩), (true, ⟨false, 44702634545151387⟩), (true, ⟨false, 44701652637711878⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_125 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_125 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_126 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_126 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_126 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_127 : SlimCountTreeJ := .split 3 t_bn_p43_125 t_bn_p43_126

private theorem ok_bn_p43_127 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_127 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_125 ok_bn_p43_126

private def t_bn_p43_128 : SlimCountTreeJ := .split 2 t_bn_p43_124 t_bn_p43_127

private theorem ok_bn_p43_128 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_128 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_124 ok_bn_p43_127

private def t_bn_p43_129 : SlimCountTreeJ := .split 1 t_bn_p43_123 t_bn_p43_128

private theorem ok_bn_p43_129 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_129 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 8000000⟩, lamU := ⟨1115289, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 8000000⟩, lamU := ⟨1487052, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_123 ok_bn_p43_128

private def t_bn_p43_130 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p43_130 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_130 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_131 : SlimCountTreeJ := .split 3 t_bn_p43_129 t_bn_p43_130

private theorem ok_bn_p43_131 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_131 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_129 ok_bn_p43_130

private def t_bn_p43_132 : SlimCountTreeJ := .split 1 t_bn_p43_122 t_bn_p43_131

private theorem ok_bn_p43_132 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨371763, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_132 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨371763, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 4000000⟩, lamU := ⟨743526, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_122 ok_bn_p43_131

private def t_bn_p43_133 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p43_133 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨371763, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_133 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_134 : SlimCountTreeJ := .split 3 t_bn_p43_132 t_bn_p43_133

private theorem ok_bn_p43_134 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨371763, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_134 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨371763, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨371763, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_132 ok_bn_p43_133

private def t_bn_p43_135 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.split 1 (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)))

private theorem ok_bn_p43_135 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_135 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_136 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p43_136 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 4000000⟩, lamU := ⟨1487052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_136 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_137 : SlimCountTreeJ := .split 1 t_bn_p43_135 t_bn_p43_136

private theorem ok_bn_p43_137 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_137 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨743526, 4000000⟩, lamU := ⟨1115289, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1115289, 4000000⟩, lamU := ⟨1487052, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_135 ok_bn_p43_136

private def t_bn_p43_138 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_138 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_138 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_139 : SlimCountTreeJ := .split 3 t_bn_p43_137 t_bn_p43_138

private theorem ok_bn_p43_139 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ } t_bn_p43_139 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_137 ok_bn_p43_138

private def t_bn_p43_140 : SlimCountTreeJ := .split 1 t_bn_p43_134 t_bn_p43_139

private theorem ok_bn_p43_140 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      spec_bn_p43.rootBoxShift t_bn_p43_140 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨371763, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨371763, 2000000⟩, lamU := ⟨743526, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨132037, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_134 ok_bn_p43_139

private def t_bn_p43_141 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_141 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 8
      spec_bn_p43.rootBoxShift t_bn_p43_141 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_142 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_142 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 9
      spec_bn_p43.rootBoxShift t_bn_p43_142 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_143 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_143 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 10
      spec_bn_p43.rootBoxShift t_bn_p43_143 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_144 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_144 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 11
      spec_bn_p43.rootBoxShift t_bn_p43_144 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_145 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_145 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 12
      spec_bn_p43.rootBoxShift t_bn_p43_145 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_146 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_146 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 13
      spec_bn_p43.rootBoxShift t_bn_p43_146 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_147 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_147 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 14
      spec_bn_p43.rootBoxShift t_bn_p43_147 = true := by
  prawitz_kernel_rfl

private def roots_bn_p43 : List SlimCountTreeJ :=
  [t_bn_p43_1, t_bn_p43_2, t_bn_p43_3, t_bn_p43_4, t_bn_p43_5, t_bn_p43_10, t_bn_p43_121, t_bn_p43_140, t_bn_p43_141, t_bn_p43_142, t_bn_p43_143, t_bn_p43_144, t_bn_p43_145, t_bn_p43_146, t_bn_p43_147]

private theorem roots_bn_p43_ok :
    checkJointCountForestFast spec_bn_p43 roots_bn_p43 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p43_eq rc0_bn_p43_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p43_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p43_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p43_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p43_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p43_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p43_10
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p43_121
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p43_140
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p43_141
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p43_142
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p43_143
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p43_144
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p43_145
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p43_146
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_bn_p43_147
    (by decide))))))))))))))))

theorem bn_p43_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p43 P H) :
    Real.sqrt (spec_bn_p43.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p43.n H - gaussianCDF (H / Real.sqrt (spec_bn_p43.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p43_ok

end BerryEsseen.Data.Finite12To14.N14

end
