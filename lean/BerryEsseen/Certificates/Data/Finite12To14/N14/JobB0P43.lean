module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p43 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨43, 100⟩, pU := ⟨44, 100⟩,
    lamMax := ⟨278953, 1000000⟩, d0 := ⟨19557, 200000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨21, 10⟩,
    outer0 := ⟨95733, 250000⟩, outer1 := ⟨506973, 1000000⟩,
    hMinus := ⟨59353, 40000⟩, hPlus := ⟨59353, 40000⟩,
    dCap := ⟨879177, 1000000⟩,
    bCharge := ⟨359, 125000⟩, gCharge := ⟨1792323, 200000⟩, hCharge := ⟨1570703, 500000⟩,
    gapA := ⟨327797, 500000⟩, gapB := ⟨909217, 1000000⟩,
    quads := [
    { a := ⟨false, 653101, 1000000⟩, fPlus := ⟨false, 60221, 200000⟩, fMinus := ⟨false, 47603, 100000⟩, qBudget := ⟨220327, 500000⟩ },
    { a := ⟨false, 178819, 250000⟩, fPlus := ⟨false, 60221, 200000⟩, fMinus := ⟨false, 47603, 100000⟩, qBudget := ⟨21427, 40000⟩ },
    { a := ⟨false, 653319, 1000000⟩, fPlus := ⟨false, 301057, 1000000⟩, fMinus := ⟨false, 238089, 500000⟩, qBudget := ⟨4409, 10000⟩ },
    { a := ⟨false, 71553, 100000⟩, fPlus := ⟨false, 301057, 1000000⟩, fMinus := ⟨false, 238089, 500000⟩, qBudget := ⟨535939, 1000000⟩ },
    { a := ⟨false, 531953, 1000000⟩, fPlus := ⟨false, 299271, 1000000⟩, fMinus := ⟨false, 481769, 1000000⟩, qBudget := ⟨450157, 1000000⟩ },
    { a := ⟨false, 585619, 1000000⟩, fPlus := ⟨false, 299271, 1000000⟩, fMinus := ⟨false, 481769, 1000000⟩, qBudget := ⟨109181, 200000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 8629, 125000⟩, ⟨false, 2799, 15625⟩)),
    useAlloc := false }

private def sqN_b0_p43 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_b0_p43_eq :
    sqN_b0_p43 = sqrtCheckedF (DInterval.ofNat spec_b0_p43.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p43 : ProbSlabCache :=
  { n := 14, pL := ⟨43, 100⟩, pU := ⟨44, 100⟩,
    massTbl := [(⟨false, 343899954154267⟩, ⟨false, 440603273295804⟩), (⟨false, 3782899495696930⟩, ⟨false, 4653388956562710⟩), (⟨false, 19319808138737925⟩, ⟨false, 22817933567706641⟩), (⟨false, 60719397007461920⟩, ⟨false, 68854115327114572⟩), (⟨false, 131197268533980649⟩, ⟨false, 142842090130373634⟩), (⟨false, 206167136267682590⟩, ⟨false, 215516135986179028⟩), (⟨false, 242982696315484125⟩, ⟨false, 243873522300149742⟩), (⟨false, 210256871356515984⟩, ⟨false, 218188543630234320⟩), (⟨false, 138787978680507156⟩, ⟨false, 150004623745784808⟩), (⟨false, 69799802143413342⟩, ⟨false, 78573850533506328⟩), (⟨false, 26327995545322471⟩, ⟨false, 30868298423877915⟩), (⟨false, 7222352844968716⟩, ⟨false, 8819513835393716⟩), (⟨false, 1362110404972135⟩, ⟨false, 1732404503380915⟩), (⟨false, 158085688026462⟩, ⟨false, 209411533375716⟩), (⟨false, 8518401735761⟩, ⟨false, 11752688097617⟩)],
    cumHiTbl := [⟨false, 440603273295804⟩, ⟨false, 5093992229858514⟩, ⟨false, 27911925797565155⟩, ⟨false, 96766041124679727⟩, ⟨false, 239608131255053361⟩, ⟨false, 455124267241232389⟩, ⟨false, 698997789541382131⟩, ⟨false, 909254660897901547⟩, ⟨false, 1048042639578411706⟩, ⟨false, 1117842441721827050⟩, ⟨false, 1144170437267150522⟩, ⟨false, 1151392790112119602⟩, ⟨false, 1152754900517091919⟩, ⟨false, 1152912986205118395⟩, ⟨false, 1152921504606854158⟩],
    cdfMidTbl := [⟨⟨false, 389473586040815⟩, ⟨false, 389473586040817⟩⟩, ⟨⟨false, 4587516309914387⟩, ⟨false, 4587516309914403⟩⟩, ⟨⟨false, 25596305339564809⟩, ⟨false, 25596305339564916⟩⟩, ⟨⟨false, 90295938811408725⟩, ⟨false, 90295938811409196⟩⟩, ⟨⟨false, 227281667202015821⟩, ⟨false, 227281667202017293⟩⟩, ⟨⟨false, 438215443661888287⟩, ⟨false, 438215443661891761⟩⟩, ⟨⟨false, 681815955414220021⟩, ⟨false, 681815955414226498⟩⟩, ⟨⟨false, 896159768536371877⟩, ⟨false, 896159768536381786⟩⟩, ⟨⟨false, 1040557315208263390⟩, ⟨false, 1040557315208276302⟩⟩, ⟨⟨false, 1114672870137198910⟩, ⟨false, 1114672870137213824⟩⟩, ⟨⟨false, 1143204079335505725⟩, ⟨false, 1143204079335521640⟩⟩, ⟨⟨false, 1151191899770751649⟩, ⟨false, 1151191899770767928⟩⟩, ⟨⟨false, 1152729378482845428⟩, ⟨false, 1152729378482861798⟩⟩, ⟨⟨false, 1152911489644114528⟩, ⟨false, 1152911489644130926⟩⟩, ⟨⟨false, 1152921504606839188⟩, ⟨false, 1152921504606855587⟩⟩] }

private theorem rc0_b0_p43_eq :
    rc0_b0_p43 = buildProbSlabCache spec_b0_p43.n
      spec_b0_p43.rootBoxShift.pL spec_b0_p43.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p43_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_1 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 0
      spec_b0_p43.rootBoxShift t_b0_p43_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_2 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 1
      spec_b0_p43.rootBoxShift t_b0_p43_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_3 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 2
      spec_b0_p43.rootBoxShift t_b0_p43_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_4 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 3
      spec_b0_p43.rootBoxShift t_b0_p43_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_5 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 4
      spec_b0_p43.rootBoxShift t_b0_p43_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_6 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))))) (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)) .leafJointInward)))

private theorem ok_b0_p43_6 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 5
      spec_b0_p43.rootBoxShift t_b0_p43_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_7 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p43_7 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨278953, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_8 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_b0_p43_8 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_9 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p43_9 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_10 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 29882667], [0, 0, 0, 28791696], [0, 0, 0, 27700725], [0, 0, 0, 26609754], [0, 0, 0, 25518783]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 21699985], [0, 0, 0, 20907913], [0, 0, 0, 20115840], [0, 0, 0, 19323768], [0, 0, 0, 18531696]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 29631620], [0, 0, 0, 28555852], [0, 0, 0, 27480085], [0, 0, 0, 26404317], [0, 0, 0, 25328550]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 21516242], [0, 0, 0, 20735208], [0, 0, 0, 19954174], [0, 0, 0, 19173140], [0, 0, 0, 18392106]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))))

private theorem ok_b0_p43_10 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_11 : SlimCountTreeJ := .split 1 t_b0_p43_9 t_b0_p43_10

private theorem ok_b0_p43_11 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_9 ok_b0_p43_10

private def t_b0_p43_12 : SlimCountTreeJ := .split 3 t_b0_p43_8 t_b0_p43_11

private theorem ok_b0_p43_12 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_8 ok_b0_p43_11

private def t_b0_p43_13 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩)))

private theorem ok_b0_p43_13 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_14 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p43_14 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_15 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p43_15 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_16 : SlimCountTreeJ := .split 1 t_b0_p43_14 t_b0_p43_15

private theorem ok_b0_p43_16 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_14 ok_b0_p43_15

private def t_b0_p43_17 : SlimCountTreeJ := .split 3 t_b0_p43_13 t_b0_p43_16

private theorem ok_b0_p43_17 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_13 ok_b0_p43_16

private def t_b0_p43_18 : SlimCountTreeJ := .split 2 t_b0_p43_12 t_b0_p43_17

private theorem ok_b0_p43_18 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_12 ok_b0_p43_17

private def t_b0_p43_19 : SlimCountTreeJ := .split 1 t_b0_p43_7 t_b0_p43_18

private theorem ok_b0_p43_19 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨278953, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_7 ok_b0_p43_18

private def t_b0_p43_20 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p43_20 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_20 = true := by
  prawitz_kernel_rfl

private def pc_b0_p43_21 : ProbSlabCache :=
  { n := 14, pL := ⟨86, 200⟩, pU := ⟨87, 200⟩,
    massTbl := [(⟨false, 389473586040815⟩, ⟨false, 440603273295804⟩), (⟨false, 4198042723873572⟩, ⟨false, 4653388956562710⟩), (⟨false, 21008789029650422⟩, ⟨false, 22817933567706641⟩), (⟨false, 64699633471843916⟩, ⟨false, 68854115327114572⟩), (⟨false, 136985728390607096⟩, ⟨false, 142842090130373634⟩), (⟨false, 210933776459872466⟩, ⟨false, 215516135986179028⟩), (⟨false, 243600511752331734⟩, ⟨false, 243873522300149742⟩), (⟨false, 210256871356515984⟩, ⟨false, 214343813122155288⟩), (⟨false, 138787978680507156⟩, ⟨false, 144397546671894516⟩), (⟨false, 69799802143413342⟩, ⟨false, 74115554928937522⟩), (⟨false, 26327995545322471⟩, ⟨false, 28531209198307816⟩), (⟨false, 7222352844968716⟩, ⟨false, 7987820435246288⟩), (⟨false, 1362110404972135⟩, ⟨false, 1537478712093870⟩), (⟨false, 158085688026462⟩, ⟨false, 182111161269128⟩), (⟨false, 8518401735761⟩, ⟨false, 10014962724661⟩)],
    cumHiTbl := [⟨false, 440603273295804⟩, ⟨false, 5093992229858514⟩, ⟨false, 27911925797565155⟩, ⟨false, 96766041124679727⟩, ⟨false, 239608131255053361⟩, ⟨false, 455124267241232389⟩, ⟨false, 698997789541382131⟩, ⟨false, 909254660897901547⟩, ⟨false, 1048042639578411706⟩, ⟨false, 1117842441721827050⟩, ⟨false, 1144170437267150522⟩, ⟨false, 1151392790112119602⟩, ⟨false, 1152754900517091919⟩, ⟨false, 1152912986205118395⟩, ⟨false, 1152921504606854158⟩],
    cdfMidTbl := [⟨⟨false, 414306609717327⟩, ⟨false, 414306609717329⟩⟩, ⟨⟨false, 4834793872868727⟩, ⟨false, 4834793872868743⟩⟩, ⟨⟨false, 26732758310814687⟩, ⟨false, 26732758310814885⟩⟩, ⟨⟨false, 93487786465258043⟩, ⟨false, 93487786465258605⟩⟩, ⟨⟨false, 233393974326387733⟩, ⟨false, 233393974326389296⟩⟩, ⟨⟨false, 446643053621325419⟩, ⟨false, 446643053621328984⟩⟩, ⟨⟨false, 690423388762452203⟩, ⟨false, 690423388762458771⟩⟩, ⟨⟨false, 902753145738741155⟩, ⟨false, 902753145738751155⟩⟩, ⟨⟨false, 1044345290947045946⟩, ⟨false, 1044345290947058949⟩⟩, ⟨⟨false, 1116284912447889042⟩, ⟨false, 1116284912447904047⟩⟩, ⟨⟨false, 1143698028129928129⟩, ⟨false, 1143698028129944135⟩⟩, ⟨⟨false, 1151295095030997593⟩, ⟨false, 1151295095031014327⟩⟩, ⟨⟨false, 1152742553812809272⟩, ⟨false, 1152742553812826188⟩⟩, ⟨⟨false, 1152912266025112500⟩, ⟨false, 1152912266025129444⟩⟩, ⟨⟨false, 1152921504606839517⟩, ⟨false, 1152921504606856462⟩⟩] }

private theorem pc_b0_p43_21_eq :
    pc_b0_p43_21 = buildProbSlabCache spec_b0_p43.n ⟨86, 200⟩ ⟨87, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p43_22 : ProbSlabCache :=
  { n := 14, pL := ⟨87, 200⟩, pU := ⟨88, 200⟩,
    massTbl := [(⟨false, 343899954154267⟩, ⟨false, 389473586040817⟩), (⟨false, 3782899495696930⟩, ⟨false, 4198042723873586⟩), (⟨false, 19319808138737925⟩, ⟨false, 21008789029650513⟩), (⟨false, 60719397007461920⟩, ⟨false, 64699633471844280⟩), (⟨false, 131197268533980649⟩, ⟨false, 136985728390608097⟩), (⟨false, 206167136267682590⟩, ⟨false, 210933776459874468⟩), (⟨false, 242982696315484125⟩, ⟨false, 243600511752334737⟩), (⟨false, 214343813122151856⟩, ⟨false, 218188543630234320⟩), (⟨false, 144397546671891513⟩, ⟨false, 150004623745784808⟩), (⟨false, 74115554928935520⟩, ⟨false, 78573850533506328⟩), (⟨false, 28531209198306815⟩, ⟨false, 30868298423877915⟩), (⟨false, 7987820435245924⟩, ⟨false, 8819513835393716⟩), (⟨false, 1537478712093779⟩, ⟨false, 1732404503380915⟩), (⟨false, 182111161269100⟩, ⟨false, 209411533375716⟩), (⟨false, 10014962724660⟩, ⟨false, 11752688097617⟩)],
    cumHiTbl := [⟨false, 389473586040817⟩, ⟨false, 4587516309914403⟩, ⟨false, 25596305339564916⟩, ⟨false, 90295938811409196⟩, ⟨false, 227281667202017293⟩, ⟨false, 438215443661891761⟩, ⟨false, 681815955414226498⟩, ⟨false, 896159768536381786⟩, ⟨false, 1040557315208276302⟩, ⟨false, 1114672870137213824⟩, ⟨false, 1143204079335521640⟩, ⟨false, 1151191899770767928⟩, ⟨false, 1152729378482861798⟩, ⟨false, 1152911489644130926⟩, ⟨false, 1152921504606855587⟩],
    cdfMidTbl := [⟨⟨false, 366028679279375⟩, ⟨false, 366028679279377⟩⟩, ⟨⟨false, 4351674298099233⟩, ⟨false, 4351674298099263⟩⟩, ⟨⟨false, 24501327148799606⟩, ⟨false, 24501327148799818⟩⟩, ⟨⟨false, 87189136017645130⟩, ⟨false, 87189136017646070⟩⟩, ⟨⟨false, 221271393876008945⟩, ⟨false, 221271393876011887⟩⟩, ⟨⟨false, 429843794989018879⟩, ⟨false, 429843794989025825⟩⟩, ⟨⟨false, 673178262954196468⟩, ⟨false, 673178262954209420⟩⟩, ⟨⟨false, 889475567812131340⟩, ⟨false, 889475567812151156⟩⟩, ⟨⟨false, 1036677900284891905⟩, ⟨false, 1036677900284917727⟩⟩, ⟨⟨false, 1113005035641137679⟩, ⟨false, 1113005035641167505⟩⟩, ⟨⟨false, 1142687810501899702⟩, ⟨false, 1142687810501931530⟩⟩, ⟨⟨false, 1151082938745347466⟩, ⟨false, 1151082938745380022⟩⟩, ⟨⟨false, 1152715324792684511⟩, ⟨false, 1152715324792717249⟩⟩, ⟨⟨false, 1152910653037665009⟩, ⟨false, 1152910653037697775⟩⟩, ⟨⟨false, 1152921504606830592⟩, ⟨false, 1152921504606863360⟩⟩] }

private theorem pc_b0_p43_22_eq :
    pc_b0_p43_22 = buildProbSlabCache spec_b0_p43.n ⟨87, 200⟩ ⟨88, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p43_23 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))))))

private theorem ok_b0_p43_23 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_21 spec_b0_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨278953, 8000000⟩, lamU := ⟨557906, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_24 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))))))

private theorem ok_b0_p43_24 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_22 spec_b0_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨278953, 8000000⟩, lamU := ⟨557906, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_25 : SlimCountTreeJ := .split 0 t_b0_p43_23 t_b0_p43_24

private theorem ok_b0_p43_25 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 8000000⟩, lamU := ⟨557906, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_25 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨278953, 8000000⟩, lamU := ⟨557906, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨278953, 8000000⟩, lamU := ⟨557906, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_21_eq pc_b0_p43_22_eq ok_b0_p43_23 ok_b0_p43_24

private def t_b0_p43_26 : SlimCountTreeJ := .split 1 t_b0_p43_20 t_b0_p43_25

private theorem ok_b0_p43_26 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨278953, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 8000000⟩, lamU := ⟨557906, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_20 ok_b0_p43_25

private def t_b0_p43_27 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))))

private theorem ok_b0_p43_27 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_21 spec_b0_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_27 = true := by
  prawitz_kernel_rfl

private def pc_b0_p43_28 : ProbSlabCache :=
  { n := 14, pL := ⟨172, 400⟩, pU := ⟨173, 400⟩,
    massTbl := [(⟨false, 414306609717327⟩, ⟨false, 440603273295804⟩), (⟨false, 4420487263151400⟩, ⟨false, 4653388956562710⟩), (⟨false, 21897964437945960⟩, ⟨false, 22817933567706641⟩), (⟨false, 66755028154443356⟩, ⟨false, 68854115327114572⟩), (⟨false, 139906187861129690⟩, ⟨false, 142842090130373634⟩), (⟨false, 213249079294937686⟩, ⟨false, 215516135986179028⟩), (⟨false, 243780335141126784⟩, ⟨false, 243873522300149742⟩), (⟨false, 210256871356515984⟩, ⟨false, 212329756976292384⟩), (⟨false, 138787978680507156⟩, ⟨false, 141592145208307794⟩), (⟨false, 69799802143413342⟩, ⟨false, 71939621500845098⟩), (⟨false, 26327995545322471⟩, ⟨false, 27413115682040088⟩), (⟨false, 7222352844968716⟩, ⟨false, 7597066901070192⟩), (⟨false, 1362110404972135⟩, ⟨false, 1447458781811861⟩), (⟨false, 158085688026462⟩, ⟨false, 169712212303256⟩), (⟨false, 8518401735761⟩, ⟨false, 9238581727018⟩)],
    cumHiTbl := [⟨false, 440603273295804⟩, ⟨false, 5093992229858514⟩, ⟨false, 27911925797565155⟩, ⟨false, 96766041124679727⟩, ⟨false, 239608131255053361⟩, ⟨false, 455124267241232389⟩, ⟨false, 698997789541382131⟩, ⟨false, 909254660897901547⟩, ⟨false, 1048042639578411706⟩, ⟨false, 1117842441721827050⟩, ⟨false, 1144170437267150522⟩, ⟨false, 1151392790112119602⟩, ⟨false, 1152754900517091919⟩, ⟨false, 1152912986205118395⟩, ⟨false, 1152921504606854158⟩],
    cdfMidTbl := [⟨⟨false, 427267121803529⟩, ⟨false, 427267121803531⟩⟩, ⟨⟨false, 4962871953256371⟩, ⟨false, 4962871953256401⟩⟩, ⟨⟨false, 27316924336845388⟩, ⟨false, 27316924336845509⟩⟩, ⟨⟨false, 95116028269489108⟩, ⟨false, 95116028269489593⟩⟩, ⟨⟨false, 236488335645522842⟩, ⟨false, 236488335645524328⟩⟩, ⟨⟨false, 450877109468518614⟩, ⟨false, 450877109468522102⟩⟩, ⟨⟨false, 694714890684784851⟩, ⟨false, 694714890684791342⟩⟩, ⟨⟨false, 906015448347859731⟩, ⟨false, 906015448347869654⟩⟩, ⟨⟨false, 1046205241412782332⟩, ⟨false, 1046205241412795258⟩⟩, ⟨⟨false, 1117070411533513318⟩, ⟨false, 1117070411533528246⟩⟩, ⟨⟨false, 1143936877128735571⟩, ⟨false, 1143936877128751500⟩⟩, ⟨⟨false, 1151344613896249199⟩, ⟨false, 1151344613896265492⟩⟩, ⟨⟨false, 1152748827734047061⟩, ⟨false, 1152748827734063536⟩⟩, ⟨⟨false, 1152912632898557713⟩, ⟨false, 1152912632898574216⟩⟩, ⟨⟨false, 1152921504606839687⟩, ⟨false, 1152921504606856191⟩⟩] }

private theorem pc_b0_p43_28_eq :
    pc_b0_p43_28 = buildProbSlabCache spec_b0_p43.n ⟨172, 400⟩ ⟨173, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p43_29 : ProbSlabCache :=
  { n := 14, pL := ⟨173, 400⟩, pU := ⟨174, 400⟩,
    massTbl := [(⟨false, 389473586040815⟩, ⟨false, 414306609717329⟩), (⟨false, 4198042723873572⟩, ⟨false, 4420487263151414⟩), (⟨false, 21008789029650422⟩, ⟨false, 21897964437946142⟩), (⟨false, 64699633471843916⟩, ⟨false, 66755028154443720⟩), (⟨false, 136985728390607096⟩, ⟨false, 139906187861130691⟩), (⟨false, 210933776459872466⟩, ⟨false, 213249079294939688⟩), (⟨false, 243600511752331734⟩, ⟨false, 243780335141129787⟩), (⟨false, 212329756976288952⟩, ⟨false, 214343813122155288⟩), (⟨false, 141592145208304791⟩, ⟨false, 144397546671894516⟩), (⟨false, 71939621500843096⟩, ⟨false, 74115554928937522⟩), (⟨false, 27413115682039087⟩, ⟨false, 28531209198307816⟩), (⟨false, 7597066901069464⟩, ⟨false, 7987820435246288⟩), (⟨false, 1447458781811679⟩, ⟨false, 1537478712093870⟩), (⟨false, 169712212303228⟩, ⟨false, 182111161269128⟩), (⟨false, 9238581727017⟩, ⟨false, 10014962724661⟩)],
    cumHiTbl := [⟨false, 414306609717329⟩, ⟨false, 4834793872868743⟩, ⟨false, 26732758310814885⟩, ⟨false, 93487786465258605⟩, ⟨false, 233393974326389296⟩, ⟨false, 446643053621328984⟩, ⟨false, 690423388762458771⟩, ⟨false, 902753145738751155⟩, ⟨false, 1044345290947058949⟩, ⟨false, 1116284912447904047⟩, ⟨false, 1143698028129944135⟩, ⟨false, 1151295095031014327⟩, ⟨false, 1152742553812826188⟩, ⟨false, 1152912266025129444⟩, ⟨false, 1152921504606856462⟩],
    cdfMidTbl := [⟨⟨false, 401711949031200⟩, ⟨false, 401711949031202⟩⟩, ⟨⟨false, 4709695720319432⟩, ⟨false, 4709695720319462⟩⟩, ⟨⟨false, 26159270546236852⟩, ⟨false, 26159270546237064⟩⟩, ⟨⟨false, 91881146613286236⟩, ⟨false, 91881146613286812⟩⟩, ⟨⟨false, 230325076496248940⟩, ⟨false, 230325076496250517⟩⟩, ⟨⟨false, 442422399539904990⟩, ⟨false, 442422399539908569⟩⟩, ⟨⟨false, 686123628335099160⟩, ⟨false, 686123628335105742⟩⟩, ⟨⟨false, 899467876564506312⟩, ⟨false, 899467876564516326⟩⟩, ⟨⟨false, 1042462683117827034⟩, ⟨false, 1042462683117840051⟩⟩, ⟨⟨false, 1115485785213488752⟩, ⟨false, 1115485785213503771⟩⟩, ⟨⟨false, 1143453794515028059⟩, ⟨false, 1143453794515044079⟩⟩, ⟨⟨false, 1151244201280136663⟩, ⟨false, 1151244201280153047⟩⟩, ⟨⟨false, 1152736072774337933⟩, ⟨false, 1152736072774354408⟩⟩, ⟨⟨false, 1152911885105289813⟩, ⟨false, 1152911885105306316⟩⟩, ⟨⟨false, 1152921504606841422⟩, ⟨false, 1152921504606857926⟩⟩] }

private theorem pc_b0_p43_29_eq :
    pc_b0_p43_29 = buildProbSlabCache spec_b0_p43.n ⟨173, 400⟩ ⟨174, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p43_30 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 23001543], [0, 0, 0, 21866308], [0, 0, 0, 20731074], [0, 0, 0, 19595839], [0, 0, 0, 18460604]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18530879], [0, 0, 0, 17395644], [0, 0, 0, 16260409], [0, 0, 0, 15125175], [0, 0, 0, 13989940]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p43_30 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_28 spec_b0_p43 6
      { pL := ⟨172, 400⟩, pU := ⟨173, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_31 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 22911423], [0, 0, 0, 21783564], [0, 0, 0, 20655705], [0, 0, 0, 19527846], [0, 0, 0, 18399987]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16055967], [0, 0, 0, 15490991], [0, 0, 0, 14926014], [0, 0, 0, 14361037], [0, 0, 0, 13796060]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [10], 4, true⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16025983], [0, 0, 0, 15462337], [0, 0, 0, 14898690], [0, 0, 0, 14335044], [0, 0, 0, 13771398]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18449178], [0, 0, 0, 17321319], [0, 0, 0, 16193460], [0, 0, 0, 15065601], [0, 0, 0, 13937742]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p43_31 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_29 spec_b0_p43 6
      { pL := ⟨173, 400⟩, pU := ⟨174, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_32 : SlimCountTreeJ := .split 0 t_b0_p43_30 t_b0_p43_31

private theorem ok_b0_p43_32 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_21 spec_b0_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_32 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨172, 400⟩, pU := ⟨173, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨173, 400⟩, pU := ⟨174, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_28_eq pc_b0_p43_29_eq ok_b0_p43_30 ok_b0_p43_31

private def t_b0_p43_33 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 23208359], [0, 0, 0, 20937890], [0, 0, 0, 18667421], [0, 0, 0, 16396951], [0, 0, 0, 14126482]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 23116790], [0, 0, 0, 20861072], [0, 0, 0, 18605355], [0, 0, 0, 16349637], [0, 0, 0, 14093919]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p43_33 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_21 spec_b0_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨278953, 16000000⟩, lamU := ⟨557906, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_34 : SlimCountTreeJ := .split 1 t_b0_p43_32 t_b0_p43_33

private theorem ok_b0_p43_34 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_21 spec_b0_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨278953, 16000000⟩, lamU := ⟨557906, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_32 ok_b0_p43_33

private def t_b0_p43_35 : SlimCountTreeJ := .split 3 t_b0_p43_27 t_b0_p43_34

private theorem ok_b0_p43_35 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_21 spec_b0_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_27 ok_b0_p43_34

private def t_b0_p43_36 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))))

private theorem ok_b0_p43_36 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_22 spec_b0_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_36 = true := by
  prawitz_kernel_rfl

private def pc_b0_p43_37 : ProbSlabCache :=
  { n := 14, pL := ⟨174, 400⟩, pU := ⟨175, 400⟩,
    massTbl := [(⟨false, 366028679279376⟩, ⟨false, 389473586040817⟩), (⟨false, 3985645618819872⟩, ⟨false, 4198042723873586⟩), (⟨false, 20149652850700464⟩, ⟨false, 21008789029650513⟩), (⟨false, 62687808868845888⟩, ⟨false, 64699633471844280⟩), (⟨false, 134082257858364816⟩, ⟨false, 136985728390608097⟩), (⟨false, 208572401113011936⟩, ⟨false, 210933776459874468⟩), (⟨false, 243334467965180592⟩, ⟨false, 243600511752334737⟩), (⟨false, 214343813122151856⟩, ⟨false, 216297304857938304⟩), (⟨false, 144397546671891513⟩, ⟨false, 147202332472763568⟩), (⟨false, 74115554928935520⟩, ⟨false, 76327135356247776⟩), (⟨false, 28531209198306815⟩, ⟨false, 29682774860763024⟩), (⟨false, 7987820435245924⟩, ⟨false, 8395128243448128⟩), (⟨false, 1537478712093779⟩, ⟨false, 1632386047337136⟩), (⟨false, 182111161269100⟩, ⟨false, 195328244980512⟩), (⟨false, 10014962724660⟩, ⟨false, 10851569165584⟩)],
    cumHiTbl := [⟨false, 389473586040817⟩, ⟨false, 4587516309914403⟩, ⟨false, 25596305339564916⟩, ⟨false, 90295938811409196⟩, ⟨false, 227281667202017293⟩, ⟨false, 438215443661891761⟩, ⟨false, 681815955414226498⟩, ⟨false, 896159768536381786⟩, ⟨false, 1040557315208276302⟩, ⟨false, 1114672870137213824⟩, ⟨false, 1143204079335521640⟩, ⟨false, 1151191899770767928⟩, ⟨false, 1152729378482861798⟩, ⟨false, 1152911489644130926⟩, ⟨false, 1152921504606855587⟩],
    cdfMidTbl := [⟨⟨false, 377582196233603⟩, ⟨false, 377582196233605⟩⟩, ⟨⟨false, 4468195523943995⟩, ⟨false, 4468195523944011⟩⟩, ⟨⟨false, 25043708459445155⟩, ⟨false, 25043708459445262⟩⟩, ⟨⟨false, 88731992401705951⟩, ⟨false, 88731992401706422⟩⟩, ⟨⟨false, 224263767376395044⟩, ⟨false, 224263767376396516⟩⟩, ⟨⟨false, 434022478978020230⟩, ⟨false, 434022478978023704⟩⟩, ⟨⟨false, 677500717389217019⟩, ⟨false, 677500717389223496⟩⟩, ⟨⟨false, 892828953576756923⟩, ⟨false, 892828953576766832⟩⟩, ⟨⟨false, 1038629086893318647⟩, ⟨false, 1038629086893331559⟩⟩, ⟨⟨false, 1113846007111324213⟩, ⟨false, 1113846007111339127⟩⟩, ⟨⟨false, 1142948784446228486⟩, ⟨false, 1142948784446244401⟩⟩, ⟨⟨false, 1151138156983927566⟩, ⟨false, 1151138156983944209⟩⟩, ⟨⟨false, 1152722464642274070⟩, ⟨false, 1152722464642290804⟩⟩, ⟨⟨false, 1152911079130680316⟩, ⟨false, 1152911079130697064⟩⟩, ⟨⟨false, 1152921504606837075⟩, ⟨false, 1152921504606853825⟩⟩] }

private theorem pc_b0_p43_37_eq :
    pc_b0_p43_37 = buildProbSlabCache spec_b0_p43.n ⟨174, 400⟩ ⟨175, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p43_38 : ProbSlabCache :=
  { n := 14, pL := ⟨175, 400⟩, pU := ⟨176, 400⟩,
    massTbl := [(⟨false, 343899954154267⟩, ⟨false, 366028679279376⟩), (⟨false, 3782899495696930⟩, ⟨false, 3985645618819872⟩), (⟨false, 19319808138737925⟩, ⟨false, 20149652850700464⟩), (⟨false, 60719397007461920⟩, ⟨false, 62687808868845888⟩), (⟨false, 131197268533980649⟩, ⟨false, 134082257858364816⟩), (⟨false, 206167136267682590⟩, ⟨false, 208572401113011936⟩), (⟨false, 242982696315484125⟩, ⟨false, 243334467965180592⟩), (⟨false, 216297304857938304⟩, ⟨false, 218188543630234320⟩), (⟨false, 147202332472763568⟩, ⟨false, 150004623745784808⟩), (⟨false, 76327135356247776⟩, ⟨false, 78573850533506328⟩), (⟨false, 29682774860763024⟩, ⟨false, 30868298423877915⟩), (⟨false, 8395128243448128⟩, ⟨false, 8819513835393716⟩), (⟨false, 1632386047337136⟩, ⟨false, 1732404503380915⟩), (⟨false, 195328244980512⟩, ⟨false, 209411533375716⟩), (⟨false, 10851569165584⟩, ⟨false, 11752688097617⟩)],
    cumHiTbl := [⟨false, 366028679279376⟩, ⟨false, 4351674298099248⟩, ⟨false, 24501327148799712⟩, ⟨false, 87189136017645600⟩, ⟨false, 221271393876010416⟩, ⟨false, 429843794989022352⟩, ⟨false, 673178262954202944⟩, ⟨false, 889475567812141248⟩, ⟨false, 1036677900284904816⟩, ⟨false, 1113005035641152592⟩, ⟨false, 1142687810501915616⟩, ⟨false, 1151082938745363744⟩, ⟨false, 1152715324792700880⟩, ⟨false, 1152910653037681392⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 354804154119693⟩, ⟨false, 354804154119695⟩⟩, ⟨⟨false, 4237894607002033⟩, ⟨false, 4237894607002063⟩⟩, ⟨⟨false, 23969010126492135⟩, ⟨false, 23969010126492256⟩⟩, ⟨⟨false, 85667197630643879⟩, ⟨false, 85667197630644364⟩⟩, ⟨⟨false, 218304559520137340⟩, ⟨false, 218304559520138826⟩⟩, ⟨⟨false, 425679677663620630⟩, ⟨false, 425679677663624118⟩⟩, ⟨⟨false, 668848942034542519⟩, ⟨false, 668848942034549010⟩⟩, ⟨⟨false, 886099751564783863⟩, ⟨false, 886099751564793786⟩⟩, ⟨⟨false, 1034703659976753874⟩, ⟨false, 1034703659976766800⟩⟩, ⟨⟨false, 1112149794872969960⟩, ⟨false, 1112149794872984888⟩⟩, ⟨⟨false, 1142421056953784715⟩, ⟨false, 1142421056953800644⟩⟩, ⟨⟨false, 1151026210215874827⟩, ⟨false, 1151026210215891484⟩⟩, ⟨⟨false, 1152707952306628552⟩, ⟨false, 1152707952306645300⟩⟩, ⟨⟨false, 1152910210820884000⟩, ⟨false, 1152910210820900776⟩⟩, ⟨⟨false, 1152921504606837494⟩, ⟨false, 1152921504606854271⟩⟩] }

private theorem pc_b0_p43_38_eq :
    pc_b0_p43_38 = buildProbSlabCache spec_b0_p43.n ⟨175, 400⟩ ⟨176, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p43_39 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 95277939786247933⟩), (false, ⟨false, 91875156222453364⟩), (false, ⟨false, 91024460331504721⟩), (false, ⟨false, 90811786358767560⟩), (false, ⟨false, 90758617865583270⟩), (true, ⟨false, 95277939786247933⟩), (true, ⟨false, 91875156222453364⟩), (true, ⟨false, 91024460331504721⟩), (true, ⟨false, 90811786358767560⟩), (true, ⟨false, 90758617865583270⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 23403998], [0, 0, 0, 22281558], [0, 0, 0, 21159117], [0, 0, 0, 20036676], [0, 0, 0, 18914235]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 22806933], [0, 0, 0, 21688364], [0, 0, 0, 20569796], [0, 0, 0, 19451228], [0, 0, 0, 18332659]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p43_39 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_37 spec_b0_p43 6
      { pL := ⟨174, 400⟩, pU := ⟨175, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_39 = true := by
  prawitz_kernel_rfl

private def pc_b0_p43_40 : ProbSlabCache :=
  { n := 14, pL := ⟨348, 800⟩, pU := ⟨349, 800⟩,
    massTbl := [(⟨false, 377582196233603⟩, ⟨false, 389473586040817⟩), (⟨false, 4090613327710392⟩, ⟨false, 4198042723873586⟩), (⟨false, 20575512935501160⟩, ⟨false, 21008789029650513⟩), (⟨false, 63688283942260796⟩, ⟨false, 64699633471844280⟩), (⟨false, 135531774974689093⟩, ⟨false, 136985728390608097⟩), (⟨false, 209758711601625186⟩, ⟨false, 210933776459874468⟩), (⟨false, 243478238411196789⟩, ⟨false, 243600511752334737⟩), (⟨false, 214343813122151856⟩, ⟨false, 215328236187543336⟩), (⟨false, 144397546671891513⟩, ⟨false, 145800133316564727⟩), (⟨false, 74115554928935520⟩, ⟨false, 75216920218007568⟩), (⟨false, 28531209198306815⟩, ⟨false, 29102777334905274⟩), (⟨false, 7987820435245924⟩, ⟨false, 8189372537699808⟩), (⟨false, 1537478712093779⟩, ⟨false, 1584307658346595⟩), (⟨false, 182111161269100⟩, ⟨false, 188614488406260⟩), (⟨false, 10014962724660⟩, ⟨false, 10425476156761⟩)],
    cumHiTbl := [⟨false, 389473586040817⟩, ⟨false, 4587516309914403⟩, ⟨false, 25596305339564916⟩, ⟨false, 90295938811409196⟩, ⟨false, 227281667202017293⟩, ⟨false, 438215443661891761⟩, ⟨false, 681815955414226498⟩, ⟨false, 896159768536381786⟩, ⟨false, 1040557315208276302⟩, ⟨false, 1114672870137213824⟩, ⟨false, 1143204079335521640⟩, ⟨false, 1151191899770767928⟩, ⟨false, 1152729378482861798⟩, ⟨false, 1152911489644130926⟩, ⟨false, 1152921504606855587⟩],
    cdfMidTbl := [⟨⟨false, 383485093456200⟩, ⟨false, 383485093456201⟩⟩, ⟨⟨false, 4527502304913120⟩, ⟨false, 4527502304913135⟩⟩, ⟨⟨false, 25318720440578188⟩, ⟨false, 25318720440578294⟩⟩, ⟨⟨false, 89511318626883868⟩, ⟨false, 89511318626884702⟩⟩, ⟨⟨false, 225769527457007248⟩, ⟨false, 225769527457009083⟩⟩, ⟨⟨false, 436117194244595578⟩, ⟨false, 436117194244599415⟩⟩, ⟨⟨false, 679659260276072791⟩, ⟨false, 679659260276079631⟩⟩, ⟨⟨false, 894497191013535967⟩, ⟨false, 894497191013546239⟩⟩, ⟨⟨false, 1039596064777114702⟩, ⟨false, 1039596064777127977⟩⟩, ⟨⟨false, 1114261192140136898⟩, ⟨false, 1114261192140152175⟩⟩, ⟨⟨false, 1143077135535500022⟩, ⟨false, 1143077135535516300⟩⟩, ⟨⟨false, 1151165210657444294⟩, ⟨false, 1151165210657460936⟩⟩, ⟨⟨false, 1152725949406058612⟩, ⟨false, 1152725949406075436⟩⟩, ⟨⟨false, 1152911286301498462⟩, ⟨false, 1152911286301515300⟩⟩, ⟨⟨false, 1152921504606839514⟩, ⟨false, 1152921504606856353⟩⟩] }

private theorem pc_b0_p43_40_eq :
    pc_b0_p43_40 = buildProbSlabCache spec_b0_p43.n ⟨348, 800⟩ ⟨349, 800⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p43_41 : ProbSlabCache :=
  { n := 14, pL := ⟨349, 800⟩, pU := ⟨350, 800⟩,
    massTbl := [(⟨false, 366028679279376⟩, ⟨false, 377582196233605⟩), (⟨false, 3985645618819872⟩, ⟨false, 4090613327710406⟩), (⟨false, 20149652850700464⟩, ⟨false, 20575512935501251⟩), (⟨false, 62687808868845888⟩, ⟨false, 63688283942261160⟩), (⟨false, 134082257858364816⟩, ⟨false, 135531774974690094⟩), (⟨false, 208572401113011936⟩, ⟨false, 209758711601627188⟩), (⟨false, 243334467965180592⟩, ⟨false, 243478238411199792⟩), (⟨false, 215328236187539904⟩, ⟨false, 216297304857938304⟩), (⟨false, 145800133316561724⟩, ⟨false, 147202332472763568⟩), (⟨false, 75216920218005566⟩, ⟨false, 76327135356247776⟩), (⟨false, 29102777334904273⟩, ⟨false, 29682774860763024⟩), (⟨false, 8189372537699080⟩, ⟨false, 8395128243448128⟩), (⟨false, 1584307658346504⟩, ⟨false, 1632386047337136⟩), (⟨false, 188614488406246⟩, ⟨false, 195328244980512⟩), (⟨false, 10425476156759⟩, ⟨false, 10851569165584⟩)],
    cumHiTbl := [⟨false, 377582196233605⟩, ⟨false, 4468195523944011⟩, ⟨false, 25043708459445262⟩, ⟨false, 88731992401706422⟩, ⟨false, 224263767376396516⟩, ⟨false, 434022478978023704⟩, ⟨false, 677500717389223496⟩, ⟨false, 892828953576766832⟩, ⟨false, 1038629086893331559⟩, ⟨false, 1113846007111339127⟩, ⟨false, 1142948784446244401⟩, ⟨false, 1151138156983944209⟩, ⟨false, 1152722464642290804⟩, ⟨false, 1152911079130697064⟩, ⟨false, 1152921504606853825⟩],
    cdfMidTbl := [⟨⟨false, 371763763798322⟩, ⟨false, 371763763798323⟩⟩, ⟨⟨false, 4409588616773214⟩, ⟨false, 4409588616773229⟩⟩, ⟨⟨false, 24771250347618285⟩, ⟨false, 24771250347618391⟩⟩, ⟨⟨false, 87957938693281713⟩, ⟨false, 87957938693282183⟩⟩, ⟨⟨false, 222764388940175138⟩, ⟨false, 222764388940177610⟩⟩, ⟨⟨false, 431931333940350300⟩, ⟨false, 431931333940354774⟩⟩, ⟨⟨false, 675340370380620000⟩, ⟨false, 675340370380627477⟩⟩, ⟨⟨false, 891155073373165800⟩, ⟨false, 891155073373176709⟩⟩, ⟨⟨false, 1037656369397377929⟩, ⟨false, 1037656369397391841⟩⟩, ⟨⟨false, 1113427294977047249⟩, ⟨false, 1113427294977063163⟩⟩, ⟨⟨false, 1142819013612001925⟩, ⟨false, 1142819013612019841⟩⟩, ⟨⟨false, 1151110734457863469⟩, ⟨false, 1151110734457881749⟩⟩, ⟨⟨false, 1152718923378856032⟩, ⟨false, 1152718923378874403⟩⟩, ⟨⟨false, 1152910868065234204⟩, ⟨false, 1152910868065252603⟩⟩, ⟨⟨false, 1152921504606837054⟩, ⟨false, 1152921504606855454⟩⟩] }

private theorem pc_b0_p43_41_eq :
    pc_b0_p43_41 = buildProbSlabCache spec_b0_p43.n ⟨349, 800⟩ ⟨350, 800⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p43_42 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [10], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p43_42 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_40 spec_b0_p43 6
      { pL := ⟨348, 800⟩, pU := ⟨349, 800⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨278953, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_42 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_43 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18255668], [0, 0, 0, 17696384], [0, 0, 0, 17137099], [0, 0, 0, 16577815], [0, 0, 0, 16018531]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [10], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p43_43 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_41 spec_b0_p43 6
      { pL := ⟨349, 800⟩, pU := ⟨350, 800⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨278953, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_44 : SlimCountTreeJ := .split 0 t_b0_p43_42 t_b0_p43_43

private theorem ok_b0_p43_44 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_37 spec_b0_p43 6
      { pL := ⟨174, 400⟩, pU := ⟨175, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨278953, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_44 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨348, 800⟩, pU := ⟨349, 800⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨278953, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨349, 800⟩, pU := ⟨350, 800⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨278953, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_40_eq pc_b0_p43_41_eq ok_b0_p43_42 ok_b0_p43_43

private def t_b0_p43_45 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18383799], [0, 0, 0, 17263628], [0, 0, 0, 16143458], [0, 0, 0, 15023287], [0, 0, 0, 13903116]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))

private theorem ok_b0_p43_45 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_37 spec_b0_p43 6
      { pL := ⟨174, 400⟩, pU := ⟨175, 400⟩, lamL := ⟨278953, 32000000⟩, lamU := ⟨557906, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_46 : SlimCountTreeJ := .split 1 t_b0_p43_44 t_b0_p43_45

private theorem ok_b0_p43_46 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_37 spec_b0_p43 6
      { pL := ⟨174, 400⟩, pU := ⟨175, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨174, 400⟩, pU := ⟨175, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨278953, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨174, 400⟩, pU := ⟨175, 400⟩, lamL := ⟨278953, 32000000⟩, lamU := ⟨557906, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_44 ok_b0_p43_45

private def t_b0_p43_47 : SlimCountTreeJ := .split 3 t_b0_p43_39 t_b0_p43_46

private theorem ok_b0_p43_47 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_37 spec_b0_p43 6
      { pL := ⟨174, 400⟩, pU := ⟨175, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨174, 400⟩, pU := ⟨175, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨174, 400⟩, pU := ⟨175, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_39 ok_b0_p43_46

private def t_b0_p43_48 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 22782655], [0, 0, 0, 21668035], [0, 0, 0, 20553415], [0, 0, 0, 19438796], [0, 0, 0, 18324176]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 22756200], [0, 0, 0, 21645604], [0, 0, 0, 20535008], [0, 0, 0, 19424412], [0, 0, 0, 18313816]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)))))

private theorem ok_b0_p43_48 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_38 spec_b0_p43 6
      { pL := ⟨175, 400⟩, pU := ⟨176, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_48 = true := by
  prawitz_kernel_rfl

private def pc_b0_p43_49 : ProbSlabCache :=
  { n := 14, pL := ⟨350, 800⟩, pU := ⟨351, 800⟩,
    massTbl := [(⟨false, 354804154119693⟩, ⟨false, 366028679279376⟩), (⟨false, 3883090452882340⟩, ⟨false, 3985645618819872⟩), (⟨false, 19731115519490102⟩, ⟨false, 20149652850700464⟩), (⟨false, 61698187504151744⟩, ⟨false, 62687808868845888⟩), (⟨false, 132637361889493461⟩, ⟨false, 134082257858364816⟩), (⟨false, 207375118143483290⟩, ⟨false, 208572401113011936⟩), (⟨false, 243169264370921889⟩, ⟨false, 243334467965180592⟩), (⟨false, 216297304857938304⟩, ⟨false, 217250809530244776⟩), (⟨false, 147202332472763568⟩, ⟨false, 148603908411973014⟩), (⟨false, 76327135356247776⟩, ⟨false, 77446134896218088⟩), (⟨false, 29682774860763024⟩, ⟨false, 30271262080815756⟩), (⟨false, 8395128243448128⟩, ⟨false, 8605153262090840⟩), (⟨false, 1632386047337136⟩, ⟨false, 1681742090753816⟩), (⟨false, 195328244980512⟩, ⟨false, 202258514255476⟩), (⟨false, 10851569165584⟩, ⟨false, 11293785953495⟩)],
    cumHiTbl := [⟨false, 366028679279376⟩, ⟨false, 4351674298099248⟩, ⟨false, 24501327148799712⟩, ⟨false, 87189136017645600⟩, ⟨false, 221271393876010416⟩, ⟨false, 429843794989022352⟩, ⟨false, 673178262954202944⟩, ⟨false, 889475567812141248⟩, ⟨false, 1036677900284904816⟩, ⟨false, 1113005035641152592⟩, ⟨false, 1142687810501915616⟩, ⟨false, 1151082938745363744⟩, ⟨false, 1152715324792700880⟩, ⟨false, 1152910653037681392⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 360375839358343⟩, ⟨false, 360375839358345⟩⟩, ⟨⟨false, 4294445347103363⟩, ⟨false, 4294445347103393⟩⟩, ⟨⟨false, 24233919998983510⟩, ⟨false, 24233919998983631⟩⟩, ⟨⟨false, 86425562850898814⟩, ⟨false, 86425562850899299⟩⟩, ⟨⟨false, 219784783660442543⟩, ⟨false, 219784783660444029⟩⟩, ⟨⟨false, 427759897759418767⟩, ⟨false, 427759897759422255⟩⟩, ⟨⟨false, 671014438888532281⟩, ⟨false, 671014438888538772⟩⟩, ⟨⟨false, 887790454565008537⟩, ⟨false, 887790454565018460⟩⟩, ⟨⟨false, 1035693667708010854⟩, ⟨false, 1035693667708023780⟩⟩, ⟨⟨false, 1112579208985908206⟩, ⟨false, 1112579208985923134⟩⟩, ⟨⟨false, 1142555162509715497⟩, ⟨false, 1142555162509731426⟩⟩, ⟨⟨false, 1151054765470657317⟩, ⟨false, 1151054765470673974⟩⟩, ⟨⟨false, 1152711668050084503⟩, ⟨false, 1152711668050101342⟩⟩, ⟨⟨false, 1152910433979438215⟩, ⟨false, 1152910433979455082⟩⟩, ⟨⟨false, 1152921504606839848⟩, ⟨false, 1152921504606856717⟩⟩] }

private theorem pc_b0_p43_49_eq :
    pc_b0_p43_49 = buildProbSlabCache spec_b0_p43.n ⟨350, 800⟩ ⟨351, 800⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p43_50 : ProbSlabCache :=
  { n := 14, pL := ⟨351, 800⟩, pU := ⟨352, 800⟩,
    massTbl := [(⟨false, 343899954154267⟩, ⟨false, 354804154119695⟩), (⟨false, 3782899495696930⟩, ⟨false, 3883090452882368⟩), (⟨false, 19319808138737925⟩, ⟨false, 19731115519490193⟩), (⟨false, 60719397007461920⟩, ⟨false, 61698187504152108⟩), (⟨false, 131197268533980649⟩, ⟨false, 132637361889494462⟩), (⟨false, 206167136267682590⟩, ⟨false, 207375118143485292⟩), (⟨false, 242982696315484125⟩, ⟨false, 243169264370924892⟩), (⟨false, 217250809530241344⟩, ⟨false, 218188543630234320⟩), (⟨false, 148603908411970011⟩, ⟨false, 150004623745784808⟩), (⟨false, 77446134896216086⟩, ⟨false, 78573850533506328⟩), (⟨false, 30271262080814755⟩, ⟨false, 30868298423877915⟩), (⟨false, 8605153262090112⟩, ⟨false, 8819513835393716⟩), (⟨false, 1681742090753725⟩, ⟨false, 1732404503380915⟩), (⟨false, 202258514255448⟩, ⟨false, 209411533375716⟩), (⟨false, 11293785953494⟩, ⟨false, 11752688097617⟩)],
    cumHiTbl := [⟨false, 354804154119695⟩, ⟨false, 4237894607002063⟩, ⟨false, 23969010126492256⟩, ⟨false, 85667197630644364⟩, ⟨false, 218304559520138826⟩, ⟨false, 425679677663624118⟩, ⟨false, 668848942034549010⟩, ⟨false, 886099751564793786⟩, ⟨false, 1034703659976766800⟩, ⟨false, 1112149794872984888⟩, ⟨false, 1142421056953800644⟩, ⟨false, 1151026210215891484⟩, ⟨false, 1152707952306645300⟩, ⟨false, 1152910210820900776⟩, ⟨false, 1152921504606854271⟩],
    cdfMidTbl := [⟨⟨false, 349312546902605⟩, ⟨false, 349312546902606⟩⟩, ⟨⟨false, 4182014984600963⟩, ⟨false, 4182014984600992⟩⟩, ⟨⟨false, 23706578852006378⟩, ⟨false, 23706578852006589⟩⟩, ⟨⟨false, 84914018757406530⟩, ⟨false, 84914018757407469⟩⟩, ⟨⟨false, 216830722433120487⟩, ⟨false, 216830722433122427⟩⟩, ⟨⟨false, 423603169889144937⟩, ⟨false, 423603169889148879⟩⟩, ⟨⟨false, 666681816313198377⟩, ⟨false, 666681816313205322⟩⟩, ⟨⟨false, 884403477005806449⟩, ⟨false, 884403477005816826⟩⟩, ⟨⟨false, 1033707865560475797⟩, ⟨false, 1033707865560489177⟩⟩, ⟨⟨false, 1111716773144222937⟩, ⟨false, 1111716773144240321⟩⟩, ⟨⟨false, 1142285481076984936⟩, ⟨false, 1142285481077003321⟩⟩, ⟨⟨false, 1150997268520678816⟩, ⟨false, 1150997268520697565⟩⟩, ⟨⟨false, 1152704176707110446⟩, ⟨false, 1152704176707129286⟩⟩, ⟨⟨false, 1152909983491273272⟩, ⟨false, 1152909983491292140⟩⟩, ⟨⟨false, 1152921504606838368⟩, ⟨false, 1152921504606857237⟩⟩] }

private theorem pc_b0_p43_50_eq :
    pc_b0_p43_50 = buildProbSlabCache spec_b0_p43.n ⟨351, 800⟩ ⟨352, 800⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p43_51 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18229453], [0, 0, 0, 17672143], [0, 0, 0, 17114833], [0, 0, 0, 16557523], [0, 0, 0, 16000213]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [10], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [12], 5, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p43_51 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_49 spec_b0_p43 6
      { pL := ⟨350, 800⟩, pU := ⟨351, 800⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨278953, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_52 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18212796], [0, 0, 0, 17657498], [0, 0, 0, 17102200], [0, 0, 0, 16546902], [0, 0, 0, 15991604]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 10117587], [0, 0, 0, 9927739], [0, 0, 0, 9737892], [0, 0, 0, 9548044], [0, 0, 0, 9358196]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 10111945], [0, 0, 0, 9922442], [0, 0, 0, 9732938], [0, 0, 0, 9543435], [0, 0, 0, 9353932]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩))))

private theorem ok_b0_p43_52 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_50 spec_b0_p43 6
      { pL := ⟨351, 800⟩, pU := ⟨352, 800⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨278953, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_52 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_53 : SlimCountTreeJ := .split 0 t_b0_p43_51 t_b0_p43_52

private theorem ok_b0_p43_53 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_38 spec_b0_p43 6
      { pL := ⟨175, 400⟩, pU := ⟨176, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨278953, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_53 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨350, 800⟩, pU := ⟨351, 800⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨278953, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨351, 800⟩, pU := ⟨352, 800⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨278953, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_49_eq pc_b0_p43_50_eq ok_b0_p43_51 ok_b0_p43_52

private def t_b0_p43_54 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18339904], [0, 0, 0, 17227726], [0, 0, 0, 16115548], [0, 0, 0, 15003370], [0, 0, 0, 13891192]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩))

private theorem ok_b0_p43_54 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_38 spec_b0_p43 6
      { pL := ⟨175, 400⟩, pU := ⟨176, 400⟩, lamL := ⟨278953, 32000000⟩, lamU := ⟨557906, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_55 : SlimCountTreeJ := .split 1 t_b0_p43_53 t_b0_p43_54

private theorem ok_b0_p43_55 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_38 spec_b0_p43 6
      { pL := ⟨175, 400⟩, pU := ⟨176, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_55 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨175, 400⟩, pU := ⟨176, 400⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨278953, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨175, 400⟩, pU := ⟨176, 400⟩, lamL := ⟨278953, 32000000⟩, lamU := ⟨557906, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_53 ok_b0_p43_54

private def t_b0_p43_56 : SlimCountTreeJ := .split 3 t_b0_p43_48 t_b0_p43_55

private theorem ok_b0_p43_56 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_38 spec_b0_p43 6
      { pL := ⟨175, 400⟩, pU := ⟨176, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨175, 400⟩, pU := ⟨176, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨175, 400⟩, pU := ⟨176, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_48 ok_b0_p43_55

private def t_b0_p43_57 : SlimCountTreeJ := .split 0 t_b0_p43_47 t_b0_p43_56

private theorem ok_b0_p43_57 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_22 spec_b0_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_57 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨174, 400⟩, pU := ⟨175, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨175, 400⟩, pU := ⟨176, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_37_eq pc_b0_p43_38_eq ok_b0_p43_47 ok_b0_p43_56

private def t_b0_p43_58 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 15738863], [0, 0, 0, 14208680], [0, 0, 0, 12678496], [0, 0, 0, 11148313], [0, 0, 0, 9618129]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18542055], [0, 0, 0, 17429877], [0, 0, 0, 16317699], [0, 0, 0, 15205521], [0, 0, 0, 14093343]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p43_58 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_22 spec_b0_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨278953, 16000000⟩, lamU := ⟨557906, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_58 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_59 : SlimCountTreeJ := .split 1 t_b0_p43_57 t_b0_p43_58

private theorem ok_b0_p43_59 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_22 spec_b0_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨278953, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨278953, 16000000⟩, lamU := ⟨557906, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_57 ok_b0_p43_58

private def t_b0_p43_60 : SlimCountTreeJ := .split 3 t_b0_p43_36 t_b0_p43_59

private theorem ok_b0_p43_60 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_22 spec_b0_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_60 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_36 ok_b0_p43_59

private def t_b0_p43_61 : SlimCountTreeJ := .split 0 t_b0_p43_35 t_b0_p43_60

private theorem ok_b0_p43_61 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_61 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_21_eq pc_b0_p43_22_eq ok_b0_p43_35 ok_b0_p43_60

private def t_b0_p43_62 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16260985], [0, 0, 0, 14715846], [0, 0, 0, 13170708], [0, 0, 0, 11625569], [0, 0, 0, 10080431]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22210720], [0, 0, 0, 20665581], [0, 0, 0, 19120443], [0, 0, 0, 17575304], [0, 0, 0, 16030166]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22426446], [0, 0, 0, 20881307], [0, 0, 0, 19336169], [0, 0, 0, 17791030], [0, 0, 0, 16245892]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p43_62 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_21 spec_b0_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨278953, 8000000⟩, lamU := ⟨557906, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_63 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16170648], [0, 0, 0, 14647042], [0, 0, 0, 13123437], [0, 0, 0, 11599831], [0, 0, 0, 10076225]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22073355], [0, 0, 0, 20543171], [0, 0, 0, 19012988], [0, 0, 0, 17482804], [0, 0, 0, 15952620]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 21992257], [0, 0, 0, 20472992], [0, 0, 0, 18953727], [0, 0, 0, 17434462], [0, 0, 0, 15915196]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22267732], [0, 0, 0, 20744126], [0, 0, 0, 19220521], [0, 0, 0, 17696915], [0, 0, 0, 16173309]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)))))

private theorem ok_b0_p43_63 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_22 spec_b0_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨278953, 8000000⟩, lamU := ⟨557906, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_63 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_64 : SlimCountTreeJ := .split 0 t_b0_p43_62 t_b0_p43_63

private theorem ok_b0_p43_64 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 8000000⟩, lamU := ⟨557906, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_64 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨278953, 8000000⟩, lamU := ⟨557906, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨278953, 8000000⟩, lamU := ⟨557906, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_21_eq pc_b0_p43_22_eq ok_b0_p43_62 ok_b0_p43_63

private def t_b0_p43_65 : SlimCountTreeJ := .split 1 t_b0_p43_61 t_b0_p43_64

private theorem ok_b0_p43_65 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨278953, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_65 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨278953, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 8000000⟩, lamU := ⟨557906, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_61 ok_b0_p43_64

private def t_b0_p43_66 : SlimCountTreeJ := .split 3 t_b0_p43_26 t_b0_p43_65

private theorem ok_b0_p43_66 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨278953, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_66 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨278953, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨278953, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_26 ok_b0_p43_65

private def t_b0_p43_67 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 35251719], [0, 0, 0, 33728113], [0, 0, 0, 32204507], [0, 0, 0, 30680901], [0, 0, 0, 29157295]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p43_67 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_67 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_68 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 50357191865927100⟩), (false, ⟨false, 47821729798203908⟩), (false, ⟨false, 46553998764342312⟩), (false, ⟨false, 45920133247411514⟩), (false, ⟨false, 45840900057795164⟩), (false, ⟨false, 45801283462986989⟩), (false, ⟨false, 45791379314284945⟩), (true, ⟨false, 40387516480322992⟩), (true, ⟨false, 35316592344876608⟩), (true, ⟨false, 34048861311015012⟩), (true, ⟨false, 33890394931782312⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21253605], [0, 0, 0, 20162634], [0, 0, 0, 19071663], [0, 0, 0, 17980692], [0, 0, 0, 16889722]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 25278015], [0, 0, 0, 23126480], [0, 0, 0, 20974945], [0, 0, 0, 18823410], [0, 0, 0, 16671875]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 50632374939330214⟩), (false, ⟨false, 48106601163652489⟩), (false, ⟨false, 46843714275813626⟩), (false, ⟨false, 46212270831894195⟩), (false, ⟨false, 45896549109934479⟩), (false, ⟨false, 45738688248954621⟩), (false, ⟨false, 45659757818464692⟩), (false, ⟨false, 45640025210842210⟩), (false, ⟨false, 45630158907030969⟩), (true, ⟨false, 40034827070556142⟩), (true, ⟨false, 34983279519200692⟩), (true, ⟨false, 33720392631361829⟩), (true, ⟨false, 33404670909402113⟩), (true, ⟨false, 33246810048422255⟩), (true, ⟨false, 33227077440799772⟩), (true, ⟨false, 33217211136988531⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21075854], [0, 0, 0, 20000087], [0, 0, 0, 18924319], [0, 0, 0, 17848552], [0, 0, 0, 16772784]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_b0_p43_68 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_68 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_69 : SlimCountTreeJ := .split 1 t_b0_p43_67 t_b0_p43_68

private theorem ok_b0_p43_69 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_69 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_67 ok_b0_p43_68

private def t_b0_p43_70 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22994259], [0, 0, 0, 21449120], [0, 0, 0, 19903982], [0, 0, 0, 18358843], [0, 0, 0, 16813705]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16835057], [0, 0, 0, 15289918], [0, 0, 0, 13744780], [0, 0, 0, 12199641], [0, 0, 0, 10654503]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22833080], [0, 0, 0, 21309474], [0, 0, 0, 19785868], [0, 0, 0, 18262262], [0, 0, 0, 16738656]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16738656], [0, 0, 0, 15215050], [0, 0, 0, 13691445], [0, 0, 0, 12167839], [0, 0, 0, 10644233]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23564066], [0, 0, 0, 20473788], [0, 0, 0, 17383511], [0, 0, 0, 14293234], [0, 0, 0, 11202957]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23612321], [0, 0, 0, 20565110], [0, 0, 0, 17517898], [0, 0, 0, 14470686], [0, 0, 0, 11423474]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16520171], [0, 0, 0, 14368636], [0, 0, 0, 12217101], [0, 0, 0, 10065566], [0, 0, 0, 7914031]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))))

private theorem ok_b0_p43_70 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_70 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_71 : SlimCountTreeJ := .split 3 t_b0_p43_69 t_b0_p43_70

private theorem ok_b0_p43_71 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_71 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_69 ok_b0_p43_70

private def t_b0_p43_72 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p43_72 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_21 spec_b0_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_72 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_73 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 28848221], [0, 0, 0, 27297459], [0, 0, 0, 25746698], [0, 0, 0, 24195937], [0, 0, 0, 22645176]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20292008], [0, 0, 0, 19204181], [0, 0, 0, 18116354], [0, 0, 0, 17028527], [0, 0, 0, 15940700]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20443661], [0, 0, 0, 19355834], [0, 0, 0, 18268007], [0, 0, 0, 17180180], [0, 0, 0, 16092354]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p43_73 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_21 spec_b0_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_73 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_74 : SlimCountTreeJ := .split 3 t_b0_p43_72 t_b0_p43_73

private theorem ok_b0_p43_74 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_21 spec_b0_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_72 ok_b0_p43_73

private def t_b0_p43_75 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p43_75 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_22 spec_b0_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_75 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_76 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20208425], [0, 0, 0, 19128013], [0, 0, 0, 18047602], [0, 0, 0, 16967190], [0, 0, 0, 15886778]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20118122], [0, 0, 0, 19045419], [0, 0, 0, 17972717], [0, 0, 0, 16900014], [0, 0, 0, 15827312]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20359016], [0, 0, 0, 19278604], [0, 0, 0, 18198193], [0, 0, 0, 17117781], [0, 0, 0, 16037369]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20267611], [0, 0, 0, 19194909], [0, 0, 0, 18122206], [0, 0, 0, 17049504], [0, 0, 0, 15976801]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p43_76 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_22 spec_b0_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_76 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_77 : SlimCountTreeJ := .split 3 t_b0_p43_75 t_b0_p43_76

private theorem ok_b0_p43_77 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_22 spec_b0_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_77 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_75 ok_b0_p43_76

private def t_b0_p43_78 : SlimCountTreeJ := .split 0 t_b0_p43_74 t_b0_p43_77

private theorem ok_b0_p43_78 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_78 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_21_eq pc_b0_p43_22_eq ok_b0_p43_74 ok_b0_p43_77

private def t_b0_p43_79 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 40329039624122786⟩), (false, ⟨false, 37803114884809859⟩), (false, ⟨false, 36540152515153395⟩), (false, ⟨false, 35908671330325163⟩), (false, ⟨false, 35750801034118105⟩), (false, ⟨false, 35731067247092222⟩), (true, ⟨false, 50339370094845183⟩), (true, ⟨false, 47813445355532256⟩), (true, ⟨false, 46550482985875792⟩), (true, ⟨false, 46234742393461676⟩), (true, ⟨false, 46195274819409911⟩), (true, ⟨false, 46185407925896970⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18430980], [0, 0, 0, 17638907], [0, 0, 0, 16846835], [0, 0, 0, 16054763], [0, 0, 0, 15262691]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 33034434668390667⟩), (false, ⟨false, 29466494576058077⟩), (false, ⟨false, 27682524529891782⟩), (false, ⟨false, 26790539506808634⟩), (false, ⟨false, 26567543251037847⟩), (false, ⟨false, 26511794187095150⟩), (false, ⟨false, 26483919655123801⟩), (true, ⟨false, 44652241111833142⟩), (true, ⟨false, 41084301019500552⟩), (true, ⟨false, 39300330973334257⟩), (true, ⟨false, 38408345950251109⟩), (true, ⟨false, 38185349694480322⟩), (true, ⟨false, 38178381061487484⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13792640], [0, 0, 0, 13203761], [0, 0, 0, 12614882], [0, 0, 0, 12026003], [0, 0, 0, 11437124]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20982629], [0, 0, 0, 19891658], [0, 0, 0, 18800687], [0, 0, 0, 17709716], [0, 0, 0, 16618745]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))) (.split 3 (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20654727], [0, 0, 0, 19563756], [0, 0, 0, 18472785], [0, 0, 0, 17381814], [0, 0, 0, 16290843]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) .leafJointInward)))

private theorem ok_b0_p43_79 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_21 spec_b0_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_79 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_80 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18143542], [0, 0, 0, 17359136], [0, 0, 0, 16574730], [0, 0, 0, 15790324], [0, 0, 0, 15005918]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18069724], [0, 0, 0, 17290915], [0, 0, 0, 16512107], [0, 0, 0, 15733298], [0, 0, 0, 14954489]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 25978950710905010⟩), (false, ⟨false, 25868728068518016⟩), (false, ⟨false, 25813616747324519⟩), (false, ⟨false, 25786061086727771⟩), (false, ⟨false, 25779172171578584⟩), (true, ⟨false, 37074172881267990⟩), (true, ⟨false, 37019061560074493⟩), (true, ⟨false, 36991505899477744⟩), (true, ⟨false, 36977728069179370⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18424995], [0, 0, 0, 17640589], [0, 0, 0, 16856183], [0, 0, 0, 16071777], [0, 0, 0, 15287372]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25467670357625461⟩), (false, ⟨false, 25046421861277816⟩), (false, ⟨false, 24835797613103994⟩), (false, ⟨false, 24730485489017083⟩), (false, ⟨false, 24704157457995355⟩), (false, ⟨false, 24690993442484491⟩), (false, ⟨false, 24684411434729059⟩), (true, ⟨false, 36172882662112650⟩), (true, ⟨false, 35751634165765005⟩), (true, ⟨false, 35541009917591183⟩), (true, ⟨false, 35488353855547727⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 18348692], [0, 0, 0, 17569883], [0, 0, 0, 16791074], [0, 0, 0, 16012265], [0, 0, 0, 15233456]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15102782], [0, 0, 0, 14321748], [0, 0, 0, 13540713], [0, 0, 0, 12759679], [0, 0, 0, 11978645]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_b0_p43_80 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_22 spec_b0_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_80 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_81 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 17269918925629329⟩), (false, ⟨false, 11602572584157128⟩), (false, ⟨false, 8768899413421028⟩), (false, ⟨false, 8060481120737003⟩), (false, ⟨false, 7883376547565996⟩), (false, ⟨false, 7794824260980493⟩), (false, ⟨false, 7772686189334117⟩), (false, ⟨false, 7767151671422523⟩), (true, ⟨false, 45783204666543672⟩), (true, ⟨false, 40115858325071471⟩), (true, ⟨false, 37282185154335371⟩), (true, ⟨false, 36573766861651346⟩), (true, ⟨false, 36396662288480339⟩), (true, ⟨false, 36308110001894836⟩), (true, ⟨false, 36297040966071648⟩), (true, ⟨false, 36291506448160054⟩)], [(false, ⟨false, 7652656332126423⟩), (false, ⟨false, 7624032497302398⟩), (false, ⟨false, 7616876538596391⟩), (false, ⟨false, 7615982043758140⟩), (false, ⟨false, 7615534796339014⟩), (true, ⟨false, 36176319294125005⟩), (true, ⟨false, 36161920899870623⟩), (true, ⟨false, 36154721702743432⟩), (true, ⟨false, 36151122104179837⟩), (true, ⟨false, 36149322304898039⟩), (true, ⟨false, 36148422405257140⟩), (true, ⟨false, 36147972455436691⟩), (false, ⟨false, 7589279975188168⟩), (false, ⟨false, 7585998122544312⟩), (false, ⟨false, 7584357196222384⟩), (false, ⟨false, 7583536733061420⟩), (true, ⟨false, 36141333937968576⟩), (true, ⟨false, 36139674308601547⟩), (true, ⟨false, 36138844493918032⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 16797508044253239⟩), (false, ⟨false, 11395683640751829⟩), (false, ⟨false, 8694771439001124⟩), (false, ⟨false, 7344315338125771⟩), (false, ⟨false, 7006701312906933⟩), (false, ⟨false, 6837894300297514⟩), (false, ⟨false, 6816793423721336⟩), (false, ⟨false, 6811518204577291⟩), (true, ⟨false, 44843044975484873⟩), (true, ⟨false, 39441220571983463⟩), (true, ⟨false, 36740308370232758⟩), (true, ⟨false, 35389852269357405⟩), (true, ⟨false, 35052238244138567⟩), (true, ⟨false, 34883431231529148⟩), (true, ⟨false, 34862330354952970⟩), (true, ⟨false, 34851779916664881⟩), (true, ⟨false, 34846504697520837⟩)], [(false, ⟨false, 6607103462745573⟩), (false, ⟨false, 6504896091829714⟩), (false, ⟨false, 6453792406371784⟩), (false, ⟨false, 6428240563642819⟩), (false, ⟨false, 6415464642278337⟩), (false, ⟨false, 6409076681596096⟩), (false, ⟨false, 6407479691425535⟩), (false, ⟨false, 6406681196340255⟩), (false, ⟨false, 6406281948797615⟩), (false, ⟨false, 6406082325026295⟩), (true, ⟨false, 34644727565261141⟩), (true, ⟨false, 34543838999131293⟩), (true, ⟨false, 34493394716066369⟩), (true, ⟨false, 34468172574533907⟩), (true, ⟨false, 34455561503767676⟩), (true, ⟨false, 34449255968384560⟩), (true, ⟨false, 34446103200693002⟩), (true, ⟨false, 34444526816847223⟩), (true, ⟨false, 34443738624924334⟩), (true, ⟨false, 34443344528962889⟩), (true, ⟨false, 34443147480982167⟩), (false, ⟨false, 6354554439054310⟩), (false, ⟨false, 6328790496068318⟩), (false, ⟨false, 6315908524575322⟩), (false, ⟨false, 6309467538828824⟩), (false, ⟨false, 6306247045955575⟩), (false, ⟨false, 6304636799518950⟩), (false, ⟨false, 6303831676300638⟩), (false, ⟨false, 6303429114691482⟩), (false, ⟨false, 6303227833886904⟩), (false, ⟨false, 6303127193484615⟩), (true, ⟨false, 34392678566919652⟩), (true, ⟨false, 34367444109888395⟩), (true, ⟨false, 34354826881372766⟩), (true, ⟨false, 34348518267114952⟩), (true, ⟨false, 34345363959986045⟩), (true, ⟨false, 34343786806421591⟩), (true, ⟨false, 34342998229639364⟩), (true, ⟨false, 34342603941248251⟩), (true, ⟨false, 34342406797052694⟩), (true, ⟨false, 34342308224954916⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14865599], [0, 0, 0, 14084565], [0, 0, 0, 13303531], [0, 0, 0, 12522497], [0, 0, 0, 11741463]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14974283], [0, 0, 0, 14193249], [0, 0, 0, 13412215], [0, 0, 0, 12631181], [0, 0, 0, 11850147]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p43_81 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_22 spec_b0_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_81 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_82 : SlimCountTreeJ := .split 2 t_b0_p43_80 t_b0_p43_81

private theorem ok_b0_p43_82 :
    checkJointSubtreeFast sqN_b0_p43 pc_b0_p43_22 spec_b0_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_82 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_80 ok_b0_p43_81

private def t_b0_p43_83 : SlimCountTreeJ := .split 0 t_b0_p43_79 t_b0_p43_82

private theorem ok_b0_p43_83 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_83 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_21_eq pc_b0_p43_22_eq ok_b0_p43_79 ok_b0_p43_82

private def t_b0_p43_84 : SlimCountTreeJ := .split 1 t_b0_p43_78 t_b0_p43_83

private theorem ok_b0_p43_84 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_84 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨557906, 8000000⟩, lamU := ⟨836859, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨836859, 8000000⟩, lamU := ⟨1115812, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_78 ok_b0_p43_83

private def t_b0_p43_85 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22642012], [0, 0, 0, 21096873], [0, 0, 0, 19551735], [0, 0, 0, 18006596], [0, 0, 0, 16461458]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16138863], [0, 0, 0, 15047892], [0, 0, 0, 13956921], [0, 0, 0, 12865950], [0, 0, 0, 11774979]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11683376], [0, 0, 0, 10592405], [0, 0, 0, 9501434], [0, 0, 0, 8410463], [0, 0, 0, 7319492]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15872532], [0, 0, 0, 14796765], [0, 0, 0, 13720998], [0, 0, 0, 12645230], [0, 0, 0, 11569463]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16022449], [0, 0, 0, 14946682], [0, 0, 0, 13870914], [0, 0, 0, 12795147], [0, 0, 0, 11719379]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11614186], [0, 0, 0, 10538419], [0, 0, 0, 9462651], [0, 0, 0, 8386884], [0, 0, 0, 7311117]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16486918], [0, 0, 0, 14304976], [0, 0, 0, 12123034], [0, 0, 0, 9941092], [0, 0, 0, 7759150]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11860368], [0, 0, 0, 10276224], [0, 0, 0, 8692080], [0, 0, 0, 7107935], [0, 0, 0, 5523791]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11883916], [0, 0, 0, 10321848], [0, 0, 0, 8759779], [0, 0, 0, 7197711], [0, 0, 0, 5635643]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11773774], [0, 0, 0, 10211706], [0, 0, 0, 8649638], [0, 0, 0, 7087570], [0, 0, 0, 5525502]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p43_85 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_85 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_86 : SlimCountTreeJ := .split 3 t_b0_p43_84 t_b0_p43_85

private theorem ok_b0_p43_86 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_86 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_84 ok_b0_p43_85

private def t_b0_p43_87 : SlimCountTreeJ := .split 2 t_b0_p43_71 t_b0_p43_86

private theorem ok_b0_p43_87 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_87 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_71 ok_b0_p43_86

private def t_b0_p43_88 : SlimCountTreeJ := .split 1 t_b0_p43_66 t_b0_p43_87

private theorem ok_b0_p43_88 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_88 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨278953, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_66 ok_b0_p43_87

private def t_b0_p43_89 : SlimCountTreeJ := .split 3 t_b0_p43_19 t_b0_p43_88

private theorem ok_b0_p43_89 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_89 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_19 ok_b0_p43_88

private def t_b0_p43_90 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p43_90 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_90 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_91 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 35156377712266691⟩), (false, ⟨false, 30986590029715578⟩), (false, ⟨false, 28901696188440022⟩), (false, ⟨false, 27859249267802244⟩), (false, ⟨false, 27598637537642799⟩), (false, ⟨false, 27468331672563077⟩), (false, ⟨false, 27464259614279335⟩), (true, ⟨false, 21212441305055652⟩), (true, ⟨false, 17042653622504539⟩), (true, ⟨false, 14957759781228983⟩), (true, ⟨false, 13915312860591205⟩), (true, ⟨false, 13654701130431760⟩), (true, ⟨false, 13524395265352038⟩), (true, ⟨false, 13459242332812177⟩)], [(false, ⟨false, 27140530980721900⟩), (false, ⟨false, 26978666663943183⟩), (false, ⟨false, 26897734505553824⟩), (false, ⟨false, 26857268426359145⟩), (false, ⟨false, 26837035386761805⟩), (false, ⟨false, 26826918866963135⟩), (false, ⟨false, 26821860607063800⟩), (false, ⟨false, 26819331477114133⟩), (false, ⟨false, 26818066912139299⟩), (false, ⟨false, 26817434629651882⟩), (false, ⟨false, 26817118488408174⟩), (false, ⟨false, 26816960417786320⟩), (true, ⟨false, 13166054136382802⟩), (true, ⟨false, 13019460038168114⟩), (true, ⟨false, 12946162989060770⟩), (true, ⟨false, 12909514464507098⟩), (true, ⟨false, 12891190202230262⟩), (true, ⟨false, 12882028071091844⟩), (true, ⟨false, 12877447005522635⟩), (true, ⟨false, 12875156472738031⟩), (true, ⟨false, 12874011206345729⟩), (true, ⟨false, 12873438573149578⟩), (true, ⟨false, 12873152256551502⟩), (true, ⟨false, 12873009098252464⟩), (false, ⟨false, 26816881382475393⟩), (false, ⟨false, 26816841864819929⟩), (false, ⟨false, 26816822105992197⟩), (false, ⟨false, 26816812226578331⟩), (false, ⟨false, 26816807286871398⟩), (false, ⟨false, 26816804817017932⟩), (false, ⟨false, 26816803582091199⟩), (false, ⟨false, 26816802964627832⟩), (false, ⟨false, 26816802655896149⟩), (false, ⟨false, 26816802501530307⟩), (false, ⟨false, 26816802424347386⟩), (false, ⟨false, 26816802385755926⟩), (true, ⟨false, 12872937519102945⟩), (true, ⟨false, 12872901729528186⟩), (true, ⟨false, 12872883834740806⟩), (true, ⟨false, 12872874887347116⟩), (true, ⟨false, 12872870413650271⟩), (true, ⟨false, 12872868176801849⟩), (true, ⟨false, 12872867058377638⟩), (true, ⟨false, 12872866499165532⟩), (true, ⟨false, 12872866219559479⟩), (true, ⟨false, 12872866079756453⟩), (true, ⟨false, 12872866009854940⟩), (true, ⟨false, 12872865974904183⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 35156377712266691⟩), (false, ⟨false, 30986590029715578⟩), (false, ⟨false, 28901696188440022⟩), (false, ⟨false, 27859249267802244⟩), (false, ⟨false, 27598637537642799⟩), (false, ⟨false, 27468331672563077⟩), (false, ⟨false, 27464259614279335⟩), (true, ⟨false, 21212441305055652⟩), (true, ⟨false, 17042653622504539⟩), (true, ⟨false, 14957759781228983⟩), (true, ⟨false, 13915312860591205⟩), (true, ⟨false, 13654701130431760⟩), (true, ⟨false, 13524395265352038⟩), (true, ⟨false, 13459242332812177⟩)], [(false, ⟨false, 27140530980721900⟩), (false, ⟨false, 26978666663943183⟩), (false, ⟨false, 26897734505553824⟩), (false, ⟨false, 26857268426359145⟩), (false, ⟨false, 26837035386761805⟩), (false, ⟨false, 26826918866963135⟩), (false, ⟨false, 26821860607063800⟩), (false, ⟨false, 26819331477114133⟩), (false, ⟨false, 26818066912139299⟩), (false, ⟨false, 26817434629651882⟩), (false, ⟨false, 26817118488408174⟩), (false, ⟨false, 26816960417786320⟩), (true, ⟨false, 13166054136382802⟩), (true, ⟨false, 13019460038168114⟩), (true, ⟨false, 12946162989060770⟩), (true, ⟨false, 12909514464507098⟩), (true, ⟨false, 12891190202230262⟩), (true, ⟨false, 12882028071091844⟩), (true, ⟨false, 12877447005522635⟩), (true, ⟨false, 12875156472738031⟩), (true, ⟨false, 12874011206345729⟩), (true, ⟨false, 12873438573149578⟩), (true, ⟨false, 12873152256551502⟩), (true, ⟨false, 12873009098252464⟩), (false, ⟨false, 26816881382475393⟩), (false, ⟨false, 26816841864819929⟩), (false, ⟨false, 26816822105992197⟩), (false, ⟨false, 26816812226578331⟩), (false, ⟨false, 26816807286871398⟩), (false, ⟨false, 26816804817017932⟩), (false, ⟨false, 26816803582091199⟩), (false, ⟨false, 26816802964627832⟩), (false, ⟨false, 26816802655896149⟩), (false, ⟨false, 26816802501530307⟩), (false, ⟨false, 26816802424347386⟩), (false, ⟨false, 26816802385755926⟩), (true, ⟨false, 12872937519102945⟩), (true, ⟨false, 12872901729528186⟩), (true, ⟨false, 12872883834740806⟩), (true, ⟨false, 12872874887347116⟩), (true, ⟨false, 12872870413650271⟩), (true, ⟨false, 12872868176801849⟩), (true, ⟨false, 12872867058377638⟩), (true, ⟨false, 12872866499165532⟩), (true, ⟨false, 12872866219559479⟩), (true, ⟨false, 12872866079756453⟩), (true, ⟨false, 12872866009854940⟩), (true, ⟨false, 12872865974904183⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p43_91 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_91 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_92 : SlimCountTreeJ := .split 3 t_b0_p43_90 t_b0_p43_91

private theorem ok_b0_p43_92 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_92 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_90 ok_b0_p43_91

private def t_b0_p43_93 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p43_93 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_93 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_94 : SlimCountTreeJ := .split 2 t_b0_p43_92 t_b0_p43_93

private theorem ok_b0_p43_94 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_94 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_92 ok_b0_p43_93

private def t_b0_p43_95 : SlimCountTreeJ := .split 1 t_b0_p43_89 t_b0_p43_94

private theorem ok_b0_p43_95 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨278953, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_95 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_89 ok_b0_p43_94

private def t_b0_p43_96 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3811664], [0, 0, 0, 3954204], [0, 0, 0, 5153233], [0, 0, 0, 6352261], [0, 0, 0, 7551290]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p43_96 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨278953, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_96 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_97 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5492214], [0, 0, 0, 5527785], [0, 0, 0, 7140539], [0, 0, 0, 8753294], [0, 0, 0, 10366049]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 2525626], [0, 0, 0, 2509511], [0, 0, 0, 3211042], [0, 0, 0, 3912574], [0, 0, 0, 4614105]⟩) (.active ⟨[0, 0, 0, 642542], [0, 0, 0, 658657], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4359647], [0, 0, 0, 4235900], [0, 0, 0, 5440257], [0, 0, 0, 6644615], [0, 0, 0, 7848973]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_b0_p43_97 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_97 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_98 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7363688], [0, 0, 0, 7815719], [0, 0, 0, 10037068], [0, 0, 0, 12258417], [0, 0, 0, 14479765]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7665355], [0, 0, 0, 8201348], [0, 0, 0, 10422696], [0, 0, 0, 12644045], [0, 0, 0, 14865394]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))

private theorem ok_b0_p43_98 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_98 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_99 : SlimCountTreeJ := .split 2 t_b0_p43_97 t_b0_p43_98

private theorem ok_b0_p43_99 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_99 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_97 ok_b0_p43_98

private def t_b0_p43_100 : SlimCountTreeJ := .split 1 t_b0_p43_96 t_b0_p43_99

private theorem ok_b0_p43_100 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_100 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨278953, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 4000000⟩, lamU := ⟨557906, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_96 ok_b0_p43_99

private def t_b0_p43_101 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_b0_p43_101 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_101 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_102 : SlimCountTreeJ := .split 3 t_b0_p43_100 t_b0_p43_101

private theorem ok_b0_p43_102 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_102 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_100 ok_b0_p43_101

private def t_b0_p43_103 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p43_103 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_103 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_104 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)

private theorem ok_b0_p43_104 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_104 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_105 : SlimCountTreeJ := .split 3 t_b0_p43_103 t_b0_p43_104

private theorem ok_b0_p43_105 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_105 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_103 ok_b0_p43_104

private def t_b0_p43_106 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p43_106 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_106 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_107 : SlimCountTreeJ := .split 2 t_b0_p43_105 t_b0_p43_106

private theorem ok_b0_p43_107 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_107 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_105 ok_b0_p43_106

private def t_b0_p43_108 : SlimCountTreeJ := .split 1 t_b0_p43_102 t_b0_p43_107

private theorem ok_b0_p43_108 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨278953, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_108 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_102 ok_b0_p43_107

private def t_b0_p43_109 : SlimCountTreeJ := .split 3 t_b0_p43_95 t_b0_p43_108

private theorem ok_b0_p43_109 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 6
      spec_b0_p43.rootBoxShift t_b0_p43_109 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨278953, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨278953, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_95 ok_b0_p43_108

private def t_b0_p43_110 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))))

private theorem ok_b0_p43_110 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_110 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_111 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [8], 4, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p43_111 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_111 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_112 : SlimCountTreeJ := .split 3 t_b0_p43_110 t_b0_p43_111

private theorem ok_b0_p43_112 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_112 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_110 ok_b0_p43_111

private def t_b0_p43_113 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_b0_p43_113 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_113 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_114 : SlimCountTreeJ := .split 1 t_b0_p43_112 t_b0_p43_113

private theorem ok_b0_p43_114 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨278953, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_114 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨278953, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨278953, 2000000⟩, lamU := ⟨557906, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_112 ok_b0_p43_113

private def t_b0_p43_115 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_115 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 7
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨278953, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ } t_b0_p43_115 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_116 : SlimCountTreeJ := .split 3 t_b0_p43_114 t_b0_p43_115

private theorem ok_b0_p43_116 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 7
      spec_b0_p43.rootBoxShift t_b0_p43_116 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨278953, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨278953, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨19557, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_114 ok_b0_p43_115

private def t_b0_p43_117 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_117 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 8
      spec_b0_p43.rootBoxShift t_b0_p43_117 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_118 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_118 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 9
      spec_b0_p43.rootBoxShift t_b0_p43_118 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_119 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_119 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 10
      spec_b0_p43.rootBoxShift t_b0_p43_119 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_120 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_120 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 11
      spec_b0_p43.rootBoxShift t_b0_p43_120 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_121 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_121 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 12
      spec_b0_p43.rootBoxShift t_b0_p43_121 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_122 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_122 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 13
      spec_b0_p43.rootBoxShift t_b0_p43_122 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_123 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p43_123 :
    checkJointSubtreeFast sqN_b0_p43 rc0_b0_p43 spec_b0_p43 14
      spec_b0_p43.rootBoxShift t_b0_p43_123 = true := by
  prawitz_kernel_rfl

private def roots_b0_p43 : List SlimCountTreeJ :=
  [t_b0_p43_1, t_b0_p43_2, t_b0_p43_3, t_b0_p43_4, t_b0_p43_5, t_b0_p43_6, t_b0_p43_109, t_b0_p43_116, t_b0_p43_117, t_b0_p43_118, t_b0_p43_119, t_b0_p43_120, t_b0_p43_121, t_b0_p43_122, t_b0_p43_123]

private theorem roots_b0_p43_ok :
    checkJointCountForestFast spec_b0_p43 roots_b0_p43 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p43_eq rc0_b0_p43_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p43_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p43_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p43_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p43_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p43_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p43_6
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p43_109
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p43_116
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p43_117
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p43_118
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p43_119
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p43_120
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p43_121
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p43_122
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_b0_p43_123
    (by decide))))))))))))))))

theorem b0_p43_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p43 P H) :
    Real.sqrt (spec_b0_p43.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p43.n H - gaussianCDF (H / Real.sqrt (spec_b0_p43.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p43_ok

end BerryEsseen.Data.Finite12To14.N14

end
