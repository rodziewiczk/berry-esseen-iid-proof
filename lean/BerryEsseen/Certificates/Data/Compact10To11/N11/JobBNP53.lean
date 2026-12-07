module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_bn_p53 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨53, 100⟩, pU := ⟨54, 100⟩,
    lamMax := ⟨380621, 1000000⟩, d0 := ⟨130787, 1000000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨2, 1⟩, rPos := ⟨19, 10⟩,
    outer0 := ⟨62929, 125000⟩, outer1 := ⟨521761, 1000000⟩,
    hMinus := ⟨1745537, 1000000⟩, hPlus := ⟨1745537, 1000000⟩,
    dCap := ⟨653677, 500000⟩,
    bCharge := ⟨54973, 200000⟩, gCharge := ⟨7894451, 1000000⟩, hCharge := ⟨2712643, 1000000⟩,
    gapA := ⟨772241, 1000000⟩, gapB := ⟨638023, 1000000⟩,
    quads := [
    { a := ⟨false, 958897, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 4427, 31250⟩, ⟨false, 11047, 1000000⟩)),
    useAlloc := true }

private def specTight_bn_p53 : FiniteCountSpec :=
  { spec_bn_p53 with rhoLo := ⟨11, 10⟩, thetaHiOpt := (some ⟨68408856, 1000000000⟩) }

private theorem tight_bn_p53_ok :
    checkScalarTightSpec spec_bn_p53 ⟨1005411372, 1000000000⟩ ⟨11, 10⟩
      (some ⟨68408856, 1000000000⟩) [⟨19011221, 1000000000⟩, ⟨18277913, 1000000000⟩, ⟨18242308, 1000000000⟩, ⟨18240576, 1000000000⟩] = true := by
  decide +kernel

private def sqN_bn_p53 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_bn_p53_eq :
    sqN_bn_p53 = sqrtCheckedF (DInterval.ofNat specTight_bn_p53.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p53 : ProbSlabCache :=
  { n := 11, pL := ⟨53, 100⟩, pU := ⟨54, 100⟩,
    massTbl := [(⟨false, 224975843266193⟩, ⟨false, 285020552188235⟩), (⟨false, 2905122845654744⟩, ⟨false, 3535467700547684⟩), (⟨false, 17051808007103980⟩, ⟨false, 19934020013726280⟩), (⟨false, 60052019503279320⟩, ⟨false, 67436365578350505⟩), (⟨false, 140991697964220840⟩, ⟨false, 152090526623513940⟩), (⟨false, 231716790567284946⟩, ⟨false, 240108873946058040⟩), (⟨false, 270761070620022444⟩, ⟨false, 272015362839856944⟩), (⟨false, 218090224055641080⟩, ⟨false, 228087416045842650⟩), (⟨false, 122965764627116895⟩, ⟨false, 133877396374733715⟩), (⟨false, 46221173937852430⟩, ⟨false, 52386807277069705⟩), (⟨false, 10424349866834805⟩, ⟨false, 12299511273746807⟩), (⟨false, 1068647084994670⟩, ⟨false, 1312596064787208⟩)],
    cumHiTbl := [⟨false, 285020552188235⟩, ⟨false, 3820488252735919⟩, ⟨false, 23754508266462199⟩, ⟨false, 91190873844812704⟩, ⟨false, 243281400468326644⟩, ⟨false, 483390274414384684⟩, ⟨false, 754151345034407590⟩, ⟨false, 972241569090049000⟩, ⟨false, 1095207333717166060⟩, ⟨false, 1141428507655018545⟩, ⟨false, 1151852857521853372⟩, ⟨false, 1152921504606848044⟩],
    cdfMidTbl := [⟨⟨false, 253385770073489⟩, ⟨false, 253385770073490⟩⟩, ⟨⟨false, 3460214279498183⟩, ⟨false, 3460214279498206⟩⟩, ⟨⟨false, 21908098715435953⟩, ⟨false, 21908098715436031⟩⟩, ⟨⟨false, 85583054671737313⟩, ⟨false, 85583054671737556⟩⟩, ⟨⟨false, 232103921065807063⟩, ⟨false, 232103921065807636⟩⟩, ⟨⟨false, 468112800483351835⟩, ⟨false, 468112800483352870⟩⟩, ⟨⟨false, 739649898307838791⟩, ⟨false, 739649898307840288⟩⟩, ⟨⟨false, 962802505582954771⟩, ⟨false, 962802505582956928⟩⟩, ⟨⟨false, 1091175242026166746⟩, ⟨false, 1091175242026169068⟩⟩, ⟨⟨false, 1140407796862810771⟩, ⟨false, 1140407796862813148⟩⟩, ⟨⟨false, 1151736578298339603⟩, ⟨false, 1151736578298342002⟩⟩, ⟨⟨false, 1152921504606845552⟩, ⟨false, 1152921504606847953⟩⟩] }

private theorem rc0_bn_p53_eq :
    rc0_bn_p53 = buildProbSlabCache specTight_bn_p53.n
      specTight_bn_p53.rootBoxShift.pL specTight_bn_p53.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p53_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_1 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 0
      specTight_bn_p53.rootBoxShift t_bn_p53_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_2 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 1
      specTight_bn_p53.rootBoxShift t_bn_p53_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_3 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 2
      specTight_bn_p53.rootBoxShift t_bn_p53_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_4 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 3
      specTight_bn_p53.rootBoxShift t_bn_p53_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_5 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 4
      specTight_bn_p53.rootBoxShift t_bn_p53_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_6 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 78423939080887319⟩), (true, ⟨false, 48892391795273079⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67079155478209477⟩), (true, ⟨false, 93957513011182294⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 75985303942827686⟩), (true, ⟨false, 47207874308446278⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65764716920937627⟩), (true, ⟨false, 91492144375338384⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 60291666890262883⟩), (true, ⟨false, 22289326679891108⟩)], [(false, ⟨false, 59556923607046022⟩), (false, ⟨false, 59446184021563509⟩), (false, ⟨false, 59429330977649573⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60291666890262883⟩), (true, ⟨false, 22289326679891108⟩)], [(false, ⟨false, 59556923607046022⟩), (false, ⟨false, 59446184021563509⟩), (false, ⟨false, 59429330977649573⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 50194324270768131⟩), (true, ⟨false, 9391629467406549⟩)], [(false, ⟨false, 48313298302393577⟩), (false, ⟨false, 47830389045841610⟩), (false, ⟨false, 47701688336387936⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 58484260010280574⟩), (true, ⟨false, 20365412062280360⟩)], [(false, ⟨false, 57157985185533872⟩), (false, ⟨false, 56947200514190880⟩), (false, ⟨false, 56913076469444301⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52808384919482645⟩), (true, ⟨false, 86928331459099206⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 8853087584071641⟩), (true, ⟨false, 58780295877484249⟩)], [(true, ⟨false, 57808441851464942⟩), (true, ⟨false, 57595940705057236⟩), (true, ⟨false, 57548830546107496⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 50399710125487601⟩), (true, ⟨false, 83832616346953012⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 42375101814421368⟩), (true, ⟨false, 79738500065844746⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))))

private theorem ok_bn_p53_6 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 5
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨380621, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ } t_bn_p53_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_7 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63368231505062406⟩), (true, ⟨false, 25153192358577872⟩)], [(false, ⟨false, 62324421137696170⟩), (false, ⟨false, 62177347509840808⟩), (false, ⟨false, 62156364330625079⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52808384919482645⟩), (true, ⟨false, 86928331459099206⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44653777008011588⟩), (true, ⟨false, 82803810404078454⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 50399710125487601⟩), (true, ⟨false, 83832616346953012⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 42375101814421368⟩), (true, ⟨false, 79738500065844746⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 56485139881822381⟩), (true, ⟨false, 89942235596111599⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63368231505062406⟩), (true, ⟨false, 25153192358577872⟩)], [(false, ⟨false, 62324421137696170⟩), (false, ⟨false, 62177347509840808⟩), (false, ⟨false, 62156364330625079⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56485139881822381⟩), (true, ⟨false, 89942235596111599⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p53_7 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 5
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨380621, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ } t_bn_p53_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_8 : SlimCountTree1011 := .split 3 t_bn_p53_6 t_bn_p53_7

private theorem ok_bn_p53_8 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 5
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨380621, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ } t_bn_p53_8 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨380621, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ }) (rBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨380621, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p53_6 ok_bn_p53_7

private def t_bn_p53_9 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 2 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward))) .leafJointInward) (.split 1 (.split 3 (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 34776823267855263⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32731842182570426⟩), (true, ⟨false, 73748255793463945⟩)], [(true, ⟨false, 73745351719442592⟩), (true, ⟨false, 73745032112887560⟩), (true, ⟨false, 73744995586728929⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 36429017829043723⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)) (.split 2 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36429017829043723⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward))) .leafJointInward))

private theorem ok_bn_p53_9 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 5
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨380621, 2000000⟩, lamU := ⟨761242, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ } t_bn_p53_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_10 : SlimCountTree1011 := .split 1 t_bn_p53_8 t_bn_p53_9

private theorem ok_bn_p53_10 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 5
      specTight_bn_p53.rootBoxShift t_bn_p53_10 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨380621, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ }) (rBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨380621, 2000000⟩, lamU := ⟨761242, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p53_8 ok_bn_p53_9

private def t_bn_p53_11 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))

private theorem ok_bn_p53_11 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 6
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨380621, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ } t_bn_p53_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_12 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 78423939080887319⟩), (true, ⟨false, 48892391795273079⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64748336842840491⟩), (true, ⟨false, 91873495494883803⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61234398905982026⟩), (true, ⟨false, 90839723188980651⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 75985303942827686⟩), (true, ⟨false, 47207874308446278⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65764716920937627⟩), (true, ⟨false, 91492144375338384⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 63368231505062406⟩), (true, ⟨false, 25153192358577872⟩)], [(false, ⟨false, 62324421137696170⟩), (false, ⟨false, 62177347509840808⟩), (false, ⟨false, 62156364330625079⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63368231505062406⟩), (true, ⟨false, 25153192358577872⟩)], [(false, ⟨false, 62324421137696170⟩), (false, ⟨false, 62177347509840808⟩), (false, ⟨false, 62156364330625079⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52808384919482645⟩), (true, ⟨false, 86928331459099206⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 8853087584071641⟩), (true, ⟨false, 58780295877484249⟩)], [(true, ⟨false, 57808441851464942⟩), (true, ⟨false, 57595940705057236⟩), (true, ⟨false, 57548830546107496⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 50399710125487601⟩), (true, ⟨false, 83832616346953012⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7064424572001870⟩), (true, ⟨false, 55765480993630448⟩)], [(true, ⟨false, 54680570592378242⟩), (true, ⟨false, 54427512921989310⟩), (true, ⟨false, 54367477763406499⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 52808384919482645⟩), (true, ⟨false, 86928331459099206⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52808384919482645⟩), (true, ⟨false, 86928331459099206⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 8853087584071641⟩), (true, ⟨false, 58780295877484249⟩)], [(true, ⟨false, 57808441851464942⟩), (true, ⟨false, 57595940705057236⟩), (true, ⟨false, 57548830546107496⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 8853087584071641⟩), (true, ⟨false, 58780295877484249⟩)], [(true, ⟨false, 57808441851464942⟩), (true, ⟨false, 57595940705057236⟩), (true, ⟨false, 57548830546107496⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 50399710125487601⟩), (true, ⟨false, 83832616346953012⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50399710125487601⟩), (true, ⟨false, 83832616346953012⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7064424572001870⟩), (true, ⟨false, 55765480993630448⟩)], [(true, ⟨false, 54680570592378242⟩), (true, ⟨false, 54427512921989310⟩), (true, ⟨false, 54367477763406499⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))))

private theorem ok_bn_p53_12 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 6
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨380621, 4000000⟩, lamU := ⟨761242, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ } t_bn_p53_12 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_13 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 78423939080887319⟩), (true, ⟨false, 48892391795273079⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67079155478209477⟩), (true, ⟨false, 93957513011182294⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 75985303942827686⟩), (true, ⟨false, 47207874308446278⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65764716920937627⟩), (true, ⟨false, 91492144375338384⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 63368231505062406⟩), (true, ⟨false, 25153192358577872⟩)], [(false, ⟨false, 62324421137696170⟩), (false, ⟨false, 62177347509840808⟩), (false, ⟨false, 62156364330625079⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63368231505062406⟩), (true, ⟨false, 25153192358577872⟩)], [(false, ⟨false, 62324421137696170⟩), (false, ⟨false, 62177347509840808⟩), (false, ⟨false, 62156364330625079⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52808384919482645⟩), (true, ⟨false, 86928331459099206⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 8853087584071641⟩), (true, ⟨false, 58780295877484249⟩)], [(true, ⟨false, 57808441851464942⟩), (true, ⟨false, 57595940705057236⟩), (true, ⟨false, 57548830546107496⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 50399710125487601⟩), (true, ⟨false, 83832616346953012⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7064424572001870⟩), (true, ⟨false, 55765480993630448⟩)], [(true, ⟨false, 54680570592378242⟩), (true, ⟨false, 54427512921989310⟩), (true, ⟨false, 54367477763406499⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 56485139881822381⟩), (true, ⟨false, 89942235596111599⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p53_13 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 6
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨380621, 4000000⟩, lamU := ⟨761242, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ } t_bn_p53_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_14 : SlimCountTree1011 := .split 3 t_bn_p53_12 t_bn_p53_13

private theorem ok_bn_p53_14 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 6
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨380621, 4000000⟩, lamU := ⟨761242, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ } t_bn_p53_14 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨380621, 4000000⟩, lamU := ⟨761242, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ }) (rBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨380621, 4000000⟩, lamU := ⟨761242, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p53_12 ok_bn_p53_13

private def t_bn_p53_15 : SlimCountTree1011 := .split 1 t_bn_p53_11 t_bn_p53_14

private theorem ok_bn_p53_15 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 6
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨380621, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ } t_bn_p53_15 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨380621, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ }) (rBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨380621, 4000000⟩, lamU := ⟨761242, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p53_11 ok_bn_p53_14

private def t_bn_p53_16 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 63368231505062406⟩), (true, ⟨false, 25153192358577872⟩)], [(false, ⟨false, 62324421137696170⟩), (false, ⟨false, 62177347509840808⟩), (false, ⟨false, 62156364330625079⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56485139881822381⟩), (true, ⟨false, 89942235596111599⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56485139881822381⟩), (true, ⟨false, 89942235596111599⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p53_16 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 6
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨380621, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ } t_bn_p53_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_17 : SlimCountTree1011 := .split 3 t_bn_p53_15 t_bn_p53_16

private theorem ok_bn_p53_17 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 6
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨380621, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ } t_bn_p53_17 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨380621, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ }) (rBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨380621, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p53_15 ok_bn_p53_16

private def t_bn_p53_18 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)) (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 36429017829043723⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward))) .leafJointInward) (.split 1 (.split 3 (.split 2 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 36429017829043723⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36429017829043723⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward))

private theorem ok_bn_p53_18 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 6
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨380621, 2000000⟩, lamU := ⟨761242, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ } t_bn_p53_18 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_19 : SlimCountTree1011 := .split 1 t_bn_p53_17 t_bn_p53_18

private theorem ok_bn_p53_19 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 6
      specTight_bn_p53.rootBoxShift t_bn_p53_19 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨380621, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ }) (rBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨380621, 2000000⟩, lamU := ⟨761242, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨130787, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p53_17 ok_bn_p53_18

private def t_bn_p53_20 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63368231505062406⟩), (true, ⟨false, 25153192358577872⟩)], [(false, ⟨false, 62324421137696170⟩), (false, ⟨false, 62177347509840808⟩), (false, ⟨false, 62156364330625079⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56485139881822381⟩), (true, ⟨false, 89942235596111599⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56485139881822381⟩), (true, ⟨false, 89942235596111599⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 3 (.split 1 (.split 3 (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 36429017829043723⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)) (.split 2 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 36429017829043723⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_bn_p53_20 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 7
      specTight_bn_p53.rootBoxShift t_bn_p53_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_21 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_21 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 8
      specTight_bn_p53.rootBoxShift t_bn_p53_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_22 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_22 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 9
      specTight_bn_p53.rootBoxShift t_bn_p53_22 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_23 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_23 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 10
      specTight_bn_p53.rootBoxShift t_bn_p53_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_24 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_24 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 11
      specTight_bn_p53.rootBoxShift t_bn_p53_24 = true := by
  prawitz_kernel_rfl

private def roots_bn_p53 : List SlimCountTree1011 :=
  [t_bn_p53_1, t_bn_p53_2, t_bn_p53_3, t_bn_p53_4, t_bn_p53_5, t_bn_p53_10, t_bn_p53_19, t_bn_p53_20, t_bn_p53_21, t_bn_p53_22, t_bn_p53_23, t_bn_p53_24]

private theorem roots_bn_p53_ok :
    checkSlimCountForest1011Fast specTight_bn_p53 roots_bn_p53 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p53_eq rc0_bn_p53_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p53_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p53_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p53_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p53_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p53_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p53_10
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p53_19
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p53_20
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p53_21
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p53_22
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p53_23
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p53_24
    (by decide)))))))))))))

theorem bn_p53_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p53 P H) :
    Real.sqrt (spec_bn_p53.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p53.n H - gaussianCDF (H / Real.sqrt (spec_bn_p53.n : ℝ))) ≤
      spec_bn_p53.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_bn_p53) (checkScalarTightSpec_sound tight_bn_p53_ok hyp) roots_bn_p53_ok

theorem bn_p53_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p53 P H) :
    Real.sqrt (spec_bn_p53.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p53.n H - gaussianCDF (H / Real.sqrt (spec_bn_p53.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_bn_p53) (checkScalarTightSpec_sound tight_bn_p53_ok hyp) (by prawitz_kernel_rfl) roots_bn_p53_ok

end BerryEsseen.Data.Compact10To11.N11

end
