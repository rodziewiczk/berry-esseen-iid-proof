module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_bn_p49 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨49, 100⟩, pU := ⟨50, 100⟩,
    lamMax := ⟨261553, 500000⟩, d0 := ⟨100637, 500000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨2, 1⟩, rPos := ⟨21, 10⟩,
    outer0 := ⟨562513, 1000000⟩, outer1 := ⟨302569, 500000⟩,
    hMinus := ⟨1758997, 1000000⟩, hPlus := ⟨1758997, 1000000⟩,
    dCap := ⟨264787, 200000⟩,
    bCharge := ⟨106987, 1000000⟩, gCharge := ⟨3023119, 500000⟩, hCharge := ⟨2326391, 1000000⟩,
    gapA := ⟨34297, 62500⟩, gapB := ⟨35473, 62500⟩,
    quads := [
    { a := ⟨false, 971067, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 97297, 1000000⟩, ⟨false, 115351, 1000000⟩)),
    useAlloc := true }

private def specTight_bn_p49 : FiniteCountSpec :=
  { spec_bn_p49 with rhoLo := ⟨11, 10⟩, thetaHiOpt := (some ⟨79727591, 1000000000⟩) }

private theorem tight_bn_p49_ok :
    checkScalarTightSpec spec_bn_p49 ⟨1000000000, 1000000000⟩ ⟨11, 10⟩
      (some ⟨79727591, 1000000000⟩) [⟨23303991, 1000000000⟩, ⟨21759075, 1000000000⟩, ⟨21656815, 1000000000⟩, ⟨21650029, 1000000000⟩] = true := by
  decide +kernel

private def sqN_bn_p49 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_bn_p49_eq :
    sqN_bn_p49 = sqrtCheckedF (DInterval.ofNat specTight_bn_p49.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p49 : ProbSlabCache :=
  { n := 11, pL := ⟨49, 100⟩, pU := ⟨50, 100⟩,
    massTbl := [(⟨false, 562949953421312⟩, ⟨false, 699957508996026⟩), (⟨false, 6192449487634432⟩, ⟨false, 7397590144095261⟩), (⟨false, 30962247438172160⟩, ⟨false, 35537442849085045⟩), (⟨false, 92886742314516480⟩, ⟨false, 102431452917950970⟩), (⟨false, 185773484629032960⟩, ⟨false, 196829066391356850⟩), (⟨false, 260082878480646144⟩, ⟨false, 264754391263668306⟩), (⟨false, 254371866116073090⟩, ⟨false, 260082878480646144⟩), (⟨false, 174568927726716600⟩, ⟨false, 185773484629032960⟩), (⟨false, 83861543711854095⟩, ⟨false, 92886742314516480⟩), (⟨false, 26857618574384620⟩, ⟨false, 30962247438172160⟩), (⟨false, 5160875726058228⟩, ⟨false, 6192449487634432⟩), (⟨false, 450771676607581⟩, ⟨false, 562949953421312⟩)],
    cumHiTbl := [⟨false, 699957508996026⟩, ⟨false, 8097547653091287⟩, ⟨false, 43634990502176332⟩, ⟨false, 146066443420127302⟩, ⟨false, 342895509811484152⟩, ⟨false, 607649901075152458⟩, ⟨false, 862021767191226010⟩, ⟨false, 1036590694917943270⟩, ⟨false, 1120452238629797530⟩, ⟨false, 1147309857204182260⟩, ⟨false, 1152470732930240499⟩, ⟨false, 1152921504606848082⟩],
    cdfMidTbl := [⟨⟨false, 628065443788871⟩, ⟨false, 628065443788873⟩⟩, ⟨⟨false, 7399978991175815⟩, ⟨false, 7399978991175828⟩⟩, ⟨⟨false, 40589060238270225⟩, ⟨false, 40589060238270293⟩⟩, ⟨⟨false, 138184675390617240⟩, ⟨false, 138184675390617473⟩⟩, ⟨⟨false, 329510732817990570⟩, ⟨false, 329510732817991133⟩⟩, ⟨⟨false, 592063124495554404⟩, ⟨false, 592063124495555429⟩⟩, ⟨⟨false, 849416458912176078⟩, ⟨false, 849416458912177565⟩⟩, ⟨⟨false, 1029600193758325728⟩, ⟨false, 1029600193758327545⟩⟩, ⟨⟨false, 1117908063806686218⟩, ⟨false, 1117908063806688200⟩⟩, ⟨⟨false, 1146761130258130728⟩, ⟨false, 1146761130258132765⟩⟩, ⟨⟨false, 1152417473978314896⟩, ⟨false, 1152417473978316955⟩⟩, ⟨⟨false, 1152921504606846158⟩, ⟨false, 1152921504606848219⟩⟩] }

private theorem rc0_bn_p49_eq :
    rc0_bn_p49 = buildProbSlabCache specTight_bn_p49.n
      specTight_bn_p49.rootBoxShift.pL specTight_bn_p49.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p49_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p49_1 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 0
      specTight_bn_p49.rootBoxShift t_bn_p49_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p49_2 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 1
      specTight_bn_p49.rootBoxShift t_bn_p49_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p49_3 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 2
      specTight_bn_p49.rootBoxShift t_bn_p49_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p49_4 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 3
      specTight_bn_p49.rootBoxShift t_bn_p49_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_5 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 141919230312367935⟩), (true, ⟨false, 141919230312367935⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 148161218060708215⟩), (true, ⟨false, 148161218060708215⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 71614575535917458⟩), (true, ⟨false, 25491660554446834⟩)], [(false, ⟨false, 70615756088816502⟩), (false, ⟨false, 70419473493450973⟩), (false, ⟨false, 70380488655027321⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 56575515618802417⟩), (true, ⟨false, 8725407264624944⟩)], [(false, ⟨false, 53989078172173546⟩), (false, ⟨false, 53075475717242127⟩), (false, ⟨false, 52736482647004584⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55550851993644108⟩), (true, ⟨false, 99960098703528716⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))))))) .leafJointInward)

private theorem ok_bn_p49_5 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 4
      specTight_bn_p49.rootBoxShift t_bn_p49_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_6 : SlimCountTree1011 :=
  (.split 3 (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[(false, ⟨false, 141919230312367935⟩), (true, ⟨false, 141919230312367935⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 .leafRhoVariance (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100848605705875444⟩), (true, ⟨false, 68564666062515972⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 87572779353420820⟩), (true, ⟨false, 115450219406959149⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 97896740476399376⟩), (true, ⟨false, 65493327573526358⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85186115445310281⟩), (true, ⟨false, 113005148053100651⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))))) (.split 1 .leafRhoVariance (.split 3 (.split 1 .leafRhoVariance (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 100848605705875444⟩), (true, ⟨false, 68564666062515972⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 87572779353420820⟩), (true, ⟨false, 115450219406959149⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 67089431079617516⟩), (true, ⟨false, 77505615971058051⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62115483876884163⟩), (true, ⟨false, 101149056937466239⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 97896740476399376⟩), (true, ⟨false, 65493327573526358⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 85186115445310281⟩), (true, ⟨false, 113005148053100651⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85186115445310281⟩), (true, ⟨false, 113005148053100651⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 1 .leafRhoVariance (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 100848605705875444⟩), (true, ⟨false, 68564666062515972⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 87572779353420820⟩), (true, ⟨false, 115450219406959149⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 97896740476399376⟩), (true, ⟨false, 65493327573526358⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85186115445310281⟩), (true, ⟨false, 113005148053100651⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))))

private theorem ok_bn_p49_6 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨261553, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_7 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[(false, ⟨false, 145020179755229943⟩), (true, ⟨false, 145020179755229943⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 83269375788112150⟩), (true, ⟨false, 41334443167090511⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83269375788112150⟩), (true, ⟨false, 41334443167090511⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65663303821549563⟩), (true, ⟨false, 105248260755887194⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65663303821549563⟩), (true, ⟨false, 105248260755887194⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 80176024490208656⟩), (true, ⟨false, 38440961979240087⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80176024490208656⟩), (true, ⟨false, 38440961979240087⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 64468543922423112⟩), (true, ⟨false, 103422968219162341⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p49_7 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_8 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 94626897090186004⟩), (true, ⟨false, 57888430317651416⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 93109499107213670⟩), (true, ⟨false, 56214018018829075⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 87554979280567778⟩), (true, ⟨false, 47824515717546260⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 77878429797598149⟩), (true, ⟨false, 111326888120883533⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77878429797598149⟩), (true, ⟨false, 111326888120883533⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 91773013527484406⟩), (true, ⟨false, 55095347784161037⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 90261589794334985⟩), (true, ⟨false, 53420429777561399⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84597128784556966⟩), (true, ⟨false, 44978833644711552⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 76501860652186817⟩), (true, ⟨false, 109411652533848005⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76501860652186817⟩), (true, ⟨false, 109411652533848005⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p49_8 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1046212, 8000000⟩, lamU := ⟨1307765, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_8 = true := by
  prawitz_kernel_rfl

private def pc_bn_p49_9 : ProbSlabCache :=
  { n := 11, pL := ⟨98, 200⟩, pU := ⟨99, 200⟩,
    massTbl := [(⟨false, 628065443788871⟩, ⟨false, 699957508996026⟩), (⟨false, 6771913547386944⟩, ⟨false, 7397590144095261⟩), (⟨false, 33189081247094410⟩, ⟨false, 35537442849085045⟩), (⟨false, 97595615152347015⟩, ⟨false, 102431452917950970⟩), (⟨false, 191326057427373330⟩, ⟨false, 196829066391356850⟩), (⟨false, 262552391677563834⟩, ⟨false, 264754391263668306⟩), (⟨false, 254371866116073090⟩, ⟨false, 257353334416622136⟩), (⟨false, 174568927726716600⟩, ⟨false, 180183734846149980⟩), (⟨false, 83861543711854095⟩, ⟨false, 88307870048360655⟩), (⟨false, 26857618574384620⟩, ⟨false, 28853066451444565⟩), (⟨false, 5160875726058228⟩, ⟨false, 5656343720184190⟩), (⟨false, 450771676607581⟩, ⟨false, 504030628531264⟩)],
    cumHiTbl := [⟨false, 699957508996026⟩, ⟨false, 8097547653091287⟩, ⟨false, 43634990502176332⟩, ⟨false, 146066443420127302⟩, ⟨false, 342895509811484152⟩, ⟨false, 607649901075152458⟩, ⟨false, 862021767191226010⟩, ⟨false, 1036590694917943270⟩, ⟨false, 1120452238629797530⟩, ⟨false, 1147309857204182260⟩, ⟨false, 1152470732930240499⟩, ⟨false, 1152921504606848082⟩],
    cdfMidTbl := [⟨⟨false, 663126299442310⟩, ⟨false, 663126299442312⟩⟩, ⟨⟨false, 7741917880188547⟩, ⟨false, 7741917880188560⟩⟩, ⟨⟨false, 42089748949326672⟩, ⟨false, 42089748949326795⟩⟩, ⟨⟨false, 142087621667851992⟩, ⟨false, 142087621667852280⟩⟩, ⟨⟨false, 336172162806270582⟩, ⟨false, 336172162806271200⟩⟩, ⟨⟨false, 599859435939156492⟩, ⟨false, 599859435939157572⟩⟩, ⟨⟨false, 855752996565651822⟩, ⟨false, 855752996565653364⟩⟩, ⟨⟨false, 1033131713819063232⟩, ⟨false, 1033131713819065434⟩⟩, ⟨⟨false, 1119199712092270347⟩, ⟨false, 1119199712092272714⟩⟩, ⟨⟨false, 1147041084275885777⟩, ⟨false, 1147041084275888199⟩⟩, ⟨⟨false, 1152444779172607195⟩, ⟨false, 1152444779172609639⟩⟩, ⟨⟨false, 1152921504606845493⟩, ⟨false, 1152921504606847938⟩⟩] }

private theorem pc_bn_p49_9_eq :
    pc_bn_p49_9 = buildProbSlabCache specTight_bn_p49.n ⟨98, 200⟩ ⟨99, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p49_10 : ProbSlabCache :=
  { n := 11, pL := ⟨99, 200⟩, pU := ⟨100, 200⟩,
    massTbl := [(⟨false, 562949953421312⟩, ⟨false, 628065443788873⟩), (⟨false, 6192449487634432⟩, ⟨false, 6771913547386955⟩), (⟨false, 30962247438172160⟩, ⟨false, 33189081247094465⟩), (⟨false, 92886742314516480⟩, ⟨false, 97595615152347180⟩), (⟨false, 185773484629032960⟩, ⟨false, 191326057427373660⟩), (⟨false, 260082878480646144⟩, ⟨false, 262552391677564296⟩), (⟨false, 257353334416621674⟩, ⟨false, 260082878480646144⟩), (⟨false, 180183734846149650⟩, ⟨false, 185773484629032960⟩), (⟨false, 88307870048360490⟩, ⟨false, 92886742314516480⟩), (⟨false, 28853066451444510⟩, ⟨false, 30962247438172160⟩), (⟨false, 5656343720184168⟩, ⟨false, 6192449487634432⟩), (⟨false, 504030628531262⟩, ⟨false, 562949953421312⟩)],
    cumHiTbl := [⟨false, 628065443788873⟩, ⟨false, 7399978991175828⟩, ⟨false, 40589060238270293⟩, ⟨false, 138184675390617473⟩, ⟨false, 329510732817991133⟩, ⟨false, 592063124495555429⟩, ⟨false, 849416458912177565⟩, ⟨false, 1029600193758327545⟩, ⟨false, 1117908063806688200⟩, ⟨false, 1146761130258132765⟩, ⟨false, 1152417473978316955⟩, ⟨false, 1152921504606848219⟩],
    cdfMidTbl := [⟨⟨false, 594697984813492⟩, ⟨false, 594697984813494⟩⟩, ⟨⟨false, 7071284496041028⟩, ⟨false, 7071284496041041⟩⟩, ⟨⟨false, 39131998817789283⟩, ⟨false, 39131998817789351⟩⟩, ⟨⟨false, 134357105534623608⟩, ⟨false, 134357105534623841⟩⟩, ⟨⟨false, 322912291968952278⟩, ⟨false, 322912291968952841⟩⟩, ⟨⟨false, 584262913563996798⟩, ⟨false, 584262913563998285⟩⟩, ⟨⟨false, 843013031461578570⟩, ⟨false, 843013031461580519⟩⟩, ⟨⟨false, 1025995524217863990⟩, ⟨false, 1025995524217866269⟩⟩, ⟨⟨false, 1116576409935527760⟩, ⟨false, 1116576409935530204⟩⟩, ⟨⟨false, 1146469604392932555⟩, ⟨false, 1146469604392935054⟩⟩, ⟨⟨false, 1152388754340219670⟩, ⟨false, 1152388754340222180⟩⟩, ⟨⟨false, 1152921504606845692⟩, ⟨false, 1152921504606848204⟩⟩] }

private theorem pc_bn_p49_10_eq :
    pc_bn_p49_10 = buildProbSlabCache specTight_bn_p49.n ⟨99, 200⟩ ⟨100, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p49_11 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81703452230557468⟩), (true, ⟨false, 39621985514663522⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 32154392677625677⟩), (true, ⟨false, 15953602944147522⟩)], [(false, ⟨false, 30987980154862650⟩), (true, ⟨false, 15094866791227547⟩), (false, ⟨false, 30987979876768234⟩), (true, ⟨false, 15094866586488893⟩), (false, ⟨false, 30987979876768169⟩), (true, ⟨false, 15094866586488846⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p49_11 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_9 specTight_bn_p49 5
      { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_12 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65663303821549563⟩), (true, ⟨false, 105248260755887194⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 30953345306935693⟩), (true, ⟨false, 44892651960722919⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 30953345306935693⟩), (true, ⟨false, 44892651960722919⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 25321524521241888⟩), (true, ⟨false, 77569800470910974⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30223223717531766⟩), (true, ⟨false, 43776946040569973⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25014248711294237⟩), (true, ⟨false, 76809861422430250⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 19269355845988633⟩), (true, ⟨false, 34921813998114365⟩)], [(false, ⟨false, 18278919345053643⟩), (true, ⟨false, 33986391113537177⟩), (false, ⟨false, 17629348717075377⟩), (true, ⟨false, 33440872557595882⟩), (false, ⟨false, 17195182867474493⟩), (true, ⟨false, 33082411645284725⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 16203835862267077⟩), (true, ⟨false, 70505545724948911⟩)], [(true, ⟨false, 70358811112498801⟩), (true, ⟨false, 70328101234944619⟩), (true, ⟨false, 70321667177734796⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 16203835862267077⟩), (true, ⟨false, 70505545724948911⟩)], [(true, ⟨false, 70358811112498801⟩), (true, ⟨false, 70328101234944619⟩), (true, ⟨false, 70321667177734796⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18291924305310319⟩), (true, ⟨false, 33666223004728166⟩)], [(false, ⟨false, 17113574759137101⟩), (true, ⟨false, 32723894786277910⟩), (false, ⟨false, 17113574478196676⟩), (true, ⟨false, 32723894561609355⟩), (false, ⟨false, 17113574478196611⟩), (true, ⟨false, 32723894561609303⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 15955286488936151⟩), (true, ⟨false, 69770835197702430⟩)], [(true, ⟨false, 69620606156700919⟩), (true, ⟨false, 69588895611050523⟩), (true, ⟨false, 69582193739484512⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 15955286488936151⟩), (true, ⟨false, 69770835197702430⟩)], [(true, ⟨false, 69620606156700919⟩), (true, ⟨false, 69588895611050523⟩), (true, ⟨false, 69582193739484512⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p49_12 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_9 specTight_bn_p49 5
      { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_12 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_13 : SlimCountTree1011 := .split 2 t_bn_p49_11 t_bn_p49_12

private theorem ok_bn_p49_13 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_9 specTight_bn_p49 5
      { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_13 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_11 ok_bn_p49_12

private def t_bn_p49_14 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 78610854368677159⟩), (true, ⟨false, 36726460493713613⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47370666411209734⟩), (true, ⟨false, 1671395652⟩)], [(false, ⟨false, 47370664739814479⟩), (true, ⟨false, 397⟩), (false, ⟨false, 47370664739814082⟩), (true, ⟨false, 0⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 31580444845848259⟩), (true, ⟨false, 14812007443652994⟩)], [(false, ⟨false, 31580443159876455⟩), (true, ⟨false, 14812005757681190⟩), (false, ⟨false, 31580443159876055⟩), (true, ⟨false, 14812005757680790⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 76640897381515377⟩), (true, ⟨false, 34868422634863196⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 70524666002810956⟩), (true, ⟨false, 26741608795800505⟩)], [(false, ⟨false, 70149936306149965⟩), (false, ⟨false, 70084349054119042⟩), (false, ⟨false, 70072826965882825⟩)], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p49_14 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_10 specTight_bn_p49 5
      { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_14 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_15 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[(false, ⟨false, 64468543922423112⟩), (true, ⟨false, 103422968219162341⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29439448303267230⟩), (true, ⟨false, 42609536166025778⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24662531175313834⟩), (true, ⟨false, 76001435574107536⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28600582394593060⟩), (true, ⟨false, 41388977563807410⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24266687837311422⟩), (true, ⟨false, 75144545433908375⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 15662067833067465⟩), (true, ⟨false, 68989782782795896⟩)], [(true, ⟨false, 68831621215918111⟩), (true, ⟨false, 68797910804174608⟩), (true, ⟨false, 68790711563142112⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 15662067833067465⟩), (true, ⟨false, 68989782782795896⟩)], [(true, ⟨false, 68831621215918111⟩), (true, ⟨false, 68797910804174608⟩), (true, ⟨false, 68790711563142112⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 15324496362911345⟩), (true, ⟨false, 68162203160366935⟩)], [(true, ⟨false, 67991700354739369⟩), (true, ⟨false, 67954964510282554⟩), (true, ⟨false, 67947033037054623⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 15324496362911345⟩), (true, ⟨false, 68162203160366935⟩)], [(true, ⟨false, 67991700354739369⟩), (true, ⟨false, 67954964510282554⟩), (true, ⟨false, 67947033037054623⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p49_15 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_10 specTight_bn_p49 5
      { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_16 : SlimCountTree1011 := .split 2 t_bn_p49_14 t_bn_p49_15

private theorem ok_bn_p49_16 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_10 specTight_bn_p49 5
      { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_16 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_14 ok_bn_p49_15

private def t_bn_p49_17 : SlimCountTree1011 := .split 0 t_bn_p49_13 t_bn_p49_16

private theorem ok_bn_p49_17 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_17 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p49_9_eq pc_bn_p49_10_eq ok_bn_p49_13 ok_bn_p49_16

private def t_bn_p49_18 : SlimCountTree1011 := .split 1 t_bn_p49_8 t_bn_p49_17

private theorem ok_bn_p49_18 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_18 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1046212, 8000000⟩, lamU := ⟨1307765, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_8 ok_bn_p49_17

private def t_bn_p49_19 : SlimCountTree1011 := .split 3 t_bn_p49_7 t_bn_p49_18

private theorem ok_bn_p49_19 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_19 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_7 ok_bn_p49_18

private def t_bn_p49_20 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 71614575535917458⟩), (true, ⟨false, 25491660554446834⟩)], [(false, ⟨false, 70615756088816502⟩), (false, ⟨false, 70419473493450973⟩), (false, ⟨false, 70380488655027321⟩)], (.ownSingle 12)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68529467020712809⟩), (true, ⟨false, 22506163741204143⟩)], [(false, ⟨false, 67216179897969087⟩), (false, ⟨false, 66941753297296718⟩), (false, ⟨false, 66883509719989380⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 56575515618802417⟩), (true, ⟨false, 8725407264624944⟩)], [(false, ⟨false, 53989078172173546⟩), (false, ⟨false, 53075475717242127⟩), (false, ⟨false, 52736482647004584⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 71614575535917458⟩), (true, ⟨false, 25491660554446834⟩)], [(false, ⟨false, 70615756088816502⟩), (false, ⟨false, 70419473493450973⟩), (false, ⟨false, 70380488655027321⟩)], (.ownSingle 11)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68529467020712809⟩), (true, ⟨false, 22506163741204143⟩)], [(false, ⟨false, 67216179897969087⟩), (false, ⟨false, 66941753297296718⟩), (false, ⟨false, 66883509719989380⟩)], (.ownSingle 11)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 56575515618802417⟩), (true, ⟨false, 8725407264624944⟩)], [(false, ⟨false, 53989078172173546⟩), (false, ⟨false, 53075475717242127⟩), (false, ⟨false, 52736482647004584⟩)], .emptyVarId⟩, [], [], 0, false⟩)))

private theorem ok_bn_p49_20 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_21 : SlimCountTree1011 :=
  (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 53964724580252974⟩), (true, ⟨false, 98784761359254698⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10328626677912447⟩), (true, ⟨false, 66893563551187971⟩)], [(true, ⟨false, 65558744354348175⟩), (true, ⟨false, 65214807473431458⟩), (true, ⟨false, 65124661396889865⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 52937572820696715⟩), (true, ⟨false, 97046963609321337⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52937572820696715⟩), (true, ⟨false, 97046963609321337⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p49_21 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_22 : SlimCountTree1011 :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10328626677912447⟩), (true, ⟨false, 66893563551187971⟩)], [(true, ⟨false, 65558744354348175⟩), (true, ⟨false, 65214807473431458⟩), (true, ⟨false, 65124661396889865⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 7303271578320535⟩), (true, ⟨false, 63716877815910354⟩)], [(true, ⟨false, 62548744309837585⟩), (true, ⟨false, 62226179770488875⟩), (true, ⟨false, 62135637798139640⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7110666784264876⟩), (true, ⟨false, 62984767353119211⟩)], [(true, ⟨false, 61818853865746217⟩), (true, ⟨false, 61493232126423373⟩), (true, ⟨false, 61400763956604315⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9837198513502343⟩), (true, ⟨false, 65350050890393583⟩)], [(true, ⟨false, 64019526484917599⟩), (true, ⟨false, 63668966412642868⟩), (true, ⟨false, 63574955301711222⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 6873201540592188⟩), (true, ⟨false, 62201992424470195⟩)], [(true, ⟨false, 61033132330422020⟩), (true, ⟨false, 60702487162242804⟩), (true, ⟨false, 60607344344483676⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6591187593013477⟩), (true, ⟨false, 61367978048856436⟩)], [(true, ⟨false, 60191018689199934⟩), (true, ⟨false, 59853272671120045⟩), (true, ⟨false, 59754631668138208⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p49_22 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_22 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_23 : SlimCountTree1011 := .split 3 t_bn_p49_21 t_bn_p49_22

private theorem ok_bn_p49_23 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_23 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_21 ok_bn_p49_22

private def t_bn_p49_24 : SlimCountTree1011 := .split 2 t_bn_p49_20 t_bn_p49_23

private theorem ok_bn_p49_24 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_24 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_20 ok_bn_p49_23

private def t_bn_p49_25 : SlimCountTree1011 := .split 1 t_bn_p49_19 t_bn_p49_24

private theorem ok_bn_p49_25 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_25 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_19 ok_bn_p49_24

private def t_bn_p49_26 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 93109499107213670⟩), (true, ⟨false, 56214018018829075⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 87554979280567778⟩), (true, ⟨false, 47824515717546260⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 94626897090186004⟩), (true, ⟨false, 57888430317651416⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 51112892041745379⟩), (true, ⟨false, 63285214507517695⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44251422143844966⟩), (true, ⟨false, 90385926148081948⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 50353097422750345⟩), (true, ⟨false, 62201827183112445⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 43817540017101565⟩), (true, ⟨false, 89567328003707608⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41214105296823235⟩), (true, ⟨false, 54235964034073733⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 34666899781955282⟩), (true, ⟨false, 84199917531984697⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34666899781955282⟩), (true, ⟨false, 84199917531984697⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 40469732933420835⟩), (true, ⟨false, 53134612696614718⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34297923467510542⟩), (true, ⟨false, 83412477418739766⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76180653607933677⟩), (true, ⟨false, 109802642380337527⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41214105296823235⟩), (true, ⟨false, 54235964034073733⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34666899781955282⟩), (true, ⟨false, 84199917531984697⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 40469732933420835⟩), (true, ⟨false, 53134612696614718⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34297923467510542⟩), (true, ⟨false, 83412477418739766⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p49_26 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_9 specTight_bn_p49 5
      { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1046212, 8000000⟩, lamU := ⟨1307765, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_26 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_27 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 90261589794334985⟩), (true, ⟨false, 53420429777561399⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84597128784556966⟩), (true, ⟨false, 44978833644711552⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 91773013527484406⟩), (true, ⟨false, 55095347784161037⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49548314843540760⟩), (true, ⟨false, 61073983225490604⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 43339770483176811⟩), (true, ⟨false, 88704045506023163⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 48698680546366590⟩), (true, ⟨false, 59901659668472635⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 42818432865486291⟩), (true, ⟨false, 87796265989484289⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 39677641139821419⟩), (true, ⟨false, 51985712453575998⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 33884761732654709⟩), (true, ⟨false, 82578795038307081⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38837659046372072⟩), (true, ⟨false, 50788881245807926⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 33427736230588166⟩), (true, ⟨false, 81698997548564908⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74817355702134732⟩), (true, ⟨false, 107893837590005291⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 39677641139821419⟩), (true, ⟨false, 51985712453575998⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 33884761732654709⟩), (true, ⟨false, 82578795038307081⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 67413227635031830⟩), (true, ⟨false, 103533838039533431⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p49_27 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_10 specTight_bn_p49 5
      { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1046212, 8000000⟩, lamU := ⟨1307765, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_27 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_28 : SlimCountTree1011 := .split 0 t_bn_p49_26 t_bn_p49_27

private theorem ok_bn_p49_28 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1046212, 8000000⟩, lamU := ⟨1307765, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_28 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1046212, 8000000⟩, lamU := ⟨1307765, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1046212, 8000000⟩, lamU := ⟨1307765, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p49_9_eq pc_bn_p49_10_eq ok_bn_p49_26 ok_bn_p49_27

private def t_bn_p49_29 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 81326608956141998⟩), (true, ⟨false, 39243008279464868⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79812605645358648⟩), (true, ⟨false, 37824848449419619⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 75033888567399267⟩), (true, ⟨false, 31188564255056893⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73546769718095864⟩), (true, ⟨false, 29746302414072581⟩)], [(false, ⟨false, 73452002613403392⟩), (false, ⟨false, 73436300716428323⟩), (false, ⟨false, 73433692571348460⟩)], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81703452230557468⟩), (true, ⟨false, 39621985514663522⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75465304486890971⟩), (true, ⟨false, 31597961646438242⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_bn_p49_29 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_9 specTight_bn_p49 5
      { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_29 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_30 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30953345306935693⟩), (true, ⟨false, 44892651960722919⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 25321524521241888⟩), (true, ⟨false, 77569800470910974⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25321524521241888⟩), (true, ⟨false, 77569800470910974⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30223223717531766⟩), (true, ⟨false, 43776946040569973⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 25014248711294237⟩), (true, ⟨false, 76809861422430250⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25014248711294237⟩), (true, ⟨false, 76809861422430250⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 19269355845988633⟩), (true, ⟨false, 34921813998114365⟩)], [(false, ⟨false, 18278919345053643⟩), (true, ⟨false, 33986391113537177⟩), (false, ⟨false, 17629348717075377⟩), (true, ⟨false, 33440872557595882⟩), (false, ⟨false, 17195182867474493⟩), (true, ⟨false, 33082411645284725⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 15277634581073867⟩), (true, ⟨false, 69485315243481117⟩)], [(true, ⟨false, 69476042624903742⟩), (true, ⟨false, 69474074767797260⟩), (true, ⟨false, 69473654811274397⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10794367734508332⟩), (true, ⟨false, 66142606884713366⟩)], [(true, ⟨false, 65648593144619728⟩), (true, ⟨false, 65528224871809709⟩), (true, ⟨false, 65498714272311094⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 5918978], [0, 0, 0, 5797478], [0, 0, 0, 5675979], [0, 0, 0, 5554480], [0, 0, 0, 5432980]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 15277634581073867⟩), (true, ⟨false, 69485315243481117⟩)], [(true, ⟨false, 69476042624903742⟩), (true, ⟨false, 69474074767797260⟩), (true, ⟨false, 69473654811274397⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10794367734508332⟩), (true, ⟨false, 66142606884713366⟩)], [(true, ⟨false, 65648593144619728⟩), (true, ⟨false, 65528224871809709⟩), (true, ⟨false, 65498714272311094⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18291924305310319⟩), (true, ⟨false, 33666223004728166⟩)], [(false, ⟨false, 17113574759137101⟩), (true, ⟨false, 32723894786277910⟩), (false, ⟨false, 17113574478196676⟩), (true, ⟨false, 32723894561609355⟩), (false, ⟨false, 17113574478196611⟩), (true, ⟨false, 32723894561609303⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 15033464384383249⟩), (true, ⟨false, 68752167304818675⟩)], [(true, ⟨false, 68737344311477987⟩), (true, ⟨false, 68734165045663744⟩), (true, ⟨false, 68733480893436609⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10578579207348923⟩), (true, ⟨false, 65412307774453965⟩)], [(true, ⟨false, 64915560381031716⟩), (true, ⟨false, 64793286105013629⟩), (true, ⟨false, 64762997219459777⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 15033464384383249⟩), (true, ⟨false, 68752167304818675⟩)], [(true, ⟨false, 68737344311477987⟩), (true, ⟨false, 68734165045663744⟩), (true, ⟨false, 68733480893436609⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10578579207348923⟩), (true, ⟨false, 65412307774453965⟩)], [(true, ⟨false, 64915560381031716⟩), (true, ⟨false, 64793286105013629⟩), (true, ⟨false, 64762997219459777⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30953345306935693⟩), (true, ⟨false, 44892651960722919⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25321524521241888⟩), (true, ⟨false, 77569800470910974⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30223223717531766⟩), (true, ⟨false, 43776946040569973⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25014248711294237⟩), (true, ⟨false, 76809861422430250⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 19269355845988633⟩), (true, ⟨false, 34921813998114365⟩)], [(false, ⟨false, 18278919345053643⟩), (true, ⟨false, 33986391113537177⟩), (false, ⟨false, 17629348717075377⟩), (true, ⟨false, 33440872557595882⟩), (false, ⟨false, 17195182867474493⟩), (true, ⟨false, 33082411645284725⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 16203835862267077⟩), (true, ⟨false, 70505545724948911⟩)], [(true, ⟨false, 70358811112498801⟩), (true, ⟨false, 70328101234944619⟩), (true, ⟨false, 70321667177734796⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18291924305310319⟩), (true, ⟨false, 33666223004728166⟩)], [(false, ⟨false, 17113574759137101⟩), (true, ⟨false, 32723894786277910⟩), (false, ⟨false, 17113574478196676⟩), (true, ⟨false, 32723894561609355⟩), (false, ⟨false, 17113574478196611⟩), (true, ⟨false, 32723894561609303⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 15955286488936151⟩), (true, ⟨false, 69770835197702430⟩)], [(true, ⟨false, 69620606156700919⟩), (true, ⟨false, 69588895611050523⟩), (true, ⟨false, 69582193739484512⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p49_30 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_9 specTight_bn_p49 5
      { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_30 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_31 : SlimCountTree1011 := .split 2 t_bn_p49_29 t_bn_p49_30

private theorem ok_bn_p49_31 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_9 specTight_bn_p49 5
      { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_31 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_29 ok_bn_p49_30

private def t_bn_p49_32 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 78610854368677159⟩), (true, ⟨false, 36726460493713613⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 72473159677052441⟩), (true, ⟨false, 28654728032066484⟩)], [(false, ⟨false, 72243140280340605⟩), (false, ⟨false, 72204455157338574⟩), (false, ⟨false, 72197928974275229⟩)], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 78610854368677159⟩), (true, ⟨false, 36726460493713613⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 72473159677052441⟩), (true, ⟨false, 28654728032066484⟩)], [(false, ⟨false, 72243140280340605⟩), (false, ⟨false, 72204455157338574⟩), (false, ⟨false, 72197928974275229⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_bn_p49_32 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_10 specTight_bn_p49 5
      { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_32 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_33 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29439448303267230⟩), (true, ⟨false, 42609536166025778⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 24662531175313834⟩), (true, ⟨false, 76001435574107536⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24662531175313834⟩), (true, ⟨false, 76001435574107536⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28600582394593060⟩), (true, ⟨false, 41388977563807410⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24266687837311422⟩), (true, ⟨false, 75144545433908375⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 14744583961029278⟩), (true, ⟨false, 67972398612450489⟩)], [(true, ⟨false, 67947608461218833⟩), (true, ⟨false, 67942235799780982⟩), (true, ⟨false, 67941073726498748⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10317979312594302⟩), (true, ⟨false, 64633468391742205⟩)], [(true, ⟨false, 64129222995388352⟩), (true, ⟨false, 64003675570933889⟩), (true, ⟨false, 63972209270363388⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 15662067833067465⟩), (true, ⟨false, 68989782782795896⟩)], [(true, ⟨false, 68831621215918111⟩), (true, ⟨false, 68797910804174608⟩), (true, ⟨false, 68790711563142112⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 14411311733887501⟩), (true, ⟨false, 67145802690531344⟩)], [(true, ⟨false, 67106655388304930⟩), (true, ⟨false, 67098078179582215⟩), (true, ⟨false, 67096200390079588⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10012882567235320⟩), (true, ⟨false, 63805714619197817⟩)], [(true, ⟨false, 63289235776409798⟩), (true, ⟨false, 63158983260435033⟩), (true, ⟨false, 63125909611697654⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 15324496362911345⟩), (true, ⟨false, 68162203160366935⟩)], [(true, ⟨false, 67991700354739369⟩), (true, ⟨false, 67954964510282554⟩), (true, ⟨false, 67947033037054623⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29439448303267230⟩), (true, ⟨false, 42609536166025778⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24662531175313834⟩), (true, ⟨false, 76001435574107536⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28600582394593060⟩), (true, ⟨false, 41388977563807410⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24266687837311422⟩), (true, ⟨false, 75144545433908375⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 15662067833067465⟩), (true, ⟨false, 68989782782795896⟩)], [(true, ⟨false, 68831621215918111⟩), (true, ⟨false, 68797910804174608⟩), (true, ⟨false, 68790711563142112⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 15324496362911345⟩), (true, ⟨false, 68162203160366935⟩)], [(true, ⟨false, 67991700354739369⟩), (true, ⟨false, 67954964510282554⟩), (true, ⟨false, 67947033037054623⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p49_33 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_10 specTight_bn_p49 5
      { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_34 : SlimCountTree1011 := .split 2 t_bn_p49_32 t_bn_p49_33

private theorem ok_bn_p49_34 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_10 specTight_bn_p49 5
      { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_34 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_32 ok_bn_p49_33

private def t_bn_p49_35 : SlimCountTree1011 := .split 0 t_bn_p49_31 t_bn_p49_34

private theorem ok_bn_p49_35 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_35 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p49_9_eq pc_bn_p49_10_eq ok_bn_p49_31 ok_bn_p49_34

private def t_bn_p49_36 : SlimCountTree1011 := .split 1 t_bn_p49_28 t_bn_p49_35

private theorem ok_bn_p49_36 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_36 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1046212, 8000000⟩, lamU := ⟨1307765, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_28 ok_bn_p49_35

private def t_bn_p49_37 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 93109499107213670⟩), (true, ⟨false, 56214018018829075⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 87554979280567778⟩), (true, ⟨false, 47824515717546260⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 93109499107213670⟩), (true, ⟨false, 56214018018829075⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 87554979280567778⟩), (true, ⟨false, 47824515717546260⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76180653607933677⟩), (true, ⟨false, 109802642380337527⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69983519177616267⟩), (true, ⟨false, 106797583815522445⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76180653607933677⟩), (true, ⟨false, 109802642380337527⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69983519177616267⟩), (true, ⟨false, 106797583815522445⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 90261589794334985⟩), (true, ⟨false, 53420429777561399⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84597128784556966⟩), (true, ⟨false, 44978833644711552⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 90261589794334985⟩), (true, ⟨false, 53420429777561399⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84597128784556966⟩), (true, ⟨false, 44978833644711552⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74817355702134732⟩), (true, ⟨false, 107893837590005291⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68713500839767018⟩), (true, ⟨false, 104933699053585448⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 76501860652186817⟩), (true, ⟨false, 109411652533848005⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p49_37 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1046212, 8000000⟩, lamU := ⟨1307765, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_38 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 46476779414085501⟩), (true, ⟨false, 1684715606⟩)], [(false, ⟨false, 46476777729370295⟩), (true, ⟨false, 400⟩), (false, ⟨false, 46476777729369895⟩), (true, ⟨false, 0⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 33311516230978487⟩), (true, ⟨false, 16690348554772013⟩)], [(false, ⟨false, 32369534372527144⟩), (true, ⟨false, 15901444417449347⟩), (false, ⟨false, 31762282276741629⟩), (true, ⟨false, 15439490328617371⟩), (false, ⟨false, 31362493748864348⟩), (true, ⟨false, 15135782631975442⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 32154392677625677⟩), (true, ⟨false, 15953602944147522⟩)], [(false, ⟨false, 30987980154862650⟩), (true, ⟨false, 15094866791227547⟩), (false, ⟨false, 30987979876768234⟩), (true, ⟨false, 15094866586488893⟩), (false, ⟨false, 30987979876768169⟩), (true, ⟨false, 15094866586488846⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 75465304486890971⟩), (true, ⟨false, 31597961646438242⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_bn_p49_38 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_9 specTight_bn_p49 5
      { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_38 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_39 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30953345306935693⟩), (true, ⟨false, 44892651960722919⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25321524521241888⟩), (true, ⟨false, 77569800470910974⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30223223717531766⟩), (true, ⟨false, 43776946040569973⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25014248711294237⟩), (true, ⟨false, 76809861422430250⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 19269355845988633⟩), (true, ⟨false, 34921813998114365⟩)], [(false, ⟨false, 18278919345053643⟩), (true, ⟨false, 33986391113537177⟩), (false, ⟨false, 17629348717075377⟩), (true, ⟨false, 33440872557595882⟩), (false, ⟨false, 17195182867474493⟩), (true, ⟨false, 33082411645284725⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 16203835862267077⟩), (true, ⟨false, 70505545724948911⟩)], [(true, ⟨false, 70358811112498801⟩), (true, ⟨false, 70328101234944619⟩), (true, ⟨false, 70321667177734796⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18291924305310319⟩), (true, ⟨false, 33666223004728166⟩)], [(false, ⟨false, 17113574759137101⟩), (true, ⟨false, 32723894786277910⟩), (false, ⟨false, 17113574478196676⟩), (true, ⟨false, 32723894561609355⟩), (false, ⟨false, 17113574478196611⟩), (true, ⟨false, 32723894561609303⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 15955286488936151⟩), (true, ⟨false, 69770835197702430⟩)], [(true, ⟨false, 69620606156700919⟩), (true, ⟨false, 69588895611050523⟩), (true, ⟨false, 69582193739484512⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 63206917371509981⟩), (true, ⟨false, 103200359672510243⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62657079107665058⟩), (true, ⟨false, 102328136578453402⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 19269355845988633⟩), (true, ⟨false, 34921813998114365⟩)], [(false, ⟨false, 18278919345053643⟩), (true, ⟨false, 33986391113537177⟩), (false, ⟨false, 17629348717075377⟩), (true, ⟨false, 33440872557595882⟩), (false, ⟨false, 17195182867474493⟩), (true, ⟨false, 33082411645284725⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 16203835862267077⟩), (true, ⟨false, 70505545724948911⟩)], [(true, ⟨false, 70358811112498801⟩), (true, ⟨false, 70328101234944619⟩), (true, ⟨false, 70321667177734796⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18291924305310319⟩), (true, ⟨false, 33666223004728166⟩)], [(false, ⟨false, 17113574759137101⟩), (true, ⟨false, 32723894786277910⟩), (false, ⟨false, 17113574478196676⟩), (true, ⟨false, 32723894561609355⟩), (false, ⟨false, 17113574478196611⟩), (true, ⟨false, 32723894561609303⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 15955286488936151⟩), (true, ⟨false, 69770835197702430⟩)], [(true, ⟨false, 69620606156700919⟩), (true, ⟨false, 69588895611050523⟩), (true, ⟨false, 69582193739484512⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p49_39 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_9 specTight_bn_p49 5
      { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_40 : SlimCountTree1011 := .split 2 t_bn_p49_38 t_bn_p49_39

private theorem ok_bn_p49_40 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_9 specTight_bn_p49 5
      { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_40 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_38 ok_bn_p49_39

private def t_bn_p49_41 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 78610854368677159⟩), (true, ⟨false, 36726460493713613⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 72060184862596284⟩), (true, ⟨false, 28263942335131179⟩)], [(false, ⟨false, 71826943188309275⟩), (false, ⟨false, 71787273057958447⟩), (false, ⟨false, 71780508616432851⟩)], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70524666002810956⟩), (true, ⟨false, 26741608795800505⟩)], [(false, ⟨false, 70149936306149965⟩), (false, ⟨false, 70084349054119042⟩), (false, ⟨false, 70072826965882825⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 72473159677052441⟩), (true, ⟨false, 28654728032066484⟩)], [(false, ⟨false, 72243140280340605⟩), (false, ⟨false, 72204455157338574⟩), (false, ⟨false, 72197928974275229⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_bn_p49_41 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_10 specTight_bn_p49 5
      { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_41 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_42 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29439448303267230⟩), (true, ⟨false, 42609536166025778⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24662531175313834⟩), (true, ⟨false, 76001435574107536⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28600582394593060⟩), (true, ⟨false, 41388977563807410⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24266687837311422⟩), (true, ⟨false, 75144545433908375⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 15662067833067465⟩), (true, ⟨false, 68989782782795896⟩)], [(true, ⟨false, 68831621215918111⟩), (true, ⟨false, 68797910804174608⟩), (true, ⟨false, 68790711563142112⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 15324496362911345⟩), (true, ⟨false, 68162203160366935⟩)], [(true, ⟨false, 67991700354739369⟩), (true, ⟨false, 67954964510282554⟩), (true, ⟨false, 67947033037054623⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 62063926858646946⟩), (true, ⟨false, 101412573733499125⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 28600582394593060⟩), (true, ⟨false, 41388977563807410⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24266687837311422⟩), (true, ⟨false, 75144545433908375⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 15662067833067465⟩), (true, ⟨false, 68989782782795896⟩)], [(true, ⟨false, 68831621215918111⟩), (true, ⟨false, 68797910804174608⟩), (true, ⟨false, 68790711563142112⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 15324496362911345⟩), (true, ⟨false, 68162203160366935⟩)], [(true, ⟨false, 67991700354739369⟩), (true, ⟨false, 67954964510282554⟩), (true, ⟨false, 67947033037054623⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p49_42 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_10 specTight_bn_p49 5
      { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_43 : SlimCountTree1011 := .split 2 t_bn_p49_41 t_bn_p49_42

private theorem ok_bn_p49_43 :
    checkSlimSubtree1011Fast sqN_bn_p49 pc_bn_p49_10 specTight_bn_p49 5
      { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_43 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_41 ok_bn_p49_42

private def t_bn_p49_44 : SlimCountTree1011 := .split 0 t_bn_p49_40 t_bn_p49_43

private theorem ok_bn_p49_44 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_44 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p49_9_eq pc_bn_p49_10_eq ok_bn_p49_40 ok_bn_p49_43

private def t_bn_p49_45 : SlimCountTree1011 := .split 1 t_bn_p49_37 t_bn_p49_44

private theorem ok_bn_p49_45 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_45 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1046212, 8000000⟩, lamU := ⟨1307765, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_37 ok_bn_p49_44

private def t_bn_p49_46 : SlimCountTree1011 := .split 3 t_bn_p49_36 t_bn_p49_45

private theorem ok_bn_p49_46 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_46 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_36 ok_bn_p49_45

private def t_bn_p49_47 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 56575515618802417⟩), (true, ⟨false, 8725407264624944⟩)], [(false, ⟨false, 53989078172173546⟩), (false, ⟨false, 53075475717242127⟩), (false, ⟨false, 52736482647004584⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 56575515618802417⟩), (true, ⟨false, 8725407264624944⟩)], [(false, ⟨false, 53989078172173546⟩), (false, ⟨false, 53075475717242127⟩), (false, ⟨false, 52736482647004584⟩)], .emptyVarId⟩, [], [], 0, false⟩)))

private theorem ok_bn_p49_47 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_47 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_48 : SlimCountTree1011 :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 8453530203891924⟩), (true, ⟨false, 64722468185260627⟩)], [(true, ⟨false, 63667142716040118⟩), (true, ⟨false, 63384291021584376⟩), (true, ⟨false, 63307389775443690⟩)], (.ownSingle 10)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10328626677912447⟩), (true, ⟨false, 66893563551187971⟩)], [(true, ⟨false, 65558744354348175⟩), (true, ⟨false, 65214807473431458⟩), (true, ⟨false, 65124661396889865⟩)], (.ownSingle 10)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 7979903708289299⟩), (true, ⟨false, 63179399350922741⟩)], [(true, ⟨false, 62119454482116567⟩), (true, ⟨false, 61828483226979428⟩), (true, ⟨false, 61747405159190992⟩)], (.ownSingle 10)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9837198513502343⟩), (true, ⟨false, 65350050890393583⟩)], [(true, ⟨false, 64019526484917599⟩), (true, ⟨false, 63668966412642868⟩), (true, ⟨false, 63574955301711222⟩)], (.ownSingle 10)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p49_48 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_48 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_49 : SlimCountTree1011 :=
  (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10328626677912447⟩), (true, ⟨false, 66893563551187971⟩)], [(true, ⟨false, 65558744354348175⟩), (true, ⟨false, 65214807473431458⟩), (true, ⟨false, 65124661396889865⟩)], (.ownSingle 9)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10328626677912447⟩), (true, ⟨false, 66893563551187971⟩)], [(true, ⟨false, 65558744354348175⟩), (true, ⟨false, 65214807473431458⟩), (true, ⟨false, 65124661396889865⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9837198513502343⟩), (true, ⟨false, 65350050890393583⟩)], [(true, ⟨false, 64019526484917599⟩), (true, ⟨false, 63668966412642868⟩), (true, ⟨false, 63574955301711222⟩)], (.ownSingle 8)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9837198513502343⟩), (true, ⟨false, 65350050890393583⟩)], [(true, ⟨false, 64019526484917599⟩), (true, ⟨false, 63668966412642868⟩), (true, ⟨false, 63574955301711222⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p49_49 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_50 : SlimCountTree1011 := .split 3 t_bn_p49_48 t_bn_p49_49

private theorem ok_bn_p49_50 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_50 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_48 ok_bn_p49_49

private def t_bn_p49_51 : SlimCountTree1011 := .split 2 t_bn_p49_47 t_bn_p49_50

private theorem ok_bn_p49_51 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_51 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_47 ok_bn_p49_50

private def t_bn_p49_52 : SlimCountTree1011 := .split 1 t_bn_p49_46 t_bn_p49_51

private theorem ok_bn_p49_52 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_52 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_46 ok_bn_p49_51

private def t_bn_p49_53 : SlimCountTree1011 := .split 3 t_bn_p49_25 t_bn_p49_52

private theorem ok_bn_p49_53 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_53 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_25 ok_bn_p49_52

private def t_bn_p49_54 : SlimCountTree1011 := .split 1 t_bn_p49_6 t_bn_p49_53

private theorem ok_bn_p49_54 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨261553, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_54 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨261553, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_6 ok_bn_p49_53

private def t_bn_p49_55 : SlimCountTree1011 :=
  (.split 3 (.split 1 .leafRhoVariance (.split 3 (.split 1 .leafRhoVariance (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 100848605705875444⟩), (true, ⟨false, 68564666062515972⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100848605705875444⟩), (true, ⟨false, 68564666062515972⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 87572779353420820⟩), (true, ⟨false, 115450219406959149⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 97896740476399376⟩), (true, ⟨false, 65493327573526358⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 97896740476399376⟩), (true, ⟨false, 65493327573526358⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 85186115445310281⟩), (true, ⟨false, 113005148053100651⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p49_55 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨261553, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_55 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_56 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 94626897090186004⟩), (true, ⟨false, 57888430317651416⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76180653607933677⟩), (true, ⟨false, 109802642380337527⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69983519177616267⟩), (true, ⟨false, 106797583815522445⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 77878429797598149⟩), (true, ⟨false, 111326888120883533⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 91773013527484406⟩), (true, ⟨false, 55095347784161037⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 51881913932139092⟩), (true, ⟨false, 63152798988676256⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45890791064982378⟩), (true, ⟨false, 90825041854524934⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 76501860652186817⟩), (true, ⟨false, 109411652533848005⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p49_56 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1046212, 8000000⟩, lamU := ⟨1307765, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_57 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 46231548372767528⟩), (true, ⟨false, 1688369834⟩)], [(false, ⟨false, 46231546684398095⟩), (true, ⟨false, 401⟩), (false, ⟨false, 46231546684397694⟩), (true, ⟨false, 0⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 35835264314884271⟩), (true, ⟨false, 18674376507428295⟩)], [(false, ⟨false, 35153266846735686⟩), (false, ⟨false, 34885384897388257⟩), (false, ⟨false, 34777728996520181⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 83269375788112150⟩), (true, ⟨false, 41334443167090511⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63921339167166417⟩), (true, ⟨false, 103703844118035387⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 19269355845988633⟩), (true, ⟨false, 34921813998114365⟩)], [(false, ⟨false, 18278919345053643⟩), (true, ⟨false, 33986391113537177⟩), (false, ⟨false, 17629348717075377⟩), (true, ⟨false, 33440872557595882⟩), (false, ⟨false, 17195182867474493⟩), (true, ⟨false, 33082411645284725⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 16203835862267077⟩), (true, ⟨false, 70505545724948911⟩)], [(true, ⟨false, 70358811112498801⟩), (true, ⟨false, 70328101234944619⟩), (true, ⟨false, 70321667177734796⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18291924305310319⟩), (true, ⟨false, 33666223004728166⟩)], [(false, ⟨false, 17113574759137101⟩), (true, ⟨false, 32723894786277910⟩), (false, ⟨false, 17113574478196676⟩), (true, ⟨false, 32723894561609355⟩), (false, ⟨false, 17113574478196611⟩), (true, ⟨false, 32723894561609303⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 15955286488936151⟩), (true, ⟨false, 69770835197702430⟩)], [(true, ⟨false, 69620606156700919⟩), (true, ⟨false, 69588895611050523⟩), (true, ⟨false, 69582193739484512⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63921339167166417⟩), (true, ⟨false, 103703844118035387⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 20622162116769849⟩), (true, ⟨false, 35820470244266478⟩)], [(false, ⟨false, 19995088077195889⟩), (true, ⟨false, 35596821251561439⟩), (false, ⟨false, 19724131304754948⟩), (true, ⟨false, 35440484131864167⟩), (false, ⟨false, 19587324367496464⟩), (true, ⟨false, 35348759569612615⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17280292660104655⟩), (true, ⟨false, 71363325809429816⟩)], [(true, ⟨false, 71305814337587324⟩), (true, ⟨false, 71294048247453709⟩), (true, ⟨false, 71291639091151664⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 2 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47117376638412519⟩), (true, ⟨false, 1675169964⟩)], [(false, ⟨false, 47117374963242953⟩), (true, ⟨false, 398⟩), (false, ⟨false, 47117374963242555⟩), (true, ⟨false, 0⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 32548801640634431⟩), (true, ⟨false, 15460393297220567⟩)], [(false, ⟨false, 31411583579962348⟩), (true, ⟨false, 14599005794045432⟩), (false, ⟨false, 31411583308828434⟩), (true, ⟨false, 14599005588674647⟩), (false, ⟨false, 31411583308828371⟩), (true, ⟨false, 14599005588674600⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 80176024490208656⟩), (true, ⟨false, 38440961979240087⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 62740820318784576⟩), (true, ⟨false, 101884371494209375⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 17276758695105349⟩), (true, ⟨false, 32418022911155282⟩)], [(false, ⟨false, 17276757166400085⟩), (true, ⟨false, 32418021382450018⟩), (false, ⟨false, 17276757166399722⟩), (true, ⟨false, 32418021382449655⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 15662067833067465⟩), (true, ⟨false, 68989782782795896⟩)], [(true, ⟨false, 68831621215918111⟩), (true, ⟨false, 68797910804174608⟩), (true, ⟨false, 68790711563142112⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 17443071623122865⟩), (true, ⟨false, 32117813825784959⟩)], [(false, ⟨false, 17443070092422392⟩), (true, ⟨false, 32117812295084486⟩), (false, ⟨false, 17443070092422029⟩), (true, ⟨false, 32117812295084123⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 15324496362911345⟩), (true, ⟨false, 68162203160366935⟩)], [(true, ⟨false, 67991700354739369⟩), (true, ⟨false, 67954964510282554⟩), (true, ⟨false, 67947033037054623⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 62740820318784576⟩), (true, ⟨false, 101884371494209375⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56894472872024094⟩), (true, ⟨false, 98736835479240192⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p49_57 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_57 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_58 : SlimCountTree1011 := .split 1 t_bn_p49_56 t_bn_p49_57

private theorem ok_bn_p49_58 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_58 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1046212, 8000000⟩, lamU := ⟨1307765, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_56 ok_bn_p49_57

private def t_bn_p49_59 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[(false, ⟨false, 145020179755229943⟩), (true, ⟨false, 145020179755229943⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 83269375788112150⟩), (true, ⟨false, 41334443167090511⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65663303821549563⟩), (true, ⟨false, 105248260755887194⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 80176024490208656⟩), (true, ⟨false, 38440961979240087⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64468543922423112⟩), (true, ⟨false, 103422968219162341⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p49_59 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_59 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_60 : SlimCountTree1011 := .split 3 t_bn_p49_58 t_bn_p49_59

private theorem ok_bn_p49_60 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_60 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_58 ok_bn_p49_59

private def t_bn_p49_61 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 68529467020712809⟩), (true, ⟨false, 22506163741204143⟩)], [(false, ⟨false, 67216179897969087⟩), (false, ⟨false, 66941753297296718⟩), (false, ⟨false, 66883509719989380⟩)], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 56575515618802417⟩), (true, ⟨false, 8725407264624944⟩)], [(false, ⟨false, 53989078172173546⟩), (false, ⟨false, 53075475717242127⟩), (false, ⟨false, 52736482647004584⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 72537131159998311⟩), (true, ⟨false, 26340748814567556⟩)], [(false, ⟨false, 71550959665392212⟩), (false, ⟨false, 71361945810976247⟩), (false, ⟨false, 71325343740474070⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56575515618802417⟩), (true, ⟨false, 8725407264624944⟩)], [(false, ⟨false, 53989078172173546⟩), (false, ⟨false, 53075475717242127⟩), (false, ⟨false, 52736482647004584⟩)], .emptyVarId⟩, [], [], 0, false⟩)))

private theorem ok_bn_p49_61 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_61 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_62 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10328626677912447⟩), (true, ⟨false, 66893563551187971⟩)], [(true, ⟨false, 65558744354348175⟩), (true, ⟨false, 65214807473431458⟩), (true, ⟨false, 65124661396889865⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10328626677912447⟩), (true, ⟨false, 66893563551187971⟩)], [(true, ⟨false, 65558744354348175⟩), (true, ⟨false, 65214807473431458⟩), (true, ⟨false, 65124661396889865⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9837198513502343⟩), (true, ⟨false, 65350050890393583⟩)], [(true, ⟨false, 64019526484917599⟩), (true, ⟨false, 63668966412642868⟩), (true, ⟨false, 63574955301711222⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9837198513502343⟩), (true, ⟨false, 65350050890393583⟩)], [(true, ⟨false, 64019526484917599⟩), (true, ⟨false, 63668966412642868⟩), (true, ⟨false, 63574955301711222⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10328626677912447⟩), (true, ⟨false, 66893563551187971⟩)], [(true, ⟨false, 65558744354348175⟩), (true, ⟨false, 65214807473431458⟩), (true, ⟨false, 65124661396889865⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10328626677912447⟩), (true, ⟨false, 66893563551187971⟩)], [(true, ⟨false, 65558744354348175⟩), (true, ⟨false, 65214807473431458⟩), (true, ⟨false, 65124661396889865⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9837198513502343⟩), (true, ⟨false, 65350050890393583⟩)], [(true, ⟨false, 64019526484917599⟩), (true, ⟨false, 63668966412642868⟩), (true, ⟨false, 63574955301711222⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 52937572820696715⟩), (true, ⟨false, 97046963609321337⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p49_62 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_62 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_63 : SlimCountTree1011 := .split 2 t_bn_p49_61 t_bn_p49_62

private theorem ok_bn_p49_63 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_63 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_61 ok_bn_p49_62

private def t_bn_p49_64 : SlimCountTree1011 := .split 1 t_bn_p49_60 t_bn_p49_63

private theorem ok_bn_p49_64 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_64 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_60 ok_bn_p49_63

private def t_bn_p49_65 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 148161218060708215⟩), (true, ⟨false, 148161218060708215⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 148161218060708215⟩), (true, ⟨false, 148161218060708215⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 73676130446517370⟩), (true, ⟨false, 27347174265663827⟩)], [(false, ⟨false, 72540998850503478⟩), (false, ⟨false, 72327091209366238⟩), (false, ⟨false, 72286308303349781⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 72537131159998311⟩), (true, ⟨false, 26340748814567556⟩)], [(false, ⟨false, 71550959665392212⟩), (false, ⟨false, 71361945810976247⟩), (false, ⟨false, 71325343740474070⟩)], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56575515618802417⟩), (true, ⟨false, 8725407264624944⟩)], [(false, ⟨false, 53989078172173546⟩), (false, ⟨false, 53075475717242127⟩), (false, ⟨false, 52736482647004584⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55550851993644108⟩), (true, ⟨false, 99960098703528716⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 53964724580252974⟩), (true, ⟨false, 98784761359254698⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52937572820696715⟩), (true, ⟨false, 97046963609321337⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))))

private theorem ok_bn_p49_65 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_65 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_66 : SlimCountTree1011 := .split 3 t_bn_p49_64 t_bn_p49_65

private theorem ok_bn_p49_66 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_66 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_64 ok_bn_p49_65

private def t_bn_p49_67 : SlimCountTree1011 := .split 1 t_bn_p49_55 t_bn_p49_66

private theorem ok_bn_p49_67 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨261553, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_67 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨261553, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_55 ok_bn_p49_66

private def t_bn_p49_68 : SlimCountTree1011 := .split 3 t_bn_p49_54 t_bn_p49_67

private theorem ok_bn_p49_68 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨261553, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_68 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨261553, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨261553, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_54 ok_bn_p49_67

private def t_bn_p49_69 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p49_69 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 1000000⟩, lamU := ⟨523106, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_69 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_70 : SlimCountTree1011 := .split 1 t_bn_p49_68 t_bn_p49_69

private theorem ok_bn_p49_70 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 5
      specTight_bn_p49.rootBoxShift t_bn_p49_70 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨261553, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 1000000⟩, lamU := ⟨523106, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_68 ok_bn_p49_69

private def t_bn_p49_71 : SlimCountTree1011 :=
  (.split 3 (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 141919230312367935⟩), (true, ⟨false, 141919230312367935⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 141919230312367935⟩), (true, ⟨false, 141919230312367935⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))

private theorem ok_bn_p49_71 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨261553, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_71 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_72 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[(false, ⟨false, 145020179755229943⟩), (true, ⟨false, 145020179755229943⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 83269375788112150⟩), (true, ⟨false, 41334443167090511⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65663303821549563⟩), (true, ⟨false, 105248260755887194⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65663303821549563⟩), (true, ⟨false, 105248260755887194⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 64468543922423112⟩), (true, ⟨false, 103422968219162341⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64468543922423112⟩), (true, ⟨false, 103422968219162341⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p49_72 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_72 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_73 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 94626897090186004⟩), (true, ⟨false, 57888430317651416⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 77878429797598149⟩), (true, ⟨false, 111326888120883533⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77878429797598149⟩), (true, ⟨false, 111326888120883533⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 91773013527484406⟩), (true, ⟨false, 55095347784161037⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 76501860652186817⟩), (true, ⟨false, 109411652533848005⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76501860652186817⟩), (true, ⟨false, 109411652533848005⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p49_73 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1046212, 8000000⟩, lamU := ⟨1307765, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_73 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_74 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 83269375788112150⟩), (true, ⟨false, 41334443167090511⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83269375788112150⟩), (true, ⟨false, 41334443167090511⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65663303821549563⟩), (true, ⟨false, 105248260755887194⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63921339167166417⟩), (true, ⟨false, 103703844118035387⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 19269355845988633⟩), (true, ⟨false, 34921813998114365⟩)], [(false, ⟨false, 18278919345053643⟩), (true, ⟨false, 33986391113537177⟩), (false, ⟨false, 17629348717075377⟩), (true, ⟨false, 33440872557595882⟩), (false, ⟨false, 17195182867474493⟩), (true, ⟨false, 33082411645284725⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 16203835862267077⟩), (true, ⟨false, 70505545724948911⟩)], [(true, ⟨false, 70358811112498801⟩), (true, ⟨false, 70328101234944619⟩), (true, ⟨false, 70321667177734796⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 16203835862267077⟩), (true, ⟨false, 70505545724948911⟩)], [(true, ⟨false, 70358811112498801⟩), (true, ⟨false, 70328101234944619⟩), (true, ⟨false, 70321667177734796⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18291924305310319⟩), (true, ⟨false, 33666223004728166⟩)], [(false, ⟨false, 17113574759137101⟩), (true, ⟨false, 32723894786277910⟩), (false, ⟨false, 17113574478196676⟩), (true, ⟨false, 32723894561609355⟩), (false, ⟨false, 17113574478196611⟩), (true, ⟨false, 32723894561609303⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 15955286488936151⟩), (true, ⟨false, 69770835197702430⟩)], [(true, ⟨false, 69620606156700919⟩), (true, ⟨false, 69588895611050523⟩), (true, ⟨false, 69582193739484512⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 15955286488936151⟩), (true, ⟨false, 69770835197702430⟩)], [(true, ⟨false, 69620606156700919⟩), (true, ⟨false, 69588895611050523⟩), (true, ⟨false, 69582193739484512⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 80176024490208656⟩), (true, ⟨false, 38440961979240087⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80176024490208656⟩), (true, ⟨false, 38440961979240087⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 64468543922423112⟩), (true, ⟨false, 103422968219162341⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 62740820318784576⟩), (true, ⟨false, 101884371494209375⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 15662067833067465⟩), (true, ⟨false, 68989782782795896⟩)], [(true, ⟨false, 68831621215918111⟩), (true, ⟨false, 68797910804174608⟩), (true, ⟨false, 68790711563142112⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 15662067833067465⟩), (true, ⟨false, 68989782782795896⟩)], [(true, ⟨false, 68831621215918111⟩), (true, ⟨false, 68797910804174608⟩), (true, ⟨false, 68790711563142112⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 15324496362911345⟩), (true, ⟨false, 68162203160366935⟩)], [(true, ⟨false, 67991700354739369⟩), (true, ⟨false, 67954964510282554⟩), (true, ⟨false, 67947033037054623⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 15324496362911345⟩), (true, ⟨false, 68162203160366935⟩)], [(true, ⟨false, 67991700354739369⟩), (true, ⟨false, 67954964510282554⟩), (true, ⟨false, 67947033037054623⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))))

private theorem ok_bn_p49_74 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_74 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_75 : SlimCountTree1011 := .split 1 t_bn_p49_73 t_bn_p49_74

private theorem ok_bn_p49_75 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_75 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1046212, 8000000⟩, lamU := ⟨1307765, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨1307765, 8000000⟩, lamU := ⟨1569318, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_73 ok_bn_p49_74

private def t_bn_p49_76 : SlimCountTree1011 := .split 3 t_bn_p49_72 t_bn_p49_75

private theorem ok_bn_p49_76 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_76 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_72 ok_bn_p49_75

private def t_bn_p49_77 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 71614575535917458⟩), (true, ⟨false, 25491660554446834⟩)], [(false, ⟨false, 70615756088816502⟩), (false, ⟨false, 70419473493450973⟩), (false, ⟨false, 70380488655027321⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71614575535917458⟩), (true, ⟨false, 25491660554446834⟩)], [(false, ⟨false, 70615756088816502⟩), (false, ⟨false, 70419473493450973⟩), (false, ⟨false, 70380488655027321⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68529467020712809⟩), (true, ⟨false, 22506163741204143⟩)], [(false, ⟨false, 67216179897969087⟩), (false, ⟨false, 66941753297296718⟩), (false, ⟨false, 66883509719989380⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68529467020712809⟩), (true, ⟨false, 22506163741204143⟩)], [(false, ⟨false, 67216179897969087⟩), (false, ⟨false, 66941753297296718⟩), (false, ⟨false, 66883509719989380⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 56575515618802417⟩), (true, ⟨false, 8725407264624944⟩)], [(false, ⟨false, 53989078172173546⟩), (false, ⟨false, 53075475717242127⟩), (false, ⟨false, 52736482647004584⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 71614575535917458⟩), (true, ⟨false, 25491660554446834⟩)], [(false, ⟨false, 70615756088816502⟩), (false, ⟨false, 70419473493450973⟩), (false, ⟨false, 70380488655027321⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68529467020712809⟩), (true, ⟨false, 22506163741204143⟩)], [(false, ⟨false, 67216179897969087⟩), (false, ⟨false, 66941753297296718⟩), (false, ⟨false, 66883509719989380⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 56575515618802417⟩), (true, ⟨false, 8725407264624944⟩)], [(false, ⟨false, 53989078172173546⟩), (false, ⟨false, 53075475717242127⟩), (false, ⟨false, 52736482647004584⟩)], .emptyVarId⟩, [], [], 0, false⟩)))

private theorem ok_bn_p49_77 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_77 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_78 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 53964724580252974⟩), (true, ⟨false, 98784761359254698⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10328626677912447⟩), (true, ⟨false, 66893563551187971⟩)], [(true, ⟨false, 65558744354348175⟩), (true, ⟨false, 65214807473431458⟩), (true, ⟨false, 65124661396889865⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 52937572820696715⟩), (true, ⟨false, 97046963609321337⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9837198513502343⟩), (true, ⟨false, 65350050890393583⟩)], [(true, ⟨false, 64019526484917599⟩), (true, ⟨false, 63668966412642868⟩), (true, ⟨false, 63574955301711222⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10328626677912447⟩), (true, ⟨false, 66893563551187971⟩)], [(true, ⟨false, 65558744354348175⟩), (true, ⟨false, 65214807473431458⟩), (true, ⟨false, 65124661396889865⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10328626677912447⟩), (true, ⟨false, 66893563551187971⟩)], [(true, ⟨false, 65558744354348175⟩), (true, ⟨false, 65214807473431458⟩), (true, ⟨false, 65124661396889865⟩)], (.ownSingle 10)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9837198513502343⟩), (true, ⟨false, 65350050890393583⟩)], [(true, ⟨false, 64019526484917599⟩), (true, ⟨false, 63668966412642868⟩), (true, ⟨false, 63574955301711222⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9837198513502343⟩), (true, ⟨false, 65350050890393583⟩)], [(true, ⟨false, 64019526484917599⟩), (true, ⟨false, 63668966412642868⟩), (true, ⟨false, 63574955301711222⟩)], (.ownSingle 10)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p49_78 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_78 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_79 : SlimCountTree1011 := .split 2 t_bn_p49_77 t_bn_p49_78

private theorem ok_bn_p49_79 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_79 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_77 ok_bn_p49_78

private def t_bn_p49_80 : SlimCountTree1011 := .split 1 t_bn_p49_76 t_bn_p49_79

private theorem ok_bn_p49_80 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_80 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_76 ok_bn_p49_79

private def t_bn_p49_81 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 94626897090186004⟩), (true, ⟨false, 57888430317651416⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77878429797598149⟩), (true, ⟨false, 111326888120883533⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 91773013527484406⟩), (true, ⟨false, 55095347784161037⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76501860652186817⟩), (true, ⟨false, 109411652533848005⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 83269375788112150⟩), (true, ⟨false, 41334443167090511⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63921339167166417⟩), (true, ⟨false, 103703844118035387⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 57989064713175899⟩), (true, ⟨false, 100512549910218161⟩)], [], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 65663303821549563⟩), (true, ⟨false, 105248260755887194⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 80176024490208656⟩), (true, ⟨false, 38440961979240087⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 62740820318784576⟩), (true, ⟨false, 101884371494209375⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 56161616075562936⟩), (true, ⟨false, 98210472710863633⟩)], [], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 55568545311668800⟩), (true, ⟨false, 97273087260416348⟩)], [], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 64468543922423112⟩), (true, ⟨false, 103422968219162341⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 145020179755229943⟩), (true, ⟨false, 145020179755229943⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 148161216664475950⟩), (true, ⟨false, 148161216664475950⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_bn_p49_81 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_81 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_82 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 72537131159998311⟩), (true, ⟨false, 26340748814567556⟩)], [(false, ⟨false, 71550959665392212⟩), (false, ⟨false, 71361945810976247⟩), (false, ⟨false, 71325343740474070⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56575515618802417⟩), (true, ⟨false, 8725407264624944⟩)], [(false, ⟨false, 53989078172173546⟩), (false, ⟨false, 53075475717242127⟩), (false, ⟨false, 52736482647004584⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 73676130446517370⟩), (true, ⟨false, 27347174265663827⟩)], [(false, ⟨false, 72540998850503478⟩), (false, ⟨false, 72327091209366238⟩), (false, ⟨false, 72286308303349781⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10328626677912447⟩), (true, ⟨false, 66893563551187971⟩)], [(true, ⟨false, 65558744354348175⟩), (true, ⟨false, 65214807473431458⟩), (true, ⟨false, 65124661396889865⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 53964724580252974⟩), (true, ⟨false, 98784761359254698⟩)], [], (.coupled 18 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9837198513502343⟩), (true, ⟨false, 65350050890393583⟩)], [(true, ⟨false, 64019526484917599⟩), (true, ⟨false, 63668966412642868⟩), (true, ⟨false, 63574955301711222⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9837198513502343⟩), (true, ⟨false, 65350050890393583⟩)], [(true, ⟨false, 64019526484917599⟩), (true, ⟨false, 63668966412642868⟩), (true, ⟨false, 63574955301711222⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55550851993644108⟩), (true, ⟨false, 99960098703528716⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 40148815625524158⟩), (true, ⟨false, 89545233078780192⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39301831634750832⟩), (true, ⟨false, 87898406866037123⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p49_82 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_82 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_83 : SlimCountTree1011 := .split 1 t_bn_p49_81 t_bn_p49_82

private theorem ok_bn_p49_83 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_83 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨523106, 4000000⟩, lamU := ⟨784659, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨784659, 4000000⟩, lamU := ⟨1046212, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_81 ok_bn_p49_82

private def t_bn_p49_84 : SlimCountTree1011 := .split 3 t_bn_p49_80 t_bn_p49_83

private theorem ok_bn_p49_84 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_84 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_80 ok_bn_p49_83

private def t_bn_p49_85 : SlimCountTree1011 := .split 1 t_bn_p49_71 t_bn_p49_84

private theorem ok_bn_p49_85 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨261553, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_85 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨261553, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 2000000⟩, lamU := ⟨523106, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_71 ok_bn_p49_84

private def t_bn_p49_86 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 141919230312367935⟩), (true, ⟨false, 141919230312367935⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 148161218060708215⟩), (true, ⟨false, 148161218060708215⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 73676130446517370⟩), (true, ⟨false, 27347174265663827⟩)], [(false, ⟨false, 72540998850503478⟩), (false, ⟨false, 72327091209366238⟩), (false, ⟨false, 72286308303349781⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55550851993644108⟩), (true, ⟨false, 99960098703528716⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41954559059525071⟩), (true, ⟨false, 90971112062654551⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 56573372775510972⟩), (true, ⟨false, 100866610854614011⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p49_86 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨261553, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_86 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_87 : SlimCountTree1011 := .split 3 t_bn_p49_85 t_bn_p49_86

private theorem ok_bn_p49_87 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨261553, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_87 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨261553, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨261553, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_85 ok_bn_p49_86

private def t_bn_p49_88 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p49_88 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 1000000⟩, lamU := ⟨523106, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ } t_bn_p49_88 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_89 : SlimCountTree1011 := .split 1 t_bn_p49_87 t_bn_p49_88

private theorem ok_bn_p49_89 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 6
      specTight_bn_p49.rootBoxShift t_bn_p49_89 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨261553, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨261553, 1000000⟩, lamU := ⟨523106, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨100637, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_87 ok_bn_p49_88

private def t_bn_p49_90 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p49_90 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 7
      specTight_bn_p49.rootBoxShift t_bn_p49_90 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_91 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p49_91 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 8
      specTight_bn_p49.rootBoxShift t_bn_p49_91 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_92 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p49_92 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 9
      specTight_bn_p49.rootBoxShift t_bn_p49_92 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_93 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p49_93 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 10
      specTight_bn_p49.rootBoxShift t_bn_p49_93 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_94 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p49_94 :
    checkSlimSubtree1011Fast sqN_bn_p49 rc0_bn_p49 specTight_bn_p49 11
      specTight_bn_p49.rootBoxShift t_bn_p49_94 = true := by
  prawitz_kernel_rfl

private def roots_bn_p49 : List SlimCountTree1011 :=
  [t_bn_p49_1, t_bn_p49_2, t_bn_p49_3, t_bn_p49_4, t_bn_p49_5, t_bn_p49_70, t_bn_p49_89, t_bn_p49_90, t_bn_p49_91, t_bn_p49_92, t_bn_p49_93, t_bn_p49_94]

private theorem roots_bn_p49_ok :
    checkSlimCountForest1011Fast specTight_bn_p49 roots_bn_p49 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p49_eq rc0_bn_p49_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p49_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p49_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p49_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p49_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p49_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p49_70
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p49_89
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p49_90
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p49_91
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p49_92
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p49_93
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p49_94
    (by decide)))))))))))))

theorem bn_p49_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p49 P H) :
    Real.sqrt (spec_bn_p49.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p49.n H - gaussianCDF (H / Real.sqrt (spec_bn_p49.n : ℝ))) ≤
      spec_bn_p49.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_bn_p49) (checkScalarTightSpec_sound tight_bn_p49_ok hyp) roots_bn_p49_ok

theorem bn_p49_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p49 P H) :
    Real.sqrt (spec_bn_p49.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p49.n H - gaussianCDF (H / Real.sqrt (spec_bn_p49.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_bn_p49) (checkScalarTightSpec_sound tight_bn_p49_ok hyp) (by prawitz_kernel_rfl) roots_bn_p49_ok

end BerryEsseen.Data.Compact10To11.N11

end
