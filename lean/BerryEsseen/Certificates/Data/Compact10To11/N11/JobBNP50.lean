module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_bn_p50 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨50, 100⟩, pU := ⟨51, 100⟩,
    lamMax := ⟨226791, 500000⟩, d0 := ⟨2641, 15625⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨2, 1⟩, rPos := ⟨2, 1⟩,
    outer0 := ⟨543311, 1000000⟩, outer1 := ⟨553311, 1000000⟩,
    hMinus := ⟨1745537, 1000000⟩, hPlus := ⟨1745537, 1000000⟩,
    dCap := ⟨653677, 500000⟩,
    bCharge := ⟨28579, 200000⟩, gCharge := ⟨688933, 100000⟩, hCharge := ⟨1283627, 500000⟩,
    gapA := ⟨79301, 125000⟩, gapB := ⟨615427, 1000000⟩,
    quads := [
    { a := ⟨false, 958897, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 24919, 250000⟩, ⟨false, 81303, 1000000⟩)),
    useAlloc := true }

private def specTight_bn_p50 : FiniteCountSpec :=
  { spec_bn_p50 with rhoLo := ⟨11, 10⟩, thetaHiOpt := (some ⟨73519050, 1000000000⟩) }

private theorem tight_bn_p50_ok :
    checkScalarTightSpec spec_bn_p50 ⟨1000000000, 1000000000⟩ ⟨11, 10⟩
      (some ⟨73519050, 1000000000⟩) [⟨21049504, 1000000000⟩, ⟨19901891, 1000000000⟩, ⟨19834305, 1000000000⟩, ⟨19830316, 1000000000⟩] = true := by
  decide +kernel

private def sqN_bn_p50 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_bn_p50_eq :
    sqN_bn_p50 = sqrtCheckedF (DInterval.ofNat specTight_bn_p50.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p50 : ProbSlabCache :=
  { n := 11, pL := ⟨50, 100⟩, pU := ⟨51, 100⟩,
    massTbl := [(⟨false, 450771676607581⟩, ⟨false, 562949953421312⟩), (⟨false, 5160875726058228⟩, ⟨false, 6192449487634432⟩), (⟨false, 26857618574384620⟩, ⟨false, 30962247438172160⟩), (⟨false, 83861543711854095⟩, ⟨false, 92886742314516480⟩), (⟨false, 174568927726716600⟩, ⟨false, 185773484629032960⟩), (⟨false, 254371866116073090⟩, ⟨false, 260082878480646144⟩), (⟨false, 260082878480646144⟩, ⟨false, 264754391263668306⟩), (⟨false, 185773484629032960⟩, ⟨false, 196829066391356850⟩), (⟨false, 92886742314516480⟩, ⟨false, 102431452917950970⟩), (⟨false, 30962247438172160⟩, ⟨false, 35537442849085045⟩), (⟨false, 6192449487634432⟩, ⟨false, 7397590144095261⟩), (⟨false, 562949953421312⟩, ⟨false, 699957508996026⟩)],
    cumHiTbl := [⟨false, 562949953421312⟩, ⟨false, 6755399441055744⟩, ⟨false, 37717646879227904⟩, ⟨false, 130604389193744384⟩, ⟨false, 316377873822777344⟩, ⟨false, 576460752303423488⟩, ⟨false, 836543630784069632⟩, ⟨false, 1022317115413102592⟩, ⟨false, 1115203857727619072⟩, ⟨false, 1146166105165791232⟩, ⟨false, 1152358554653425664⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 504030628531262⟩, ⟨false, 504030628531264⟩⟩, ⟨⟨false, 6160374348715430⟩, ⟨false, 6160374348715454⟩⟩, ⟨⟨false, 35013440800159940⟩, ⟨false, 35013440800160019⟩⟩, ⟨⟨false, 123321310848520430⟩, ⟨false, 123321310848520674⟩⟩, ⟨⟨false, 303505045694670080⟩, ⟨false, 303505045694670654⟩⟩, ⟨⟨false, 560858380111291754⟩, ⟨false, 560858380111292790⟩⟩, ⟨⟨false, 823410771788855588⟩, ⟨false, 823410771788857086⟩⟩, ⟨⟨false, 1014736829216228918⟩, ⟨false, 1014736829216230746⟩⟩, ⟨⟨false, 1112332444368575933⟩, ⟨false, 1112332444368577926⟩⟩, ⟨⟨false, 1145521525615670343⟩, ⟨false, 1145521525615672391⟩⟩, ⟨⟨false, 1152293439163057287⟩, ⟨false, 1152293439163059346⟩⟩, ⟨⟨false, 1152921504606846158⟩, ⟨false, 1152921504606848219⟩⟩] }

private theorem rc0_bn_p50_eq :
    rc0_bn_p50 = buildProbSlabCache specTight_bn_p50.n
      specTight_bn_p50.rootBoxShift.pL specTight_bn_p50.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p50_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p50_1 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 0
      specTight_bn_p50.rootBoxShift t_bn_p50_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p50_2 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 1
      specTight_bn_p50.rootBoxShift t_bn_p50_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p50_3 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 2
      specTight_bn_p50.rootBoxShift t_bn_p50_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p50_4 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 3
      specTight_bn_p50.rootBoxShift t_bn_p50_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p50_5 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 4
      specTight_bn_p50.rootBoxShift t_bn_p50_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_6 : SlimCountTree1011 :=
  (.split 3 (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 133329977685876879⟩), (true, ⟨false, 133329977685876879⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[(false, ⟨false, 133329977685876879⟩), (true, ⟨false, 133329977685876879⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 133329977685876879⟩), (true, ⟨false, 133329977685876879⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p50_6 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226791, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_7 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[(false, ⟨false, 138544595513023386⟩), (true, ⟨false, 138544595513023386⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92023699989661467⟩), (true, ⟨false, 59003684255154706⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 82281496245100012⟩), (true, ⟨false, 44076123433184456⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82281496245100012⟩), (true, ⟨false, 44076123433184456⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 77636341580917331⟩), (true, ⟨false, 107752163455484963⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 66835837959849136⟩), (true, ⟨false, 102758771162930475⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66835837959849136⟩), (true, ⟨false, 102758771162930475⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 89022839459400065⟩), (true, ⟨false, 56025375688688240⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 79082802984910349⟩), (true, ⟨false, 41001825802453946⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79082802984910349⟩), (true, ⟨false, 41001825802453946⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75956500818941689⟩), (true, ⟨false, 105545581808936631⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65325205071843249⟩), (true, ⟨false, 100623263279332394⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65325205071843249⟩), (true, ⟨false, 100623263279332394⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p50_7 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨453582, 4000000⟩, lamU := ⟨680373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_8 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 71977853346246259⟩), (true, ⟨false, 29728853893825097⟩)], [(false, ⟨false, 71593151509169088⟩), (false, ⟨false, 71533160250447457⟩), (false, ⟨false, 71523769960273259⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 60310956995161210⟩), (true, ⟨false, 15007390262239121⟩)], [(false, ⟨false, 58595574431796717⟩), (false, ⟨false, 58159138655068357⟩), (false, ⟨false, 58045136945432201⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 60310956995161210⟩), (true, ⟨false, 15007390262239121⟩)], [(false, ⟨false, 58595574431796717⟩), (false, ⟨false, 58159138655068357⟩), (false, ⟨false, 58045136945432201⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 68811310443852882⟩), (true, ⟨false, 26565754301085189⟩)], [(false, ⟨false, 68151090156234278⟩), (false, ⟨false, 68041835516585899⟩), (false, ⟨false, 68023629039661583⟩)], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 56702173538676847⟩), (true, ⟨false, 11757300472589027⟩)], [(false, ⟨false, 54644245225940910⟩), (false, ⟨false, 54066468230912120⟩), (false, ⟨false, 53898350512787928⟩)], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p50_8 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_9 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 56453807409825666⟩), (true, ⟨false, 97498331322335962⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1737820696743526⟩), (true, ⟨false, 59165058458148202⟩)], [(false, ⟨false, 334343820738618⟩), (true, ⟨false, 57143225059152405⟩), (false, ⟨false, 79713777⟩), (true, ⟨false, 56790600018255687⟩), (false, ⟨false, 18⟩), (true, ⟨false, 56790599934183326⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56453807409825666⟩), (true, ⟨false, 97498331322335962⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 20844228992247717⟩), (true, ⟨false, 36221813439103349⟩)], [(false, ⟨false, 20100147348205111⟩), (true, ⟨false, 35933866086890286⟩), (false, ⟨false, 19806869451887840⟩), (true, ⟨false, 35771753175552187⟩), (false, ⟨false, 19675566697508934⟩), (true, ⟨false, 35690269298374595⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 15325614906882473⟩), (true, ⟨false, 69019715879457565⟩)], [(true, ⟨false, 68797378720994901⟩), (true, ⟨false, 68754393948513204⟩), (true, ⟨false, 68746063566880531⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 7554474181029426⟩), (true, ⟨false, 63487190392200704⟩)], [(true, ⟨false, 62430326134234829⟩), (true, ⟨false, 62170668841565721⟩), (true, ⟨false, 62105964926838523⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 16530701579849890⟩), (true, ⟨false, 69821513674843111⟩)], [(true, ⟨false, 69338285582919811⟩), (true, ⟨false, 69246176561768294⟩), (true, ⟨false, 69228530657905263⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1737820696743526⟩), (true, ⟨false, 59165058458148202⟩)], [(false, ⟨false, 334343820738618⟩), (true, ⟨false, 57143225059152405⟩), (false, ⟨false, 79713777⟩), (true, ⟨false, 56790600018255687⟩), (false, ⟨false, 18⟩), (true, ⟨false, 56790599934183326⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 55100381666911781⟩), (true, ⟨false, 95431022514992716⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18607644231575114⟩), (true, ⟨false, 33387576768357226⟩)], [(false, ⟨false, 17284526968460436⟩), (true, ⟨false, 32046153284825067⟩), (false, ⟨false, 16975493950372665⟩), (true, ⟨false, 32046152965004786⟩), (false, ⟨false, 16975493876693452⟩), (true, ⟨false, 32046152965004711⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17084925196180046⟩), (true, ⟨false, 69609632344318124⟩)], [(true, ⟨false, 69189969019219176⟩), (true, ⟨false, 69110598258985933⟩), (true, ⟨false, 69095518199303252⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1089011789991953⟩), (true, ⟨false, 57230870855983298⟩)], [(false, ⟨false, 259640642⟩), (true, ⟨false, 55726880209266617⟩), (false, ⟨false, 60⟩), (true, ⟨false, 55726879850687304⟩), (false, ⟨false, 0⟩), (true, ⟨false, 55726879850687220⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p50_9 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_10 : SlimCountTree1011 := .split 2 t_bn_p50_8 t_bn_p50_9

private theorem ok_bn_p50_10 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_10 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_8 ok_bn_p50_9

private def t_bn_p50_11 : SlimCountTree1011 := .split 1 t_bn_p50_7 t_bn_p50_10

private theorem ok_bn_p50_11 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_11 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨453582, 4000000⟩, lamU := ⟨680373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_7 ok_bn_p50_10

private def t_bn_p50_12 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 92023699989661467⟩), (true, ⟨false, 59003684255154706⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 82281496245100012⟩), (true, ⟨false, 44076123433184456⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82281496245100012⟩), (true, ⟨false, 44076123433184456⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 77636341580917331⟩), (true, ⟨false, 107752163455484963⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77636341580917331⟩), (true, ⟨false, 107752163455484963⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38544838242527653⟩), (true, ⟨false, 51612287817945496⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32942895972180957⟩), (true, ⟨false, 81647398519313836⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 37653362370186403⟩), (true, ⟨false, 50349627561465797⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32435671259535637⟩), (true, ⟨false, 80687257845536967⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 66221777935881866⟩), (true, ⟨false, 102358608925169925⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65488712689279770⟩), (true, ⟨false, 101308156664112704⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 89022839459400065⟩), (true, ⟨false, 56025375688688240⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 79082802984910349⟩), (true, ⟨false, 41001825802453946⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79082802984910349⟩), (true, ⟨false, 41001825802453946⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75956500818941689⟩), (true, ⟨false, 105545581808936631⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 36713369478776423⟩), (true, ⟨false, 49046701587437191⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 31884756040296299⟩), (true, ⟨false, 79681871906242745⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 35724421468663109⟩), (true, ⟨false, 47725087981579306⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 31290494995394941⟩), (true, ⟨false, 78631324740758170⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 65325205071843249⟩), (true, ⟨false, 100623263279332394⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p50_12 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨453582, 4000000⟩, lamU := ⟨680373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_12 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_13 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 92023699989661467⟩), (true, ⟨false, 59003684255154706⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92023699989661467⟩), (true, ⟨false, 59003684255154706⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 82281496245100012⟩), (true, ⟨false, 44076123433184456⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 81975536271944965⟩), (true, ⟨false, 43755178425940304⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80390040795280063⟩), (true, ⟨false, 42232423538085026⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 77636341580917331⟩), (true, ⟨false, 107752163455484963⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 66835837959849136⟩), (true, ⟨false, 102758771162930475⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66835837959849136⟩), (true, ⟨false, 102758771162930475⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 89022839459400065⟩), (true, ⟨false, 56025375688688240⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89022839459400065⟩), (true, ⟨false, 56025375688688240⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 79082802984910349⟩), (true, ⟨false, 41001825802453946⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79082802984910349⟩), (true, ⟨false, 41001825802453946⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75956500818941689⟩), (true, ⟨false, 105545581808936631⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65325205071843249⟩), (true, ⟨false, 100623263279332394⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65325205071843249⟩), (true, ⟨false, 100623263279332394⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p50_13 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨453582, 4000000⟩, lamU := ⟨680373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_14 : SlimCountTree1011 := .split 3 t_bn_p50_12 t_bn_p50_13

private theorem ok_bn_p50_14 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨453582, 4000000⟩, lamU := ⟨680373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_14 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨453582, 4000000⟩, lamU := ⟨680373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨453582, 4000000⟩, lamU := ⟨680373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_12 ok_bn_p50_13

private def t_bn_p50_15 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 71977853346246259⟩), (true, ⟨false, 29728853893825097⟩)], [(false, ⟨false, 71593151509169088⟩), (false, ⟨false, 71533160250447457⟩), (false, ⟨false, 71523769960273259⟩)], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71977853346246259⟩), (true, ⟨false, 29728853893825097⟩)], [(false, ⟨false, 71593151509169088⟩), (false, ⟨false, 71533160250447457⟩), (false, ⟨false, 71523769960273259⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 60310956995161210⟩), (true, ⟨false, 15007390262239121⟩)], [(false, ⟨false, 58595574431796717⟩), (false, ⟨false, 58159138655068357⟩), (false, ⟨false, 58045136945432201⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68811310443852882⟩), (true, ⟨false, 26565754301085189⟩)], [(false, ⟨false, 68151090156234278⟩), (false, ⟨false, 68041835516585899⟩), (false, ⟨false, 68023629039661583⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68811310443852882⟩), (true, ⟨false, 26565754301085189⟩)], [(false, ⟨false, 68151090156234278⟩), (false, ⟨false, 68041835516585899⟩), (false, ⟨false, 68023629039661583⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 56702173538676847⟩), (true, ⟨false, 11757300472589027⟩)], [(false, ⟨false, 54644245225940910⟩), (false, ⟨false, 54066468230912120⟩), (false, ⟨false, 53898350512787928⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 71977853346246259⟩), (true, ⟨false, 29728853893825097⟩)], [(false, ⟨false, 71593151509169088⟩), (false, ⟨false, 71533160250447457⟩), (false, ⟨false, 71523769960273259⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 60310956995161210⟩), (true, ⟨false, 15007390262239121⟩)], [(false, ⟨false, 58595574431796717⟩), (false, ⟨false, 58159138655068357⟩), (false, ⟨false, 58045136945432201⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68811310443852882⟩), (true, ⟨false, 26565754301085189⟩)], [(false, ⟨false, 68151090156234278⟩), (false, ⟨false, 68041835516585899⟩), (false, ⟨false, 68023629039661583⟩)], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68811310443852882⟩), (true, ⟨false, 26565754301085189⟩)], [(false, ⟨false, 68151090156234278⟩), (false, ⟨false, 68041835516585899⟩), (false, ⟨false, 68023629039661583⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 56702173538676847⟩), (true, ⟨false, 11757300472589027⟩)], [(false, ⟨false, 54644245225940910⟩), (false, ⟨false, 54066468230912120⟩), (false, ⟨false, 53898350512787928⟩)], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p50_15 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_16 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 20844228992247717⟩), (true, ⟨false, 36221813439103349⟩)], [(false, ⟨false, 20100147348205111⟩), (true, ⟨false, 35933866086890286⟩), (false, ⟨false, 19806869451887840⟩), (true, ⟨false, 35771753175552187⟩), (false, ⟨false, 19675566697508934⟩), (true, ⟨false, 35690269298374595⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17937681538419096⟩), (true, ⟨false, 71482169350141618⟩)], [(true, ⟨false, 71090954141222871⟩), (true, ⟨false, 71018701608124687⟩), (true, ⟨false, 71005303588419873⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 20844228992247717⟩), (true, ⟨false, 36221813439103349⟩)], [(false, ⟨false, 20100147348205111⟩), (true, ⟨false, 35933866086890286⟩), (false, ⟨false, 19806869451887840⟩), (true, ⟨false, 35771753175552187⟩), (false, ⟨false, 19675566697508934⟩), (true, ⟨false, 35690269298374595⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17937681538419096⟩), (true, ⟨false, 71482169350141618⟩)], [(true, ⟨false, 71090954141222871⟩), (true, ⟨false, 71018701608124687⟩), (true, ⟨false, 71005303588419873⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1737820696743526⟩), (true, ⟨false, 59165058458148202⟩)], [(false, ⟨false, 334343820738618⟩), (true, ⟨false, 57143225059152405⟩), (false, ⟨false, 79713777⟩), (true, ⟨false, 56790600018255687⟩), (false, ⟨false, 18⟩), (true, ⟨false, 56790599934183326⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18607644231575114⟩), (true, ⟨false, 33387576768357226⟩)], [(false, ⟨false, 17284526968460436⟩), (true, ⟨false, 32046153284825067⟩), (false, ⟨false, 16975493950372665⟩), (true, ⟨false, 32046152965004786⟩), (false, ⟨false, 16975493876693452⟩), (true, ⟨false, 32046152965004711⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17084925196180046⟩), (true, ⟨false, 69609632344318124⟩)], [(true, ⟨false, 69189969019219176⟩), (true, ⟨false, 69110598258985933⟩), (true, ⟨false, 69095518199303252⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18607644231575114⟩), (true, ⟨false, 33387576768357226⟩)], [(false, ⟨false, 17284526968460436⟩), (true, ⟨false, 32046153284825067⟩), (false, ⟨false, 16975493950372665⟩), (true, ⟨false, 32046152965004786⟩), (false, ⟨false, 16975493876693452⟩), (true, ⟨false, 32046152965004711⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17084925196180046⟩), (true, ⟨false, 69609632344318124⟩)], [(true, ⟨false, 69189969019219176⟩), (true, ⟨false, 69110598258985933⟩), (true, ⟨false, 69095518199303252⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1089011789991953⟩), (true, ⟨false, 57230870855983298⟩)], [(false, ⟨false, 259640642⟩), (true, ⟨false, 55726880209266617⟩), (false, ⟨false, 60⟩), (true, ⟨false, 55726879850687304⟩), (false, ⟨false, 0⟩), (true, ⟨false, 55726879850687220⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 20844228992247717⟩), (true, ⟨false, 36221813439103349⟩)], [(false, ⟨false, 20100147348205111⟩), (true, ⟨false, 35933866086890286⟩), (false, ⟨false, 19806869451887840⟩), (true, ⟨false, 35771753175552187⟩), (false, ⟨false, 19675566697508934⟩), (true, ⟨false, 35690269298374595⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17937681538419096⟩), (true, ⟨false, 71482169350141618⟩)], [(true, ⟨false, 71090954141222871⟩), (true, ⟨false, 71018701608124687⟩), (true, ⟨false, 71005303588419873⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 20844228992247717⟩), (true, ⟨false, 36221813439103349⟩)], [(false, ⟨false, 20100147348205111⟩), (true, ⟨false, 35933866086890286⟩), (false, ⟨false, 19806869451887840⟩), (true, ⟨false, 35771753175552187⟩), (false, ⟨false, 19675566697508934⟩), (true, ⟨false, 35690269298374595⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17937681538419096⟩), (true, ⟨false, 71482169350141618⟩)], [(true, ⟨false, 71090954141222871⟩), (true, ⟨false, 71018701608124687⟩), (true, ⟨false, 71005303588419873⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1737820696743526⟩), (true, ⟨false, 59165058458148202⟩)], [(false, ⟨false, 334343820738618⟩), (true, ⟨false, 57143225059152405⟩), (false, ⟨false, 79713777⟩), (true, ⟨false, 56790600018255687⟩), (false, ⟨false, 18⟩), (true, ⟨false, 56790599934183326⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18607644231575114⟩), (true, ⟨false, 33387576768357226⟩)], [(false, ⟨false, 17284526968460436⟩), (true, ⟨false, 32046153284825067⟩), (false, ⟨false, 16975493950372665⟩), (true, ⟨false, 32046152965004786⟩), (false, ⟨false, 16975493876693452⟩), (true, ⟨false, 32046152965004711⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17084925196180046⟩), (true, ⟨false, 69609632344318124⟩)], [(true, ⟨false, 69189969019219176⟩), (true, ⟨false, 69110598258985933⟩), (true, ⟨false, 69095518199303252⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18607644231575114⟩), (true, ⟨false, 33387576768357226⟩)], [(false, ⟨false, 17284526968460436⟩), (true, ⟨false, 32046153284825067⟩), (false, ⟨false, 16975493950372665⟩), (true, ⟨false, 32046152965004786⟩), (false, ⟨false, 16975493876693452⟩), (true, ⟨false, 32046152965004711⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17084925196180046⟩), (true, ⟨false, 69609632344318124⟩)], [(true, ⟨false, 69189969019219176⟩), (true, ⟨false, 69110598258985933⟩), (true, ⟨false, 69095518199303252⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1089011789991953⟩), (true, ⟨false, 57230870855983298⟩)], [(false, ⟨false, 259640642⟩), (true, ⟨false, 55726880209266617⟩), (false, ⟨false, 60⟩), (true, ⟨false, 55726879850687304⟩), (false, ⟨false, 0⟩), (true, ⟨false, 55726879850687220⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p50_16 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_17 : SlimCountTree1011 := .split 2 t_bn_p50_15 t_bn_p50_16

private theorem ok_bn_p50_17 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_17 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_15 ok_bn_p50_16

private def t_bn_p50_18 : SlimCountTree1011 := .split 1 t_bn_p50_14 t_bn_p50_17

private theorem ok_bn_p50_18 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_18 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨453582, 4000000⟩, lamU := ⟨680373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_14 ok_bn_p50_17

private def t_bn_p50_19 : SlimCountTree1011 := .split 3 t_bn_p50_11 t_bn_p50_18

private theorem ok_bn_p50_19 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_19 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_11 ok_bn_p50_18

private def t_bn_p50_20 : SlimCountTree1011 := .split 1 t_bn_p50_6 t_bn_p50_19

private theorem ok_bn_p50_20 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226791, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_20 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226791, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_6 ok_bn_p50_19

private def t_bn_p50_21 : SlimCountTree1011 :=
  (.split 3 (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[(false, ⟨false, 133329977685876879⟩), (true, ⟨false, 133329977685876879⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p50_21 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226791, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_22 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 2 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68802136206050852⟩), (true, ⟨false, 26778466550539516⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64163245054149742⟩), (true, ⟨false, 47641141573751637⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 94579450544051110⟩), (true, ⟨false, 61837778980927992⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 77636341580917331⟩), (true, ⟨false, 107752163455484963⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66835837959849136⟩), (true, ⟨false, 102758771162930475⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 65545036266878475⟩), (true, ⟨false, 23609288201846540⟩)], [(false, ⟨false, 65328462219409313⟩), (false, ⟨false, 65290634699040565⟩), (false, ⟨false, 65284008710923688⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61549682892895740⟩), (true, ⟨false, 44780829722361219⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 91567984036711790⟩), (true, ⟨false, 58859955708975217⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75956500818941689⟩), (true, ⟨false, 105545581808936631⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65325205071843249⟩), (true, ⟨false, 100623263279332394⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 138544595513023386⟩), (true, ⟨false, 138544595513023386⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))

private theorem ok_bn_p50_22 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨453582, 4000000⟩, lamU := ⟨680373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_22 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_23 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 71977853346246259⟩), (true, ⟨false, 29728853893825097⟩)], [(false, ⟨false, 71593151509169088⟩), (false, ⟨false, 71533160250447457⟩), (false, ⟨false, 71523769960273259⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60310956995161210⟩), (true, ⟨false, 15007390262239121⟩)], [(false, ⟨false, 58595574431796717⟩), (false, ⟨false, 58159138655068357⟩), (false, ⟨false, 58045136945432201⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 68811310443852882⟩), (true, ⟨false, 26565754301085189⟩)], [(false, ⟨false, 68151090156234278⟩), (false, ⟨false, 68041835516585899⟩), (false, ⟨false, 68023629039661583⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56702173538676847⟩), (true, ⟨false, 11757300472589027⟩)], [(false, ⟨false, 54644245225940910⟩), (false, ⟨false, 54066468230912120⟩), (false, ⟨false, 53898350512787928⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 74229922554254357⟩), (true, ⟨false, 31792029385906581⟩)], [(false, ⟨false, 73545353315484082⟩), (false, ⟨false, 73441911737753142⟩), (false, ⟨false, 73426178233161438⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71079079868304415⟩), (true, ⟨false, 28630525561521445⟩)], [(false, ⟨false, 70112928227722203⟩), (false, ⟨false, 69958544943473040⟩), (false, ⟨false, 69933634725129040⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 20844228992247717⟩), (true, ⟨false, 36221813439103349⟩)], [(false, ⟨false, 20100147348205111⟩), (true, ⟨false, 35933866086890286⟩), (false, ⟨false, 19806869451887840⟩), (true, ⟨false, 35771753175552187⟩), (false, ⟨false, 19675566697508934⟩), (true, ⟨false, 35690269298374595⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17937681538419096⟩), (true, ⟨false, 71482169350141618⟩)], [(true, ⟨false, 71090954141222871⟩), (true, ⟨false, 71018701608124687⟩), (true, ⟨false, 71005303588419873⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 56453807409825666⟩), (true, ⟨false, 97498331322335962⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1737820696743526⟩), (true, ⟨false, 59165058458148202⟩)], [(false, ⟨false, 334343820738618⟩), (true, ⟨false, 57143225059152405⟩), (false, ⟨false, 79713777⟩), (true, ⟨false, 56790600018255687⟩), (false, ⟨false, 18⟩), (true, ⟨false, 56790599934183326⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18607644231575114⟩), (true, ⟨false, 33387576768357226⟩)], [(false, ⟨false, 17284526968460436⟩), (true, ⟨false, 32046153284825067⟩), (false, ⟨false, 16975493950372665⟩), (true, ⟨false, 32046152965004786⟩), (false, ⟨false, 16975493876693452⟩), (true, ⟨false, 32046152965004711⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17084925196180046⟩), (true, ⟨false, 69609632344318124⟩)], [(true, ⟨false, 69189969019219176⟩), (true, ⟨false, 69110598258985933⟩), (true, ⟨false, 69095518199303252⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 55100381666911781⟩), (true, ⟨false, 95431022514992716⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1089011789991953⟩), (true, ⟨false, 57230870855983298⟩)], [(false, ⟨false, 259640642⟩), (true, ⟨false, 55726880209266617⟩), (false, ⟨false, 60⟩), (true, ⟨false, 55726879850687304⟩), (false, ⟨false, 0⟩), (true, ⟨false, 55726879850687220⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 56453807409825666⟩), (true, ⟨false, 97498331322335962⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1737820696743526⟩), (true, ⟨false, 59165058458148202⟩)], [(false, ⟨false, 334343820738618⟩), (true, ⟨false, 57143225059152405⟩), (false, ⟨false, 79713777⟩), (true, ⟨false, 56790600018255687⟩), (false, ⟨false, 18⟩), (true, ⟨false, 56790599934183326⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55100381666911781⟩), (true, ⟨false, 95431022514992716⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44327006147680387⟩), (true, ⟨false, 89109115764389817⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p50_23 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_24 : SlimCountTree1011 := .split 1 t_bn_p50_22 t_bn_p50_23

private theorem ok_bn_p50_24 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_24 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨453582, 4000000⟩, lamU := ⟨680373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_22 ok_bn_p50_23

private def t_bn_p50_25 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 138544595513023386⟩), (true, ⟨false, 138544595513023386⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 75024189952492160⟩), (true, ⟨false, 32558299431747672⟩)], [(false, ⟨false, 74340497433497840⟩), (false, ⟨false, 74239361405318311⟩), (false, ⟨false, 74224308162987281⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75024189952492160⟩), (true, ⟨false, 32558299431747672⟩)], [(false, ⟨false, 74340497433497840⟩), (false, ⟨false, 74239361405318311⟩), (false, ⟨false, 74224308162987281⟩)], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 59984771521195706⟩), (true, ⟨false, 100321272357500064⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 56453807409825666⟩), (true, ⟨false, 97498331322335962⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45528206522104721⟩), (true, ⟨false, 91112501622020354⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55100381666911781⟩), (true, ⟨false, 95431022514992716⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44327006147680387⟩), (true, ⟨false, 89109115764389817⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p50_25 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_25 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_26 : SlimCountTree1011 := .split 3 t_bn_p50_24 t_bn_p50_25

private theorem ok_bn_p50_26 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_26 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_24 ok_bn_p50_25

private def t_bn_p50_27 : SlimCountTree1011 := .split 1 t_bn_p50_21 t_bn_p50_26

private theorem ok_bn_p50_27 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226791, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_27 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226791, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_21 ok_bn_p50_26

private def t_bn_p50_28 : SlimCountTree1011 := .split 3 t_bn_p50_20 t_bn_p50_27

private theorem ok_bn_p50_28 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226791, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_28 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226791, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226791, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_20 ok_bn_p50_27

private def t_bn_p50_29 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p50_29 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 1000000⟩, lamU := ⟨453582, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_29 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_30 : SlimCountTree1011 := .split 1 t_bn_p50_28 t_bn_p50_29

private theorem ok_bn_p50_30 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 5
      specTight_bn_p50.rootBoxShift t_bn_p50_30 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226791, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 1000000⟩, lamU := ⟨453582, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_28 ok_bn_p50_29

private def t_bn_p50_31 : SlimCountTree1011 :=
  (.split 3 (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 133329977685876879⟩), (true, ⟨false, 133329977685876879⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 133329977685876879⟩), (true, ⟨false, 133329977685876879⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))

private theorem ok_bn_p50_31 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226791, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_31 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_32 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[(false, ⟨false, 138544595513023386⟩), (true, ⟨false, 138544595513023386⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 92023699989661467⟩), (true, ⟨false, 59003684255154706⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82281496245100012⟩), (true, ⟨false, 44076123433184456⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77636341580917331⟩), (true, ⟨false, 107752163455484963⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 66835837959849136⟩), (true, ⟨false, 102758771162930475⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66835837959849136⟩), (true, ⟨false, 102758771162930475⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 89022839459400065⟩), (true, ⟨false, 56025375688688240⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79082802984910349⟩), (true, ⟨false, 41001825802453946⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75956500818941689⟩), (true, ⟨false, 105545581808936631⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65325205071843249⟩), (true, ⟨false, 100623263279332394⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65325205071843249⟩), (true, ⟨false, 100623263279332394⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p50_32 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨453582, 4000000⟩, lamU := ⟨680373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_32 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_33 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71977853346246259⟩), (true, ⟨false, 29728853893825097⟩)], [(false, ⟨false, 71593151509169088⟩), (false, ⟨false, 71533160250447457⟩), (false, ⟨false, 71523769960273259⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 60310956995161210⟩), (true, ⟨false, 15007390262239121⟩)], [(false, ⟨false, 58595574431796717⟩), (false, ⟨false, 58159138655068357⟩), (false, ⟨false, 58045136945432201⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68811310443852882⟩), (true, ⟨false, 26565754301085189⟩)], [(false, ⟨false, 68151090156234278⟩), (false, ⟨false, 68041835516585899⟩), (false, ⟨false, 68023629039661583⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 56702173538676847⟩), (true, ⟨false, 11757300472589027⟩)], [(false, ⟨false, 54644245225940910⟩), (false, ⟨false, 54066468230912120⟩), (false, ⟨false, 53898350512787928⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 71977853346246259⟩), (true, ⟨false, 29728853893825097⟩)], [(false, ⟨false, 71593151509169088⟩), (false, ⟨false, 71533160250447457⟩), (false, ⟨false, 71523769960273259⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60310956995161210⟩), (true, ⟨false, 15007390262239121⟩)], [(false, ⟨false, 58595574431796717⟩), (false, ⟨false, 58159138655068357⟩), (false, ⟨false, 58045136945432201⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 68811310443852882⟩), (true, ⟨false, 26565754301085189⟩)], [(false, ⟨false, 68151090156234278⟩), (false, ⟨false, 68041835516585899⟩), (false, ⟨false, 68023629039661583⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56702173538676847⟩), (true, ⟨false, 11757300472589027⟩)], [(false, ⟨false, 54644245225940910⟩), (false, ⟨false, 54066468230912120⟩), (false, ⟨false, 53898350512787928⟩)], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p50_33 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_34 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56453807409825666⟩), (true, ⟨false, 97498331322335962⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56453807409825666⟩), (true, ⟨false, 97498331322335962⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1737820696743526⟩), (true, ⟨false, 59165058458148202⟩)], [(false, ⟨false, 334343820738618⟩), (true, ⟨false, 57143225059152405⟩), (false, ⟨false, 79713777⟩), (true, ⟨false, 56790600018255687⟩), (false, ⟨false, 18⟩), (true, ⟨false, 56790599934183326⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 55100381666911781⟩), (true, ⟨false, 95431022514992716⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 55100381666911781⟩), (true, ⟨false, 95431022514992716⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1089011789991953⟩), (true, ⟨false, 57230870855983298⟩)], [(false, ⟨false, 259640642⟩), (true, ⟨false, 55726880209266617⟩), (false, ⟨false, 60⟩), (true, ⟨false, 55726879850687304⟩), (false, ⟨false, 0⟩), (true, ⟨false, 55726879850687220⟩)], .emptySharpBox⟩, [], [], 0, false⟩))))

private theorem ok_bn_p50_34 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_35 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56453807409825666⟩), (true, ⟨false, 97498331322335962⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 20844228992247717⟩), (true, ⟨false, 36221813439103349⟩)], [(false, ⟨false, 20100147348205111⟩), (true, ⟨false, 35933866086890286⟩), (false, ⟨false, 19806869451887840⟩), (true, ⟨false, 35771753175552187⟩), (false, ⟨false, 19675566697508934⟩), (true, ⟨false, 35690269298374595⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 15325614906882473⟩), (true, ⟨false, 69019715879457565⟩)], [(true, ⟨false, 68797378720994901⟩), (true, ⟨false, 68754393948513204⟩), (true, ⟨false, 68746063566880531⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 7554474181029426⟩), (true, ⟨false, 63487190392200704⟩)], [(true, ⟨false, 62430326134234829⟩), (true, ⟨false, 62170668841565721⟩), (true, ⟨false, 62105964926838523⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 14935185746807714⟩), (true, ⟨false, 68105707460583102⟩)], [(true, ⟨false, 67867867221072560⟩), (true, ⟨false, 67821317023448165⟩), (true, ⟨false, 67812184573093749⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 7215282011058387⟩), (true, ⟨false, 62567980541258720⟩)], [(true, ⟨false, 61499166181973489⟩), (true, ⟨false, 61232513215878138⟩), (true, ⟨false, 61165000073830219⟩)], .emptyVarId⟩, [], [], 0, false⟩))))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1737820696743526⟩), (true, ⟨false, 59165058458148202⟩)], [(false, ⟨false, 334343820738618⟩), (true, ⟨false, 57143225059152405⟩), (false, ⟨false, 79713777⟩), (true, ⟨false, 56790600018255687⟩), (false, ⟨false, 18⟩), (true, ⟨false, 56790599934183326⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 55100381666911781⟩), (true, ⟨false, 95431022514992716⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18607644231575114⟩), (true, ⟨false, 33387576768357226⟩)], [(false, ⟨false, 17284526968460436⟩), (true, ⟨false, 32046153284825067⟩), (false, ⟨false, 16975493950372665⟩), (true, ⟨false, 32046152965004786⟩), (false, ⟨false, 16975493876693452⟩), (true, ⟨false, 32046152965004711⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 14500456749382657⟩), (true, ⟨false, 67146150703893486⟩)], [(true, ⟨false, 66888698615437943⟩), (true, ⟨false, 66837635716891071⟩), (true, ⟨false, 66827476899519840⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 6831563379461517⟩), (true, ⟨false, 61599377107789381⟩)], [(true, ⟨false, 60513889454355544⟩), (true, ⟨false, 60238449052294812⟩), (true, ⟨false, 60167475674553685⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 14021774018677298⟩), (true, ⟨false, 66140749927522433⟩)], [(true, ⟨false, 65859616569926324⟩), (true, ⟨false, 65803024403444899⟩), (true, ⟨false, 65791599681161211⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 14021774018677298⟩), (true, ⟨false, 66140749927522433⟩)], [(true, ⟨false, 65859616569926324⟩), (true, ⟨false, 65803024403444899⟩), (true, ⟨false, 65791599681161211⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 6403664092233603⟩), (true, ⟨false, 60580656598083179⟩)], [(true, ⟨false, 59473770571945892⟩), (true, ⟨false, 59187614576099479⟩), (true, ⟨false, 59112433804074010⟩)], .emptyVarId⟩, [], [], 0, false⟩))))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1089011789991953⟩), (true, ⟨false, 57230870855983298⟩)], [(false, ⟨false, 259640642⟩), (true, ⟨false, 55726880209266617⟩), (false, ⟨false, 60⟩), (true, ⟨false, 55726879850687304⟩), (false, ⟨false, 0⟩), (true, ⟨false, 55726879850687220⟩)], .emptySharpBox⟩, [], [], 0, false⟩))))

private theorem ok_bn_p50_35 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_35 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_36 : SlimCountTree1011 := .split 3 t_bn_p50_34 t_bn_p50_35

private theorem ok_bn_p50_36 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_36 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_34 ok_bn_p50_35

private def t_bn_p50_37 : SlimCountTree1011 := .split 2 t_bn_p50_33 t_bn_p50_36

private theorem ok_bn_p50_37 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_37 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_33 ok_bn_p50_36

private def t_bn_p50_38 : SlimCountTree1011 := .split 1 t_bn_p50_32 t_bn_p50_37

private theorem ok_bn_p50_38 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_38 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨453582, 4000000⟩, lamU := ⟨680373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨680373, 4000000⟩, lamU := ⟨907164, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_32 ok_bn_p50_37

private def t_bn_p50_39 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 94579450544051110⟩), (true, ⟨false, 61837778980927992⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 77636341580917331⟩), (true, ⟨false, 107752163455484963⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66835837959849136⟩), (true, ⟨false, 102758771162930475⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 91567984036711790⟩), (true, ⟨false, 58859955708975217⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75956500818941689⟩), (true, ⟨false, 105545581808936631⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65325205071843249⟩), (true, ⟨false, 100623263279332394⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 138544595513023386⟩), (true, ⟨false, 138544595513023386⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 75024189952492160⟩), (true, ⟨false, 32558299431747672⟩)], [(false, ⟨false, 74340497433497840⟩), (false, ⟨false, 74239361405318311⟩), (false, ⟨false, 74224308162987281⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75024189952492160⟩), (true, ⟨false, 32558299431747672⟩)], [(false, ⟨false, 74340497433497840⟩), (false, ⟨false, 74239361405318311⟩), (false, ⟨false, 74224308162987281⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 20844228992247717⟩), (true, ⟨false, 36221813439103349⟩)], [(false, ⟨false, 20100147348205111⟩), (true, ⟨false, 35933866086890286⟩), (false, ⟨false, 19806869451887840⟩), (true, ⟨false, 35771753175552187⟩), (false, ⟨false, 19675566697508934⟩), (true, ⟨false, 35690269298374595⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17937681538419096⟩), (true, ⟨false, 71482169350141618⟩)], [(true, ⟨false, 71090954141222871⟩), (true, ⟨false, 71018701608124687⟩), (true, ⟨false, 71005303588419873⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 56453807409825666⟩), (true, ⟨false, 97498331322335962⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1737820696743526⟩), (true, ⟨false, 59165058458148202⟩)], [(false, ⟨false, 334343820738618⟩), (true, ⟨false, 57143225059152405⟩), (false, ⟨false, 79713777⟩), (true, ⟨false, 56790600018255687⟩), (false, ⟨false, 18⟩), (true, ⟨false, 56790599934183326⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18607644231575114⟩), (true, ⟨false, 33387576768357226⟩)], [(false, ⟨false, 17284526968460436⟩), (true, ⟨false, 32046153284825067⟩), (false, ⟨false, 16975493950372665⟩), (true, ⟨false, 32046152965004786⟩), (false, ⟨false, 16975493876693452⟩), (true, ⟨false, 32046152965004711⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17084925196180046⟩), (true, ⟨false, 69609632344318124⟩)], [(true, ⟨false, 69189969019219176⟩), (true, ⟨false, 69110598258985933⟩), (true, ⟨false, 69095518199303252⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 55100381666911781⟩), (true, ⟨false, 95431022514992716⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 1089011789991953⟩), (true, ⟨false, 57230870855983298⟩)], [(false, ⟨false, 259640642⟩), (true, ⟨false, 55726880209266617⟩), (false, ⟨false, 60⟩), (true, ⟨false, 55726879850687304⟩), (false, ⟨false, 0⟩), (true, ⟨false, 55726879850687220⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 59984771521195706⟩), (true, ⟨false, 100321272357500064⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p50_39 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_40 : SlimCountTree1011 := .split 3 t_bn_p50_38 t_bn_p50_39

private theorem ok_bn_p50_40 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_40 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_38 ok_bn_p50_39

private def t_bn_p50_41 : SlimCountTree1011 := .split 1 t_bn_p50_31 t_bn_p50_40

private theorem ok_bn_p50_41 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226791, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_41 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226791, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 2000000⟩, lamU := ⟨453582, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_31 ok_bn_p50_40

private def t_bn_p50_42 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 133329977685876879⟩), (true, ⟨false, 133329977685876879⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 138544595513023386⟩), (true, ⟨false, 138544595513023386⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 75024189952492160⟩), (true, ⟨false, 32558299431747672⟩)], [(false, ⟨false, 74340497433497840⟩), (false, ⟨false, 74239361405318311⟩), (false, ⟨false, 74224308162987281⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 59984771521195706⟩), (true, ⟨false, 100321272357500064⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59984771521195706⟩), (true, ⟨false, 100321272357500064⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p50_42 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226791, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_43 : SlimCountTree1011 := .split 3 t_bn_p50_41 t_bn_p50_42

private theorem ok_bn_p50_43 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226791, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_43 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226791, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226791, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_41 ok_bn_p50_42

private def t_bn_p50_44 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p50_44 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 6
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 1000000⟩, lamU := ⟨453582, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ } t_bn_p50_44 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_45 : SlimCountTree1011 := .split 1 t_bn_p50_43 t_bn_p50_44

private theorem ok_bn_p50_45 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 6
      specTight_bn_p50.rootBoxShift t_bn_p50_45 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226791, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨226791, 1000000⟩, lamU := ⟨453582, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 15625⟩, a0U := ⟨2641, 15625⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p50_43 ok_bn_p50_44

private def t_bn_p50_46 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 133329977685876879⟩), (true, ⟨false, 133329977685876879⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 138544595513023386⟩), (true, ⟨false, 138544595513023386⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 75024189952492160⟩), (true, ⟨false, 32558299431747672⟩)], [(false, ⟨false, 74340497433497840⟩), (false, ⟨false, 74239361405318311⟩), (false, ⟨false, 74224308162987281⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59984771521195706⟩), (true, ⟨false, 100321272357500064⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_bn_p50_46 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 7
      specTight_bn_p50.rootBoxShift t_bn_p50_46 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_47 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p50_47 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 8
      specTight_bn_p50.rootBoxShift t_bn_p50_47 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_48 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p50_48 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 9
      specTight_bn_p50.rootBoxShift t_bn_p50_48 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_49 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p50_49 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 10
      specTight_bn_p50.rootBoxShift t_bn_p50_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p50_50 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p50_50 :
    checkSlimSubtree1011Fast sqN_bn_p50 rc0_bn_p50 specTight_bn_p50 11
      specTight_bn_p50.rootBoxShift t_bn_p50_50 = true := by
  prawitz_kernel_rfl

private def roots_bn_p50 : List SlimCountTree1011 :=
  [t_bn_p50_1, t_bn_p50_2, t_bn_p50_3, t_bn_p50_4, t_bn_p50_5, t_bn_p50_30, t_bn_p50_45, t_bn_p50_46, t_bn_p50_47, t_bn_p50_48, t_bn_p50_49, t_bn_p50_50]

private theorem roots_bn_p50_ok :
    checkSlimCountForest1011Fast specTight_bn_p50 roots_bn_p50 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p50_eq rc0_bn_p50_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p50_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p50_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p50_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p50_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p50_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p50_30
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p50_45
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p50_46
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p50_47
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p50_48
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p50_49
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p50_50
    (by decide)))))))))))))

theorem bn_p50_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p50 P H) :
    Real.sqrt (spec_bn_p50.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p50.n H - gaussianCDF (H / Real.sqrt (spec_bn_p50.n : ℝ))) ≤
      spec_bn_p50.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_bn_p50) (checkScalarTightSpec_sound tight_bn_p50_ok hyp) roots_bn_p50_ok

theorem bn_p50_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p50 P H) :
    Real.sqrt (spec_bn_p50.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p50.n H - gaussianCDF (H / Real.sqrt (spec_bn_p50.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_bn_p50) (checkScalarTightSpec_sound tight_bn_p50_ok hyp) (by prawitz_kernel_rfl) roots_bn_p50_ok

end BerryEsseen.Data.Compact10To11.N11

end
