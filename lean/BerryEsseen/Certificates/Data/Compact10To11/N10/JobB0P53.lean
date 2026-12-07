module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N10

@[expose] def spec_b0_p53 : FiniteCountSpec :=
  { n := 10, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨53, 100⟩, pU := ⟨54, 100⟩,
    lamMax := ⟨10963, 100000⟩, d0 := ⟨43901, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨76, 40⟩, rPos := ⟨68, 40⟩,
    outer0 := ⟨85661, 200000⟩, outer1 := ⟨397431, 1000000⟩,
    hMinus := ⟨4205263, 5000000⟩, hPlus := ⟨7183271, 10000000⟩,
    dCap := ⟨7728891, 10000000⟩,
    bCharge := ⟨295547, 1000000⟩, gCharge := ⟨1087323, 100000⟩, hCharge := ⟨2177067, 500000⟩,
    gapA := ⟨192727, 200000⟩, gapB := ⟨221763, 250000⟩,
    quads := [
    { a := ⟨false, 4784367, 10000000⟩, fPlus := ⟨false, 2958357, 10000000⟩, fMinus := ⟨false, 3056253, 10000000⟩, qBudget := ⟨5602251, 10000000⟩ },
    { a := ⟨false, 4784573, 10000000⟩, fPlus := ⟨false, 369811, 1250000⟩, fMinus := ⟨false, 3056439, 10000000⟩, qBudget := ⟨5602651, 10000000⟩ },
    { a := ⟨false, 961509, 2500000⟩, fPlus := ⟨false, 1489149, 5000000⟩, fMinus := ⟨false, 3098719, 10000000⟩, qBudget := ⟨5638763, 10000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 79143, 1000000⟩, ⟨true, 18979, 500000⟩)),
    useAlloc := true }

private def specTight_b0_p53 : FiniteCountSpec :=
  { spec_b0_p53 with rhoLo := ⟨1005411372, 1000000000⟩, thetaHiOpt := (some ⟨29498820, 1000000000⟩) }

private theorem tight_b0_p53_ok :
    checkScalarTightSpec spec_b0_p53 ⟨1005411372, 1000000000⟩ ⟨1005411372, 1000000000⟩
      (some ⟨29498820, 1000000000⟩) [⟨7599356, 1000000000⟩, ⟨7550943, 1000000000⟩, ⟨7550239, 1000000000⟩, ⟨7550229, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p53 : Option DInterval := some ⟨⟨false, 3645857917945947428⟩, ⟨false, 3645857917945947429⟩⟩

private theorem sqN_b0_p53_eq :
    sqN_b0_p53 = sqrtCheckedF (DInterval.ofNat specTight_b0_p53.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p53 : ProbSlabCache :=
  { n := 10, pL := ⟨53, 100⟩, pU := ⟨54, 100⟩,
    massTbl := [(⟨false, 489077920143898⟩, ⟨false, 606426706783478⟩), (⟨false, 5741349497341410⟩, ⟨false, 6838428821175390⟩), (⟨false, 30329302779434025⟩, ⟨false, 34701388805326140⟩), (⟨false, 94943904353010840⟩, ⟨false, 104350275556441680⟩), (⟨false, 195047803507815720⟩, ⟨false, 205925277826807770⟩), (⟨false, 274762992767531688⟩, ⟨false, 278656333399680516⟩), (⟨false, 261857901953600190⟩, ⟨false, 268789884229107360⟩), (⟨false, 168735183021772680⟩, ⟨false, 180306257743749000⟩), (⟨false, 71353441756547505⟩, ⟨false, 79373950419802590⟩), (⟨false, 17880531504004810⟩, ⟨false, 20706247935600670⟩), (⟨false, 2016315254706926⟩, ⟨false, 2430733453309644⟩)],
    cumHiTbl := [⟨false, 606426706783478⟩, ⟨false, 7444855527958868⟩, ⟨false, 42146244333285008⟩, ⟨false, 146496519889726688⟩, ⟨false, 352421797716534458⟩, ⟨false, 631078131116214974⟩, ⟨false, 892936033069815374⟩, ⟨false, 1061671216091588294⟩, ⟨false, 1133024657848135889⟩, ⟨false, 1150905189352140719⟩, ⟨false, 1152921504606847647⟩],
    cdfMidTbl := [⟨⟨false, 544915634566644⟩, ⟨false, 544915634566645⟩⟩, ⟨⟨false, 6814375086032324⟩, ⟨false, 6814375086032355⟩⟩, ⟨⟨false, 39273995794427279⟩, ⟨false, 39273995794427355⟩⟩, ⟨⟨false, 138863369724126479⟩, ⟨false, 138863369724126675⟩⟩, ⟨⟨false, 339380684437418699⟩, ⟨false, 339380684437419105⟩⟩, ⟨⟨false, 616223944751254439⟩, ⟨false, 616223944751255097⟩⟩, ⟨⟨false, 881656102937458889⟩, ⟨false, 881656102937459757⟩⟩, ⟨⟨false, 1056164495723473529⟩, ⟨false, 1056164495723474517⟩⟩, ⟨⟨false, 1131456423256149179⟩, ⟨false, 1131456423256150257⟩⟩, ⟨⟨false, 1150706689076928859⟩, ⟨false, 1150706689076929957⟩⟩, ⟨⟨false, 1152921504606846521⟩, ⟨false, 1152921504606847621⟩⟩] }

private theorem rc0_b0_p53_eq :
    rc0_b0_p53 = buildProbSlabCache specTight_b0_p53.n
      specTight_b0_p53.rootBoxShift.pL specTight_b0_p53.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p53_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_1 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 0
      specTight_b0_p53.rootBoxShift t_b0_p53_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_2 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 1
      specTight_b0_p53.rootBoxShift t_b0_p53_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_3 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 2
      specTight_b0_p53.rootBoxShift t_b0_p53_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_4 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 3
      specTight_b0_p53.rootBoxShift t_b0_p53_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_5 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 4
      specTight_b0_p53.rootBoxShift t_b0_p53_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_6 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 38727089410344274⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 34214920769596970⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34552754065292092⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34354246061331423⟩), (true, ⟨false, 29321171531709816⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 29273351674416946⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 29606731364643419⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 24241128195345999⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 29304091798495092⟩), (true, ⟨false, 19792111120260261⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(true, ⟨false, 10102707643661006⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 19126662312800730⟩), (true, ⟨false, 10112408547430829⟩)], [(false, ⟨false, 19116915569429566⟩), (false, ⟨false, 19116415637745078⟩), (false, ⟨false, 19116389326743088⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 12075626098796947⟩), (true, ⟨false, 3172475698501425⟩)], [(false, ⟨false, 12075626076612411⟩), (true, ⟨false, 3172475676316889⟩), (false, ⟨false, 12075626076612407⟩), (true, ⟨false, 3172475676316885⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))))) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 48246790368388032⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.split 3 (.split 0 (.leaf ⟨⟨[(true, ⟨false, 28380664660984238⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 33161809305885883⟩), (true, ⟨false, 23505116266270368⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)))

private theorem ok_b0_p53_6 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 5
      specTight_b0_p53.rootBoxShift t_b0_p53_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_7 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(true, ⟨false, 12942888813062799⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p53_7 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 6
      specTight_b0_p53.rootBoxShift t_b0_p53_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_8 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_8 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 7
      specTight_b0_p53.rootBoxShift t_b0_p53_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_9 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_9 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 8
      specTight_b0_p53.rootBoxShift t_b0_p53_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_10 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_10 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 9
      specTight_b0_p53.rootBoxShift t_b0_p53_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_11 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_11 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 10
      specTight_b0_p53.rootBoxShift t_b0_p53_11 = true := by
  prawitz_kernel_rfl

private def roots_b0_p53 : List SlimCountTree1011 :=
  [t_b0_p53_1, t_b0_p53_2, t_b0_p53_3, t_b0_p53_4, t_b0_p53_5, t_b0_p53_6, t_b0_p53_7, t_b0_p53_8, t_b0_p53_9, t_b0_p53_10, t_b0_p53_11]

private theorem roots_b0_p53_ok :
    checkSlimCountForest1011Fast specTight_b0_p53 roots_b0_p53 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p53_eq rc0_b0_p53_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p53_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p53_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p53_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p53_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p53_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p53_6
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p53_7
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p53_8
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p53_9
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p53_10
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p53_11
    (by decide))))))))))))

theorem b0_p53_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p53 P H) :
    Real.sqrt (spec_b0_p53.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p53.n H - gaussianCDF (H / Real.sqrt (spec_b0_p53.n : ℝ))) ≤
      spec_b0_p53.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p53) (checkScalarTightSpec_sound tight_b0_p53_ok hyp) roots_b0_p53_ok

theorem b0_p53_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p53 P H) :
    Real.sqrt (spec_b0_p53.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p53.n H - gaussianCDF (H / Real.sqrt (spec_b0_p53.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p53) (checkScalarTightSpec_sound tight_b0_p53_ok hyp) (by prawitz_kernel_rfl) roots_b0_p53_ok

end BerryEsseen.Data.Compact10To11.N10

end
